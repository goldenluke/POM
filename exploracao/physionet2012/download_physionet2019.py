#!/usr/bin/env python3
"""Baixa, em paralelo, os conjuntos públicos do PhysioNet Challenge 2019.

O repositório oficial expõe um objeto ``.psv`` por internação. Este utilitário usa
somente a API pública S3, preserva arquivos completos já existentes, grava por
substituição atômica e materializa um inventário verificável dos objetos esperados.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import time
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path


BUCKET_URL = "https://physionet-open.s3.amazonaws.com"
DATASET_PREFIX = "challenge-2019/1.0.0"
XML_NAMESPACE = {"s3": "http://s3.amazonaws.com/doc/2006-03-01/"}


def _request_bytes(url: str, retries: int = 4, timeout: float = 60.0) -> bytes:
    last_error: Exception | None = None
    for attempt in range(retries):
        try:
            request = urllib.request.Request(url, headers={"User-Agent": "EMAR-public-data-audit/1.0"})
            with urllib.request.urlopen(request, timeout=timeout) as response:
                return response.read()
        except Exception as error:  # pragma: no cover - depende da rede
            last_error = error
            if attempt + 1 < retries:
                time.sleep(2**attempt)
    assert last_error is not None
    raise last_error


def list_objects(prefix: str) -> list[dict[str, str | int]]:
    """Enumera todos os objetos sob ``prefix`` usando paginação S3 v2."""
    objects: list[dict[str, str | int]] = []
    token: str | None = None
    while True:
        params = {"list-type": "2", "prefix": prefix, "max-keys": "1000"}
        if token is not None:
            params["continuation-token"] = token
        payload = _request_bytes(f"{BUCKET_URL}/?{urllib.parse.urlencode(params)}")
        root = ET.fromstring(payload)
        for item in root.findall("s3:Contents", XML_NAMESPACE):
            key = item.findtext("s3:Key", namespaces=XML_NAMESPACE)
            size = item.findtext("s3:Size", namespaces=XML_NAMESPACE)
            etag = item.findtext("s3:ETag", namespaces=XML_NAMESPACE)
            if key is None or size is None:
                continue
            objects.append({
                "key": key,
                "size": int(size),
                "etag": (etag or "").strip('"'),
            })
        truncated = root.findtext("s3:IsTruncated", default="false", namespaces=XML_NAMESPACE) == "true"
        if not truncated:
            break
        token = root.findtext("s3:NextContinuationToken", namespaces=XML_NAMESPACE)
        if token is None:
            raise RuntimeError("listagem S3 truncada sem token de continuação")
    return objects


def _target_path(root: Path, key: str) -> Path:
    marker = f"{DATASET_PREFIX}/training/"
    if not key.startswith(marker):
        raise ValueError(f"objeto fora do prefixo de treinamento: {key}")
    relative = Path(key[len(marker):])
    if relative.is_absolute() or ".." in relative.parts:
        raise ValueError(f"caminho inseguro no inventário: {key}")
    return root / relative


def _download_object(root: Path, item: dict[str, str | int]) -> str:
    key = str(item["key"])
    expected_size = int(item["size"])
    target = _target_path(root, key)
    if target.exists() and target.stat().st_size == expected_size:
        return "skipped"
    target.parent.mkdir(parents=True, exist_ok=True)
    temporary = target.with_name(f".{target.name}.part")
    url = f"{BUCKET_URL}/{urllib.parse.quote(key, safe='/')}"
    payload = _request_bytes(url)
    if len(payload) != expected_size:
        raise IOError(f"tamanho divergente para {key}: {len(payload)} != {expected_size}")
    etag = str(item.get("etag", ""))
    if etag and "-" not in etag and hashlib.md5(payload).hexdigest() != etag:  # nosec B324: ETag S3
        raise IOError(f"ETag MD5 divergente para {key}")
    temporary.write_bytes(payload)
    temporary.replace(target)
    return "downloaded"


def inventory_digest(objects: list[dict[str, str | int]]) -> str:
    digest = hashlib.sha256()
    for item in sorted(objects, key=lambda value: str(value["key"])):
        digest.update(f"{item['key']}\t{item['size']}\t{item['etag']}\n".encode("utf-8"))
    return digest.hexdigest()


def download(root: Path, sets: tuple[str, ...], workers: int) -> dict:
    selected: list[dict[str, str | int]] = []
    by_set: dict[str, dict[str, int | str]] = {}
    for set_name in sets:
        prefix = f"{DATASET_PREFIX}/training/training_set{set_name}/"
        objects = [item for item in list_objects(prefix) if str(item["key"]).endswith(".psv")]
        if not objects:
            raise RuntimeError(f"nenhum arquivo PSV encontrado para o conjunto {set_name}")
        by_set[set_name] = {
            "objects": len(objects),
            "bytes": sum(int(item["size"]) for item in objects),
            "inventory_sha256": inventory_digest(objects),
        }
        selected.extend(objects)

    counts = {"downloaded": 0, "skipped": 0}
    with ThreadPoolExecutor(max_workers=workers) as executor:
        futures = [executor.submit(_download_object, root, item) for item in selected]
        for index, future in enumerate(as_completed(futures), start=1):
            counts[future.result()] += 1
            if index % 1000 == 0 or index == len(futures):
                print(f"{index}/{len(futures)} objetos; novos={counts['downloaded']}; existentes={counts['skipped']}", flush=True)

    license_url = f"{BUCKET_URL}/{DATASET_PREFIX}/LICENSE.txt"
    license_path = root / "LICENSE.txt"
    license_path.write_bytes(_request_bytes(license_url))
    manifest = {
        "dataset": "PhysioNet/Computing in Cardiology Challenge 2019",
        "version": "1.0.0",
        "source": f"{BUCKET_URL}/{DATASET_PREFIX}/",
        "sets": by_set,
        "download_counts": counts,
        "workers": workers,
    }
    (root / "download_manifest.json").write_text(
        json.dumps(manifest, indent=2, ensure_ascii=False), encoding="utf-8"
    )
    return manifest


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path, default=Path("physionet2019/data"))
    parser.add_argument("--sets", nargs="+", choices=("A", "B"), default=("A", "B"))
    parser.add_argument("--workers", type=int, default=32)
    args = parser.parse_args()
    if args.workers <= 0:
        parser.error("--workers deve ser positivo")
    manifest = download(args.root, tuple(args.sets), args.workers)
    print(json.dumps(manifest, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
