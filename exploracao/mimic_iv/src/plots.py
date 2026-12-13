"""Gráficos SVG mínimos, sem depender de backend gráfico externo."""

from __future__ import annotations

from pathlib import Path
from typing import Iterable


def line_svg(path: Path, title: str, series: dict[str, list[tuple[float, float]]], x_label: str, y_label: str, width: int = 760, height: int = 440) -> None:
    left, top, right, bottom = 75, 55, 25, 65
    points = [point for values in series.values() for point in values]
    if not points:
        return
    xmin, xmax = min(x for x, _ in points), max(x for x, _ in points)
    ymin, ymax = min(y for _, y in points), max(y for _, y in points)
    if xmin == xmax: xmax = xmin + 1
    if ymin == ymax: ymax = ymin + 1
    def sx(value: float) -> float: return left + (value - xmin) / (xmax - xmin) * (width - left - right)
    def sy(value: float) -> float: return height - bottom - (value - ymin) / (ymax - ymin) * (height - top - bottom)
    colors = ["#1f77b4", "#d62728", "#2ca02c", "#9467bd", "#ff7f0e"]
    parts = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" viewBox="0 0 {width} {height}">', '<rect width="100%" height="100%" fill="white"/>', f'<text x="{width/2}" y="28" text-anchor="middle" font-family="sans-serif" font-size="16">{title}</text>', f'<line x1="{left}" y1="{top}" x2="{left}" y2="{height-bottom}" stroke="black"/><line x1="{left}" y1="{height-bottom}" x2="{width-right}" y2="{height-bottom}" stroke="black"/>']
    for index, (label, values) in enumerate(series.items()):
        color = colors[index % len(colors)]
        poly = " ".join(f"{sx(x):.2f},{sy(y):.2f}" for x, y in values)
        parts.append(f'<polyline fill="none" stroke="{color}" stroke-width="2" points="{poly}"/>')
        if values:
            lx, ly = values[-1]
            parts.append(f'<text x="{sx(lx)+6:.2f}" y="{sy(ly):.2f}" font-family="sans-serif" font-size="12" fill="{color}">{label}</text>')
    parts += [f'<text x="{width/2}" y="{height-18}" text-anchor="middle" font-family="sans-serif" font-size="12">{x_label}</text>', f'<text x="18" y="{height/2}" transform="rotate(-90 18 {height/2})" text-anchor="middle" font-family="sans-serif" font-size="12">{y_label}</text>', "</svg>"]
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(parts) + "\n", encoding="utf-8")
