"""Prototype of signed event capture. Trust anchor and nonce must come from verifier.
Signatures establish origin/integrity under key custody, not physical truth or completeness.
"""
import json, hashlib
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey, Ed25519PublicKey
from cryptography.exceptions import InvalidSignature


def canonical(x):
    return json.dumps(x,sort_keys=True,separators=(',',':'),ensure_ascii=False,allow_nan=False).encode('utf-8')


def sha(x): return hashlib.sha256(canonical(x)).hexdigest()


class Recorder:
    def __init__(self,private_key,run_id,nonce):
        if not run_id or not nonce: raise ValueError('run_id and nonce required')
        self.key=private_key; self.run_id=run_id; self.nonce=nonce; self.entries=[]; self.closed=False
    def append(self,event):
        if self.closed: raise ValueError('closed capture')
        if type(event) is not dict: raise ValueError('event must be an object')
        body=dict(run_id=self.run_id,nonce=self.nonce,seq=len(self.entries),prev=sha(self.entries[-1]) if self.entries else '0'*64,event=json.loads(canonical(event)))
        self.entries.append(dict(body=body,signature=self.key.sign(canonical(body)).hex()))
    def close(self):
        if self.closed: raise ValueError('closed capture')
        self.closed=True
        body=dict(run_id=self.run_id,nonce=self.nonce,count=len(self.entries),head=sha(self.entries[-1]) if self.entries else '0'*64)
        return json.loads(canonical(dict(entries=self.entries,seal=body,signature=self.key.sign(canonical(body)).hex())))


def verify_capture(bundle,public_key,expected_run,expected_nonce,expected_count=None):
    """No trust-on-first-use. External expected count optional; completeness never inferred."""
    try:
        entries=bundle['entries']; seal=bundle['seal']; prev='0'*64
        if not expected_run or not expected_nonce or not isinstance(entries,list): raise ValueError('invalid context')
        for i,entry in enumerate(entries):
            b=entry['body']; public_key.verify(bytes.fromhex(entry['signature']),canonical(b))
            if (b['run_id'],b['nonce'],b['seq'],b['prev'])!=(expected_run,expected_nonce,i,prev) or type(b['event']) is not dict: raise ValueError('invalid chain')
            prev=sha(entry)
        public_key.verify(bytes.fromhex(bundle['signature']),canonical(seal))
        if seal!=dict(run_id=expected_run,nonce=expected_nonce,count=len(entries),head=prev): raise ValueError('invalid seal')
        if expected_count is not None and expected_count!=len(entries): raise ValueError('unexpected count')
        return dict(integrity='pass',origin='signature_valid_under_supplied_key',coverage='inconclusive',execution_assurance='not_attested',count=len(entries))
    except (KeyError,TypeError,ValueError,InvalidSignature,AttributeError,OverflowError):
        return dict(integrity='invalid',origin='inconclusive',coverage='inconclusive',execution_assurance='not_attested')
