"""Minimal helpers for the bundled offline checker."""
import hashlib
def require(b,msg):
    if not b: raise ValueError(msg)
def digest(s):
    return hashlib.sha256(s if isinstance(s,bytes) else s.encode()).hexdigest()
