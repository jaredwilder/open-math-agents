#!/usr/bin/env python3
"""Deterministic finite-interval audit for Lean-verified 3^764 exclusions.

The script extracts congruence classes from named `no_m_<r>mod<M>` Lean
proof declarations, not from externally guessed or unverified primes.
It does not assert asymptotic density, only count within [2, 1_000_000].
"""
from pathlib import Path
import hashlib
import json
import re

root = Path(__file__).resolve().parent
lean = root / 'V41Branch-c93e.lean'
if not lean.exists():
    lean = root / 'V41Branch.lean'
raw = lean.read_bytes()
text = raw.decode('utf-8')
cases = sorted({(int(t), int(d)) for t, d in
                re.findall(r'(?m)^private theorem no_m_(\d+)mod(\d+)\b', text)})
assert len(cases) == 80, f"Expected 80 Lean-certified cases, got {len(cases)}"
assert all(0 < t < d and d == 2*t for t, d in cases)
limit = 1_000_000
excluded = bytearray(limit + 1)
for remainder, modulus in cases:
    for m in range(remainder, limit + 1, modulus):
        excluded[m] = 1
num_even = limit // 2
num_excluded = sum(excluded[2::2])
assert num_even == 500_000 and num_excluded == 189_551
print(json.dumps({
    'source': lean.name,
    'source_sha256': hashlib.sha256(raw).hexdigest(),
    'interval': 'even m with 2 <= m <= 1000000',
    'verified_class_count': len(cases),
    'even_candidates': num_even,
    'excluded_candidates': num_excluded,
    'remaining_candidates': num_even - num_excluded,
    'excluded_fraction': num_excluded / num_even,
    'classes': [{'modulus': d, 'forbidden_remainder': t} for t, d in cases],
}, indent=2))
