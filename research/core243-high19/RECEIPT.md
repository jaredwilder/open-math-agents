# Core 243 high-exponent branch — NOT SUBMISSION READY

Exact event leaf: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R2.H2 (1 point).

Hypotheses: sole repeated odd prime 3, exponent 5, 2^20 divides the 2-adic valuation, and 5,7,19 divide n. The candidate proves the valuation is at most 261.

Derived balance: (2^m+1) * 244 * product(p+1) = 2^(m+1) * 243 * product(p). Forced support {5,7,19,31,61}. At most five total factors of three in the successor product. A prime z dividing the binary seed must exist with z = 2 mod 3 and z = 1 mod 2^21; it spends one ledger unit. The reserve cut rejects a prefix that spends all five units before including such a prime.

Exact GMP arithmetic enumeration (cutoff 2^100, no branch reached cutoff): 367169 windows, 8516 excess, 97595 upper-tail kills, 126574 reserve kills, 232684 inclusion branches; largest window 49 bits; zero unresolved. Improved terminal-weight bound: 192417 windows, zero unresolved. These are search receipts, not Lean theorem certificates.

Lean 4.33.1 warningAsError checked Core243High19.chunk_sound and Core243High19.initial. Axioms: propext, Classical.choice, Quot.sound. The binary modular exponentiation is proved correct. The whole theorem requires the fullCheck reduction; local 603-window benchmark timed out after 45s. Exact source is High19Exact.pending.lean; never submit until the full proof passes the official-format checker.

First cold-check job cba2ce8f03 failed to resolve a cached import. Isolated dependency links repaired; replacement job e0a6d4af9a started with 1500s timeout, status running at the final observation. No official PR or credit claimed.
