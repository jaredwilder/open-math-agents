# Odd exponent, sole repeated odd prime 3^7

Target: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.

**Status:** complete exhaustive arithmetic search, kernel-checked logical checker and initial-state bridge, one nontrivial kernel replay checkpoint; NOT yet a completed kernel proof of the target or a points claim.

## Argument
Let P be the set of simple odd prime divisors other than 3, a the 2-adic exponent. The balance is
`(2^a+1)*2188*prod(p+1)=2^(a+1)*2187*prod(p)`.
The forced chain is 547 -> 137 -> 23. Each simple prime has a unique source and 547 is already sourced by 2188. The chain's shifts consume two factors of 3, and odd a ensures another from the binary seed. Thus at most four more factors of 3 occur in the shifts.

From a known prefix X (including the forced chain), with every prime below N accounted for, any new prime p in [N,2N-1) has p+1=2^i*3^j*d, where d is a squarefree subproduct of open members of X and j is within the remaining ledger. Every odd factor of p+1 is <N. For each d and j the window has at most one such i. Composite exclusion is by a proper small divisor or a failing Fermat test; pseudoprimes are conservatively retained.

A prefix is impossible if its abundance is already at least 4374/2188. For the remaining tail use the path bound B(q)=(q+1)/(q-1). Assign each tail vertex one smaller odd child other than 3 if available; unique source makes the selected edges a union of paths. Their terminals either attach to a distinct open prime, consume a distinct unit of the remaining 3 ledger, or are of the form 2^k-1. Hence their combined contribution is at most B(N)^(opens+ledger)*(N+1)/(N-3). The last factor is the geometric telescoping bound for distinct Mersenne-form terminals. Multiply by the prefix and (1+2^-262)*2188/2187; strict inequality below 2 contradicts the balance.

The exact GMP search of this tree closed all 2,353 partitions (18,204,054 windows, 7,725,829 inclusions/branch calls) and never reached the 100-bit failure cutoff. Largest observed window was 73 bits. The cutoff is a failure guard, not an assumed bound. The full search can be reproduced with:

```sh
g++ -O3 search_partition.cpp -lgmpxx -lgmp -o search_partition
./search_partition odd
```

Partitioned search mode: `./search_partition odd 2` prints initial tasks; `./search_partition task [splitdepth] < taskfile` evaluates or subdivides one task. An UNRESOLVED line or nonzero status is failure.

## Lean
Core2187Odd.lean compiles under Lean 4.33.1 and the pinned formal-conjectures checkout (9097e2f90e66d2f6244209cb1c07f7120d17ec53). The `initial` and `chunk_sound` theorems were audited: propext, Classical.choice, Quot.sound only. The finite computational replay is the remaining gate; do not submit this research file as an exact-target proof.

Credit: @ryansolves' CoreHighSearch at 540284089b2b912df1895455e5aa2ded79b72a0b; @aroth01 PR #42246; @adammcarter for the merged balance and path/tail lemmas. Adaptation and new arithmetic search for 3^7 are distinct from the earlier 3^5 case. The even 3^7 branch is already claimed by PR #43804 and is not resubmitted here.
