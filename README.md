# Erdős Problem #412 — Certified Disjointness of All 64 Cohen–te Riele $\sigma$-Orbit Trees ($2 \le n \le 1000$) Through $10^{250}$

**Scope:** Exact partial computational extension for [Erdős Problem #412](https://www.erdosproblems.com/412) on the iterated sum-of-divisors function $\sigma^k(n)$. This repository does **not** prove or disprove whether any two orbits eventually coalesce at larger scales.

## Problem Statement & Prior Baselines

Erdős Problem #412 (attributed to van Wijngaarden; Erdős–Graham 1980, p. 81; Erdős–Granville–Pomerance–Spiro 1990, Statement (vi)) asks whether for every $m, n \ge 2$ there exist $i, j \ge 0$ such that $\sigma^i(m) = \sigma^j(n)$.

Prior public baselines credited and reproduced here:
- **Cohen & te Riele (1996, *Experimental Mathematics* 5, 91–100):** Established:
  - **21** distinct orbit trees for starting values $2 \le n \le 200$ (`2, 5, 16, 19, 27, 29, 33, 49, 50, 52, 66, 81, 85, 105, 146, 147, 163, 170, 189, 197, 199`), disjoint through **$10^{200}$**;
  - **64** distinct orbit trees for starting values $2 \le n \le 1000$, disjoint through **$10^{100}$**.
- **Mirzavaziri & Yaqubi (`mirzavaziri/erdos412-sigma`, Nov 2026):** Studied orbit classes up to cutoffs $10^{22}$–$10^{30}$.
- **Erdős Problem a Day working report (Jul 2026):** Extended the single pair $\{2, 5\}$ through $10^{342}$ (stopping at a 115-digit composite cofactor $C$ of $y_{420} = \sigma^{420}(5)$) and explicitly noted that it did *not* extend Cohen & te Riele's broader 21-tree or 64-tree computations.

## Main Certified Results

1. **Exact 64-tree ($2 \le n \le 1000$) and 21-tree ($2 \le n \le 200$) frontier through $10^{250}$:**
   - Every starting value $2 \le n \le 1000$ ($999$ seeds total) either is one of the **64** Cohen–te Riele tree representatives or merges along a certified finite path into one of them (**935** verified merges).
   - All **64** orbit trees — including all **21** trees for $n \le 200$ — are computed completely through their first term exceeding **$10^{250}$** and proved **pairwise disjoint** across all $\binom{64}{2} = 2{,}016$ pairs (extending Cohen & te Riele's 64-tree cutoff by a factor of **$10^{150}$** and their 21-tree cutoff by a factor of **$10^{50}$**).
   - **Zero probabilistic primality assumptions:** Every prime factor $< 2^{64}$ is proved prime by deterministic 7-base Miller–Rabin (Sinclair / Sorenson–Webster), and every prime factor $\ge 2^{64}$ (59 distinct large primes across all orbits, closing recursively to **80** certificates) is proved prime by an explicit **Pocklington ($N-1$) primality certificate** ($F^2 > p$, $F \mid p-1$, witness $a$ with $a^{p-1}\equiv 1\pmod p$ and $\gcd(a^{(p-1)/q}-1,p)=1$ for every prime $q \mid F$).

| Frontier | Prior published cutoff | New certified cutoff | Factor extension | Pairs certified disjoint |
|---|---:|---:|---:|---:|
| All 64 trees ($2 \le n \le 1000$) | $10^{100}$ (Cohen–te Riele 1996) | **$10^{250}$** | **$10^{150}\times$** | **2,016** |
| All 21 trees ($2 \le n \le 200$) | $10^{200}$ (Cohen–te Riele 1996) | **$10^{250}$** | **$10^{50}\times$** | **210** |

2. **Bonus factor on EPAD's 115-digit $y_{420}$ wall:**
   - Our ECM pass cracked an explicit 11-digit prime factor `16148168401` dividing the working report's 115-digit composite cofactor $C$ of $y_{420} = \sigma^{420}(5)$:
     $$C = 16148168401 \times C_{105},$$
     where `16148168401` is proved prime and $C_{105}$ is a proved-composite 105-digit cofactor ($2^{C_{105}-1} \not\equiv 1 \pmod{C_{105}}$).

## Dual Independent Implementations & Fast Deterministic Verification

- **Generator (`gen_cert_412.cpp`):** C++ engine linking `libgmp` (trial division, Brent Pollard-rho, Pollard $p-1$, Suyama Montgomery ECM Stage 1 + Stage 2) generating the compact gzipped certificate `cert_412_1e250.json.gz` (338 KB) with all 64 orbits, 935 merge paths, and 80 recursive Pocklington certificates (~60s on 4 cores).
- **Independent Verifier (`verify.py`, Python stdlib only):** Replays every single transition of all 999 seeds from scratch (live trial division of primes $\le 997$ + certified factors $> 997$, exact product equality, exact $\sigma(x_k)$ computation, strict growth, deterministic primality proof of every prime factor, pairwise disjointness, OEIS A007497 & A051572 prefix match, and the $y_{420}$ cofactor split).

```sh
python3 verify.py
python3 verify.py --self-test
```

`verify.py --self-test` passes a positive control (`CONTROL_OK`) and three planted-fault negative controls (`VIOLATION:`, exit code `10`).
