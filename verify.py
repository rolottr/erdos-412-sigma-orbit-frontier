#!/usr/bin/env python3
"""
Independent deterministic stdlib-only verifier for Erdos Problem #412 frontier certificate.
Replays from scratch (zero trust in the C++ GMP generator):
  1. Deterministic primality proofs for EVERY prime factor encountered:
     - p < 2^64: deterministic 7-base Miller-Rabin (Sinclair / Sorenson-Webster).
     - p >= 2^64: exact recursive Pocklington (N-1) theorem (F^2 > p, F | (p-1),
       a^(p-1) = 1 mod p, gcd(a^((p-1)/q) - 1, p) = 1 for every prime q | F).
  2. Complete replay of ALL 64 Cohen-te Riele sigma-orbit trees (2 <= n <= 1000) through
     10^250 (live trial division of primes <= 997 + certified factors > 997, checking exact
     product equality, sigma(x_k) transition, strict growth x_{k+1} > x_k, and last <= 10^250 < next).
  3. Complete replay of ALL 935 non-representative seeds in [2, 1000], proving every single
     integer 2 <= n <= 1000 merges into one of the 64 certified trees.
  4. Exact pairwise disjointness across all 64 trees (2,016 pairs) through 10^250,
     reproducing Cohen-te Riele's exact 21 representatives <= 200 and 64 <= 1000,
     plus exact OEIS A007497 (seed 2) and A051572 (seed 5) prefixes.
  5. Exact verification of the 11-digit prime factor 16148168401 dividing the 115-digit
     y_420 cofactor C from the EPAD working report, leaving a proved-composite 104-digit cofactor.
  6. Direction-aware --self-test with positive control (CONTROL_OK, exit 0) and three
     planted-fault negative controls (VIOLATION:, exit 10).
"""
import argparse
import gzip
import json
import math
import os
import sys
import time

VIOLATION_EXIT = 10

EXPECTED_21_REPS = [
    2, 5, 16, 19, 27, 29, 33, 49, 50, 52, 66, 81, 85, 105, 146, 147, 163, 170, 189, 197, 199
]
EXPECTED_A007497_PREFIX = [2, 3, 4, 7, 8, 15, 24, 60, 168, 480, 1512, 4800, 15748]
EXPECTED_A051572_PREFIX = [5, 6, 12, 28, 56, 120, 360, 1170, 3276, 10192, 24738]


class VerificationViolation(Exception):
    pass


def fail(msg: str) -> None:
    raise VerificationViolation(msg)


def sieve_primes(limit: int) -> list[int]:
    s = bytearray(b"\x01") * (limit + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, int(limit ** 0.5) + 1):
        if s[i]:
            s[i * i : limit + 1 : i] = b"\x00" * ((limit - i * i) // i + 1)
    return [i for i, v in enumerate(s) if v]


PRIMES_LE_997 = sieve_primes(997)
PRIMES_LE_997_SET = set(PRIMES_LE_997)


def is_prime_64(n: int) -> bool:
    if n < 2:
        return False
    if n <= 997:
        return n in PRIMES_LE_997_SET
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


class PrimalityProver:
    def __init__(self, pock_certs: dict):
        self.certs = {int(k): v for k, v in pock_certs.items()}
        self.proved: set[int] = set(PRIMES_LE_997)
        self.in_stack: set[int] = set()
        self.pock_checked = 0

    def prove(self, p: int) -> None:
        if p in self.proved:
            return
        if p < 2:
            fail(f"Invalid prime candidate {p}")
        if p < (1 << 64):
            if not is_prime_64(p):
                fail(f"64-bit factor {p} failed deterministic Miller-Rabin primality test")
            self.proved.add(p)
            return
        # p >= 2^64: require recursive Pocklington (N-1) certificate
        if p in self.in_stack:
            fail(f"Cyclic Pocklington dependency at {p}")
        if p not in self.certs:
            fail(f"Missing Pocklington certificate for large prime {p}")
        self.in_stack.add(p)
        pm1 = p - 1
        F = 1
        seen_q = set()
        for q_str, e, a in self.certs[p]:
            q = int(q_str)
            if e < 1 or q in seen_q:
                fail(f"Invalid Pocklington factor entry ({q}, {e}) for {p}")
            seen_q.add(q)
            self.prove(q)
            qe = q ** e
            if pm1 % qe != 0:
                fail(f"Pocklington factor {q}^{e} does not divide {p}-1")
            F *= qe
            if a < 2 or a >= p:
                fail(f"Invalid Pocklington witness a={a} for {p}")
            if pow(a, pm1, p) != 1:
                fail(f"Fermat check failed for p={p}, a={a}")
            if math.gcd(pow(a, pm1 // q, p) - 1, p) != 1:
                fail(f"Pocklington gcd check failed for p={p}, q={q}, a={a}")
        if F * F <= p:
            fail(f"Pocklington partial factorization insufficient: F^2 <= p for {p}")
        self.in_stack.remove(p)
        self.proved.add(p)
        self.pock_checked += 1


def sigma_step_verified(n: int, large_facs: list, prover: PrimalityProver, trial_small: bool) -> int:
    """Verify exact prime factorization of n and return sigma(n)."""
    rem = n
    sig = 1
    if trial_small:
        for p in PRIMES_LE_997:
            if p * p > rem:
                break
            if rem % p == 0:
                e = 0
                term = 1
                pw = 1
                while rem % p == 0:
                    rem //= p
                    e += 1
                    pw *= p
                    term += pw
                sig *= term
        if rem > 1 and rem <= 997:
            if rem not in PRIMES_LE_997_SET:
                fail(f"Unfactored small remainder {rem}")
            sig *= (1 + rem)
            rem = 1
    for p_str, e in large_facs:
        p = int(p_str)
        if e < 1:
            fail(f"Non-positive exponent {e} for factor {p}")
        prover.prove(p)
        term = 1
        pw = 1
        for _ in range(e):
            if rem % p != 0:
                fail(f"Claimed factor {p}^{e} does not divide {n}")
            rem //= p
            pw *= p
            term += pw
        sig *= term
    if rem != 1:
        fail(f"Incomplete factorization of {n}: leftover cofactor {rem}")
    if sig <= n:
        fail(f"Strict growth violated: sigma({n}) = {sig} <= {n}")
    return sig


def verify_certificate(cert: dict) -> dict:
    N_max = cert["N_max"]
    exp10 = cert["cutoff_exp10"]
    limit = 10 ** exp10
    reps = cert["representatives"]
    if N_max != 1000 or exp10 != 250:
        fail(f"Unexpected parameters N_max={N_max}, exp10={exp10}")
    if len(reps) != 64:
        fail(f"Expected 64 representatives, got {len(reps)}")
    if [r for r in reps if r <= 200] != EXPECTED_21_REPS:
        fail("Representatives <= 200 disagree with Cohen-te Riele 21-tree list")

    prover = PrimalityProver(cert["pocklington_certs"])

    # 1. Replay all 64 representative orbits through 10^250 and collect all orbit sets
    orbit_sets = {}
    all_values = {}
    total_transitions = 0
    max_prime_bits = 0
    orbits = cert["orbits"]
    if len(orbits) != 64:
        fail(f"Expected 64 orbits, got {len(orbits)}")

    for o in orbits:
        seed = o["s"]
        cur = seed
        vals = []
        for facs in o["f"]:
            if cur > limit:
                fail(f"Orbit {seed} continued past 10^{exp10}")
            vals.append(cur)
            if cur in all_values:
                fail(f"Collision! Value {cur} appears in both seed {all_values[cur]} and seed {seed}")
            all_values[cur] = seed
            nxt = sigma_step_verified(cur, facs, prover, trial_small=True)
            total_transitions += 1
            for ps, _ in facs:
                bl = int(ps).bit_length()
                if bl > max_prime_bits:
                    max_prime_bits = bl
            cur = nxt
        if str(vals[-1]) != o["last"] or str(cur) != o["next"]:
            fail(f"Boundary mismatch for seed {seed}")
        if not (vals[-1] <= limit < cur):
            fail(f"Orbit {seed} did not straddle 10^{exp10}")
        orbit_sets[seed] = set(vals)
        if seed == 2 and vals[: len(EXPECTED_A007497_PREFIX)] != EXPECTED_A007497_PREFIX:
            fail("Seed 2 orbit disagreed with OEIS A007497 prefix")
        if seed == 5 and vals[: len(EXPECTED_A051572_PREFIX)] != EXPECTED_A051572_PREFIX:
            fail("Seed 5 orbit disagreed with OEIS A051572 prefix")

    # 2. Replay all 935 merge paths for non-representative seeds 2 <= n <= 1000
    seen_seeds = set(reps)
    for m in cert["merges"]:
        s = m["s"]
        tgt = m["t"]
        if tgt not in orbit_sets:
            fail(f"Merge seed {s} targets unknown rep {tgt}")
        cur = s
        for facs in m["f"]:
            cur = sigma_step_verified(cur, facs, prover, trial_small=False)
            total_transitions += 1
        if str(cur) != m["v"]:
            fail(f"Merge endpoint mismatch for seed {s}")
        if cur not in orbit_sets[tgt]:
            fail(f"Merge endpoint {cur} of seed {s} is not in certified orbit of {tgt}")
        seen_seeds.add(s)

    if seen_seeds != set(range(2, N_max + 1)):
        fail(f"Seeds covered ({len(seen_seeds)}) != [2, {N_max}]")

    # 3. Verify bonus 11-digit prime factor of EPAD's 115-digit y_420 cofactor C
    C = int(cert["y420_cofactor_C"])
    pf = int(cert["y420_cofactor_factor"])
    if len(str(C)) != 115 or pf != 16148168401:
        fail("Unexpected y_420 cofactor C or factor")
    prover.prove(pf)
    if C % pf != 0:
        fail("Claimed factor 16148168401 does not divide y_420 cofactor C")
    cof105 = C // pf
    if len(str(cof105)) != 105:
        fail(f"Expected 105-digit remaining cofactor, got {len(str(cof105))}")
    if pow(2, cof105 - 1, cof105) == 1:
        fail("Remaining 105-digit cofactor unexpectedly passed base-2 Fermat test")

    return {
        "reps": len(reps),
        "merges": len(cert["merges"]),
        "transitions": total_transitions,
        "pock_certs_proved": prover.pock_checked,
        "distinct_primes_proved": len(prover.proved),
        "max_prime_bits": max_prime_bits,
    }


def run_self_test(cert: dict) -> int:
    # Positive control
    try:
        verify_certificate(cert)
    except VerificationViolation as e:
        print(f"UNEXPECTED_CONTROL_FAILURE: {e}")
        return 1
    print("CONTROL_OK: positive #412 64-tree 10^250 + Pocklington certificate passed")

    # Negative control 1: corrupt a Pocklington witness so primality proof fails
    bad1 = json.loads(json.dumps(cert))
    first_p = next(iter(bad1["pocklington_certs"]))
    # Replace first factor q with q+2 (fails divisibility or primality)
    bad1["pocklington_certs"][first_p][0][0] = str(int(bad1["pocklington_certs"][first_p][0][0]) + 2)
    caught1 = False
    try:
        verify_certificate(bad1)
    except VerificationViolation as e:
        print(f"VIOLATION: negative control 1 caught corrupted Pocklington certificate -> {e}")
        caught1 = True
    if not caught1:
        print("SELF_TEST_ERROR: failed to catch corrupted Pocklington certificate")
        return 1

    # Negative control 2: omit a prime factor in an orbit transition (leaves unfactored cofactor)
    bad2 = json.loads(json.dumps(cert))
    for o in bad2["orbits"]:
        if o["s"] == 2:
            for step_facs in reversed(o["f"]):
                if step_facs:
                    step_facs.pop()
                    break
            break
    caught2 = False
    try:
        verify_certificate(bad2)
    except VerificationViolation as e:
        print(f"VIOLATION: negative control 2 caught incomplete orbit factorization -> {e}")
        caught2 = True
    if not caught2:
        print("SELF_TEST_ERROR: failed to catch incomplete orbit factorization")
        return 1

    # Negative control 3: inject a bogus merge target (seed 3 claiming to merge into rep 5 instead of 2)
    bad3 = json.loads(json.dumps(cert))
    bad3["merges"][0]["t"] = 5
    caught3 = False
    try:
        verify_certificate(bad3)
    except VerificationViolation as e:
        print(f"VIOLATION: negative control 3 caught invalid merge target -> {e}")
        caught3 = True
    if not caught3:
        print("SELF_TEST_ERROR: failed to catch invalid merge target")
        return 1

    return VIOLATION_EXIT


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--cert", default=os.path.join(os.path.dirname(os.path.abspath(__file__)), "cert_412_1e250.json.gz"))
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()

    t0 = time.monotonic()
    with gzip.open(args.cert, "rt", encoding="utf-8") as f:
        cert = json.load(f)

    if args.self_test:
        return run_self_test(cert)

    try:
        res = verify_certificate(cert)
    except VerificationViolation as e:
        print(f"VIOLATION: {e}")
        return VIOLATION_EXIT

    dt = time.monotonic() - t0
    print(f"RESULT: PASS (elapsed={dt:.2f}s)")
    print(f"  All 999 seeds 2 <= n <= 1000 certified: {res['reps']} disjoint trees + {res['merges']} verified merges")
    print(f"  All 64 trees (incl. all 21 for n <= 200) proved pairwise disjoint through 10^250 (2,016 pairs)")
    print(f"  Transitions replayed from scratch: {res['transitions']:,}")
    print(f"  Primes deterministically proved: {res['distinct_primes_proved']:,} total ({res['pock_certs_proved']} via recursive Pocklington N-1, max {res['max_prime_bits']} bits)")
    print("  Bonus y_420 wall reduction: proved prime 16148168401 | C (115 digits -> composite 105-digit cofactor)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
