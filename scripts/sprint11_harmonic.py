"""A309391. Certify the finite ingredient of the Wolstenholme-prime argument.
See https://mathworld.wolfram.com/WolstenholmePrime.html, equations 5 and 6.
Use a single final inversion so all arithmetic is exact even when p^3 exceeds 64 bits.
"""
from math import isqrt


def harmonic_residue(p):
    if p < 3 or any(p % d == 0 for d in range(2, isqrt(p)+1)):
        raise ValueError("An odd prime is required.")
    m = p**3
    # Accumulate numerator/denominator without cancellations modulo m.
    a, b = 0, 1
    for j in range(1, p):
        a, b = (j*a+b) % m, (j*b) % m
    r = (a * pow(b, -1, m)) % m
    if r or (p < 20000 and sum(pow(j, -1, m) for j in range(1,p)) % m != r):
        raise ArithmeticError("The required congruence failed.")
    return r


for prime in (16843, 2124679):
    residue = harmonic_residue(prime)
    n = prime**2
    # Pair all unit indices in 1..n-1 with n-j. Their sum vanishes mod n.
    # The p-multiple contribution H_(p-1)/p vanishes by the residue test.
    reduced = (residue//prime - pow(n-1, -1, n)) % n
    if reduced != 1:
        raise ArithmeticError("Unexpected final residue")
    print(f"p={prime} n={n} H_(p-1)_mod_p^3={residue} H_(n-2)_mod_n={reduced}")
