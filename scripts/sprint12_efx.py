"""Exact enumeration of the Sprint 12 greedy EFX counterexample."""
from itertools import product

v = ((6, 5, 1, 6, 9), (2, 1, 8, 6, 9), (7, 5, 8, 1, 4))

def utilities(a):
    return [[sum(v[i][g] for g, owner in enumerate(a) if owner == j)
             for j in range(3)] for i in range(3)]

def efx(a):
    u = utilities(a)
    return all(u[i][i] >= u[i][j] - v[i][g]
               for i in range(3) for g, j in enumerate(a))

def welfare(a):
    u = utilities(a)
    return sum(u[i][i] for i in range(3))

valid = [a for a in product(range(3), repeat=4) if efx(a)]
best = max(map(welfare, valid))
maximizers = [a for a in valid if welfare(a) == best]
assert best == 26 and maximizers == [(2, 0, 1, 0), (2, 2, 1, 0)]
assert all(not efx(a + (j,)) for a in maximizers for j in range(3))
alternative = (0, 0, 2, 1)
assert welfare(alternative) == 25 and efx(alternative)
assert efx(alternative + (1,))
print("81 assignments checked; maximizers:", maximizers)
print("A welfare-25 alternative extends:", alternative + (1,))
