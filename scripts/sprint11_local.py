"""Cross-check the local tables and construct sample witnesses by integer arithmetic."""
from itertools import product
from math import isqrt
import sys

D = [[1,-5,0,0],
     [1,-3,-4,0],
     [1,-3,0,-4],
     [1,-3,0,4],
     [1,-3,4,0],
     [1,3,-4,0],
     [1,3,0,-4],
     [1,3,0,4],
     [1,3,4,0],
     [1,5,0,0],
     [3,-3,-2,-2],
     [3,-3,-2,2],
     [3,-3,2,-2],
     [3,-3,2,2]]
LIMIT = 16_900_000_000


def rows(r, factors):
    s, u, v, w = r
    a, b, c, d = factors
    return (a*s-b*u-c*v-d*w, b*s+a*u+d*v-c*w,
            c*s-d*u+a*v+b*w, d*s+c*u-b*v+a*w)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def norm(r):
    return dot(r, r)


def aligned(r):
    s, u, v, w = r
    if (s-u) % 2:
        if (s-v) % 2 == 0:
            u, v = v, u
        else:
            u, v, w = w, u, v
    assert (s-u) % 2 == (v-w) % 2 == 0
    return (s, u, v, w)


def table(r, m):
    for i, factors in enumerate(D):
        result = rows(r, factors)
        if all(z % m == 0 for z in result):
            return i, tuple(z//m for z in result)
    raise AssertionError((r, m))


def gate(n, t):
    return (n % 2 == 1 or (n % 4 == 2 and t % 2 == 1)
            or (n % 8 == 4 and t % 2 == 0) or (n % 32 == 8 and t % 4 == 0)
            or (n % 32 == 24 and t % 4 == 2))


def allowed(n, t):
    return gate(n, t) and (n+t**4) % 3 != 2


def check_tables():
    assert all(norm(d) == 26 and [x % 2 for x in d] == [1, 1, 0, 0] for d in D)
    for m in (13, 26):
        count, used = 0, set()
        for r in product(range(m), repeat=4):
            if norm(r) % m:
                continue
            i, z = table(r if m == 13 else aligned(r), m)
            assert m*m*norm(z) == 26*norm(r)
            assert m*dot(z, D[i]) == 26*r[0]
            count += 1
            used.add(i)
        assert count == (2353 if m == 13 else 18824) and len(used) == 14
        print(f"modulus={m} norm_zero={count} factors_used={len(used)}")
    choices = 0
    for n in range(96):
        if n % 16:
            for a in range(12):
                assert any(allowed(n, a+j) for j in range(1, 4 if n%2 else 13))
                choices += 1
    print(f"step_pairs={choices}")
    for n, t in product(range(128), repeat=2):
        if gate(n, t):
            r = (26*n-t**4) % 128
            assert r % 8 != 7 and r % 32 != 28 and r != 112 and r % 64 != 0
    assert 49*LIMIT > 2*802**4
    for c, k in [(49, 12), (50, 3)]:
        assert 52*802**4 >= c*(802+k)**4
        print(f"coefficient={c} step={k} slack={52*802**4-c*(802+k)**4}")


def three_squares(m):
    # A slow independent constructor for demonstration, not the finite sieve.
    for u in range(isqrt(m)+1):
        rem = m-u*u
        for v in range(isqrt(rem//2)+1):
            w = isqrt(rem-v*v)
            if w*w == rem-v*v:
                return (u, v, w)
    raise AssertionError(m)


def transform(d, X):
    # Put the coefficient vector into one of the three positive orders.
    Y = tuple(x if a >= 0 else -x for x, a in
              sorted(zip(X, d), key=lambda p: -abs(p[1])))
    typ = sorted(map(abs, d), reverse=True)
    if typ == [4, 3, 1, 0]:
        return (Y[2], Y[1], Y[0], Y[3])
    if typ == [5, 1, 0, 0]:
        vs = [(1, -2, 1, 0), (1, -2, -1, 0), (1, -2, 0, 1), (1, -2, 0, -1)]
    else:
        assert typ == [3, 3, 2, 2]
        vs = [(-1, 0, 1, 2), (0, -1, 1, 2), (-1, 0, 2, 1), (0, -1, 2, 1)]
    for v in vs:
        if dot(v, Y) % 3 == 0:
            h = dot(v, Y)//3
            new = [a-b for a, b in zip(typ, v)]
            assert sorted(map(abs, new)) == [0, 1, 3, 4]
            return transform(new, [x-h*b for x, b in zip(Y, v)])
    raise AssertionError((typ, Y))


def witness(n):
    if n < LIMIT or n % 16 == 0:
        raise ValueError("This constructor expects n >= 16900000000 and 16 not dividing n.")
    c = 50 if n % 2 else 49
    a = isqrt(isqrt((c*n-1)//2))
    t = next(i for i in range(a+1, a+(4 if n%2 else 13)) if allowed(n, i))
    assert c*n <= 2*t**4 <= 52*n
    r = aligned((t*t, *three_squares(26*n-t**4)))
    i, X = table(r, 26)
    x, y, z, w = transform(D[i], X)
    if x < 0:
        assert n % 2 == 0
        w = -abs(w)
        h = (x+y-z+w)//2
        x, y, z, w = x-h, y-h, z+h, w-h
    out = (x, y, z, abs(w))
    assert min(out) >= 0 and norm(out) == n and x+3*y+4*z == t*t
    return (*out, t)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    if len(sys.argv) > 1:
        for a in sys.argv[1:]:
            print(a, witness(int(a)))
    else:
        check_tables()
        for k in (1, 2, 4, 8, 24, 43, 95):
            n = LIMIT+k
            print(f"n={n} xyzw_t={witness(n)}")
