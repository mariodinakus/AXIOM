"""Independent finite congruence checks; not a proof of the unbounded theorem."""
for q in (8, 16, 32, 64, 128, 256):
    squares = {i*i % q for i in range(q)}
    triples = {
        ((t2-3*y-4*z)**2+y*y+z*z) % q
        for y in range(q) for z in range(q) for t2 in squares
    }
    got = {(a+b) % q for a in triples for b in squares}
    assert got == set(range(q)), (q, sorted(set(range(q))-got))
    print("original", q, len(got))

for q in (3,5,7,11,13,17,19,23,25,27,49,81,121,125,169,243,343):
    squares = {i*i % q for i in range(q)}
    binary = {(10*y*y+24*y*z+17*z*z) % q for y in range(q) for z in range(q)}
    got = {(a+b) % q for a in binary for b in squares}
    assert got == set(range(q)), (q, sorted(set(range(q))-got))
    print("odd Q", q, len(got))
