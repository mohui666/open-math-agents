#!/usr/bin/env python3
"""Exact finite check of the SixTower obstruction. Python 3.9+, standard library.

Source: https://lefttosolve.com/p/arxiv-2309.16252
LTS note 2409038 (AtTheGallows), SixTower presentation, wiki f09af3daa898afa04f3f.
LTS note 2410161 (winsid96), the extension, kernel basis and obstruction.
This script independently enumerates *all* markings and lifts, checks affine
linearity pointwise and finds a separating functional from eleven tests per
marking. It also verifies a stronger observation: neither relator, even if
imposed alone, can be satisfied by a generating pair in E. This concerns
the specified words, not Nikolov's Conjecture A.

Coordinates are low bit first. For a quotient element g choose the smallest
edge mask above g as its origin. Multiply the chosen lift on the LEFT by a
kernel vector. For a pair (x,y), the x coordinates occupy bits 0..4 and y
bits 5..9. Output bits encode x RHS(x)^(-1), y RHS(y)^(-1) in the same order.
Use --certificates for [x, y, m, mx, my] records. Each mask has dot product
one modulo two with the origin residual and all ten unit-vector residuals.
Here m is the least positive mask, mx and my are least Hamming weight masks
(ties resolved by least value) supported only on the first and second
residual respectively. All masks use the full ten-bit coordinate system.
"""
import argparse
import json
from collections import Counter
from itertools import permutations, product

BASIS = (32538984, 49376619, 69619766, 413357814, 672674181)
QUOTIENT = range(60)
FIBER = range(32)


def span(generators):
    """List the binary linear combinations, indexed by coefficient mask."""
    values = [0]
    for generator in generators:
        values += [x ^ generator for x in values]
    return values


def reach(identity, steps, multiply):
    """Finite group: positive words already include inverses."""
    seen, queue = {identity}, [identity]
    for x in queue:
        for y in steps:
            z = multiply(x, y)
            if z not in seen:
                queue.append(z)
                seen.add(z)
    return seen


def alternating_group():
    even = [p for p in permutations(range(5))
            if sum(a > b for i, a in enumerate(p) for b in p[i+1:]) % 2 == 0]
    assert len(even) == 60
    return [[even.index(tuple(g[h[i]] for i in range(5))) for h in even] for g in even]


def extension(A):
    """Build E in the edge module semidirect A5, then index E by g*32+k."""
    def translate(g, indices):
        return tuple(sorted(A[g][i] for i in indices))

    cosets = sorted({translate(g, (0, 1, 2)) for g in QUOTIENT})
    assert len(cosets) == 20 and set().union(*cosets) == set(QUOTIENT)
    vertices = [[cosets.index(translate(g, c)) for c in cosets] for g in QUOTIENT]

    def move(g, edge):
        return tuple(sorted(vertices[g][i] for i in edge))

    edges = sorted({move(g, (0, 10)) for g in QUOTIENT})
    assert len(edges) == 30
    perm = [[edges.index(move(g, e)) for e in edges] for g in QUOTIENT]

    def action(g, mask):
        assert 0 <= mask < 2**30
        return sum(1 << j for i, j in enumerate(perm[g]) if mask >> i & 1)

    def mul(p, q):
        c, g = p
        d, h = q
        return c ^ action(g, d), A[g][h]

    E = reach((0, 0), ((62881828, 3), (1046097924, 19)), mul)
    fibers = [sorted(c for c, g in E if g == i) for i in QUOTIENT]
    assert len(E) == 1920 and all(len(f) == 32 for f in fibers)
    kernel = span(BASIS)
    assert sorted(kernel) == fibers[0]
    coords = {c: i for i, c in enumerate(kernel)}
    origins = [f[0] for f in fibers]
    for g in QUOTIENT:
        assert sorted(origins[g] ^ k for k in kernel) == fibers[g]

    # (k,g)*(l,h) = (k + g.l + c(g,h), gh) in the chosen section.
    action_table = [[coords[action(g, k)] for k in kernel] for g in QUOTIENT]
    assert any(row != list(FIBER) for row in action_table)  # noncentral
    section = [[32*A[g][h] + coords[origins[g] ^ action(g, origins[h]) ^
                                    origins[A[g][h]]] for h in QUOTIENT]
               for g in QUOTIENT]

    def encoded_product(i, j):
        g, k = divmod(i, 32)
        h, l = divmod(j, 32)
        return section[g][h] ^ k ^ action_table[g][l]

    return encoded_product


def presentation(size, mul):
    """Compute inverses and powers once, using the group operation only."""
    def powers(x):
        p = [0]
        while True:
            y = mul(p[-1], x)
            if not y:
                return [p[i % len(p)] for i in range(-6, 19)]
            p.append(y)
            assert len(p) <= size

    table = [powers(x) for x in range(size)]
    inv = [row[5] for row in table]

    def comm(a, b):
        return mul(mul(a, b), inv[mul(b, a)])

    def residual(x, y):
        u, v = table[x], table[y]
        tail = mul(mul(u[0], v[12]), u[0])  # x^-6 y^6 x^-6
        def W(m, n):
            return mul(mul(mul(u[6+m], v[6-n]), u[6+m]), tail)
        def difference(z, a, b):
            rhs = mul(table[comm(a, z)][9], inv[comm(b, z)])
            return mul(z, inv[rhs])
        s, t = W(12, 3), W(18, 2)
        return difference(x, s, t), difference(y, inv[s], inv[t])

    return inv, comm, residual


def check(verbose):
    A = alternating_group()
    def mul(g, h):
        return A[g][h]

    inverse, comm, quotient_residual = presentation(60, mul)
    commutators = {comm(g, h) for g, h in product(QUOTIENT, repeat=2)}
    assert len(reach(0, commutators, mul)) == 60  # A5 is perfect
    multiply = extension(A)
    _, _, residual = presentation(1920, multiply)

    # Any subgroup projecting onto A5 contains some lift of this pair.
    # All such lifts generate E, so the kernel is contained in Phi(E).
    # The derived subgroup projects onto A5, hence it is the whole E.
    assert len(reach(0, (3, 19), mul)) == 60
    for i, j in product(FIBER, repeat=2):
        assert len(reach(0, (3*32+i, 19*32+j), multiply)) == 1920

    generating = [(x, y) for x, y in product(QUOTIENT, repeat=2)
                  if len(reach(0, (x, y), mul)) == 60]
    assert len(generating) == 2280
    first = [p for p in generating if quotient_residual(*p)[0] == 0]
    second = [p for p in generating if quotient_residual(*p)[1] == 0]
    markings = [p for p in generating if quotient_residual(*p) == (0, 0)]
    assert first == second == markings and len(markings) == 120

    def orbit(x, y):
        def conjugate(g, z):
            return A[A[g][z]][inverse[g]]
        return {(conjugate(g, x), conjugate(g, y)) for g in QUOTIENT}
    orbits = [orbit(16, 18), orbit(17, 20)]
    assert [len(o) for o in orbits] == [60, 60] and set.union(*orbits) == set(markings)

    def dot(m, v):
        return bin(m & v).count("1") % 2

    def weight(m):
        return bin(m).count("1"), m

    certificates, details = [], []
    sizes = Counter()
    single_solutions = [0, 0]
    for x, y in markings:
        def evaluate(z):
            a, b = residual(x*32 + (z & 31), y*32 + (z >> 5))
            assert a < 32 and b < 32
            return a + 32*b

        origin = evaluate(0)
        singles = [evaluate(1 << i) for i in range(10)]
        columns = [origin ^ v for v in singles]
        masks = [m for m in range(1, 1024)
                 if dot(m, origin) and all(dot(m, v) for v in singles)]
        mask = min(masks)
        mx = min((m for m in masks if m < 32), key=weight)
        my = min((m for m in masks if m & 31 == 0), key=weight)
        certificates.append([x, y, mask, mx, my])
        # Cross-check every affine prediction by direct evaluation in E.
        values = [evaluate(z) for z in range(1024)]
        assert values == [origin ^ delta for delta in span(columns)]
        assert all(dot(m, v) for m in (mask, mx, my) for v in values)
        single_solutions[0] += sum((v & 31) == 0 for v in values)
        single_solutions[1] += sum((v >> 5) == 0 for v in values)
        counts = Counter(values)
        assert set(counts.values()) == {64} and len(counts) == 16
        sizes[len(counts), counts[origin]] += 1
        source_mask = {(16, 18): 0x00C, (17, 20): 0x200}.get((x, y))
        if source_mask is not None:
            assert all(dot(source_mask, v) for v in values)
            details.append(dict(pair=[x, y], origin=origin, columns=columns,
                                mask=hex(mask), source_mask=hex(source_mask),
                                first_mask=hex(mx), second_mask=hex(my)))
    assert single_solutions == [0, 0]
    report = dict(order=1920, quotient_order=60, kernel_order=32, noncentral=True,
                  frattini_lift_pairs_checked=1024, perfect=True,
                  quotient_pairs_checked=3600, quotient_generating_pairs=len(generating),
                  generating_markings=len(markings), single_markings=[len(first), len(second)],
                  single_solutions=single_solutions,
                  orbit_sizes=[len(o) for o in orbits], lifts_checked=1024*len(markings),
                  solutions=0, residual_profile=[
                      dict(image_size=i, linear_kernel_size=k, markings=n)
                      for (i, k), n in sorted(sizes.items())],
                  representatives=details, affine_checks=len(certificates))
    if verbose:
        report["certificates"] = certificates
    return report


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to keep all verification assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificates", action="store_true")
    print(json.dumps(check(parser.parse_args().certificates), sort_keys=True))
