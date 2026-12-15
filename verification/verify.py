#!/usr/bin/env python3
"""Exact replay: fractions, integer counts, no floating-point arithmetic."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement


def inverse_squared(q, eta):
    """Solve q·min(1,q/c)=1-2eta over the active intervals of c."""
    target = 1 - 2 * eta
    for j in range(len(q)):
        rem = target - sum(q[:j])
        if rem <= 0:
            break
        c = sum(x*x for x in q[j:]) / rem
        if c > 0 and q[j] <= c and (j == 0 or c <= q[j-1]):
            u = [min(Q(1), x/c) for x in q]
            y = [min(x, c) for x in q]
            a = [x-v for x, v in zip(q, y)]
            t2 = sum(z*z for z in u)
            assert sum(x*z for x, z in zip(q, u)) == target
            assert all(0 <= z <= 1 for z in u)
            # Primal/dual equality at t, and a strictly improving split for any t'<t.
            assert all(v == c*z for v, z in zip(y, u))
            assert sum(a) + c*t2 == target
            assert c*t2 > 0
            return t2, u
    raise ArithmeticError((q, eta))


def prefix_len(q, eta):
    tail = sum(q)
    for j in range(len(q)+1):
        if tail <= eta:
            return j
        tail -= q[j]
    raise AssertionError("negative cutoff")


def vv_squared_cubes(a, eta):
    """q_i = a_i³/Z. Then V² = (sum of retained a_i²)³/Z²."""
    z = sum(x**3 for x in a)
    q = [Q(x**3, z) for x in a[1:]]
    m = prefix_len(q, eta)
    return Q(sum(x*x for x in a[1:m+1])**3, z*z)


def grid():
    count = 0
    for size in range(1, 8):
        for asc in combinations_with_replacement(range(7), size):
            a = asc[::-1]
            z = sum(x**3 for x in a)
            if not z:
                continue
            q = [Q(x**3, z) for x in a]
            eps = {Q(1,100), Q(1,16), Q(1,5), Q(49,100)}
            eps |= {sum(q[j:]) for j in range(1,len(q))
                    if 0 < sum(q[j:]) < Q(1,2)}  # equality at truncation breakpoints
            for e in sorted(eps):
                b2, u = inverse_squared(q, e/4)
                support = [i for i, x in enumerate(u) if x >= Q(1,2)]
                assert len(support) <= 4*b2
                assert sum(q[i] for i in range(size) if i not in support) <= e
                assert prefix_len(q[1:], e) <= len(support)
                assert vv_squared_cubes(a, e) <= 4*b2
                assert vv_squared_cubes(a, e) <= 4*inverse_squared(q, e/18)[0]

                b2, _ = inverse_squared(q, e)
                d = e/16
                v2 = vv_squared_cubes(a, d)
                assert b2 <= 1 + v2/(2*e-d)**2
                assert b2 <= (1 + Q(16,31)**2) * max(1, v2/e**2)

                # Independent finite truncation: retain the largest m light atoms,
                # not the threshold used in the proof. Verify its guaranteed support.
                budget2 = v2/(2*e-d)**2
                m = prefix_len(q[1:], 2*e)
                assert m <= budget2
                assert b2 <= m + 1
                count += 1
    return count


def gaps():
    for n in (8, 32, 128, 512, 2048):
        # Fixed ε: same-argument comparison V(ε) ≤ const·B(ε) fails.
        e, alpha = Q(1, 8), Q(3, 16)
        q = [1-alpha] + [alpha/n] * n
        b2, _ = inverse_squared(q, e)
        m = prefix_len(q[1:], e)
        v2 = Q(m**3, n*n) * alpha**2
        assert b2 < 1 and v2 >= Q(n, 27)*alpha**2

        # Small ε: an inverse linear loss in ε cannot be removed uniformly.
        e, alpha = Q(1, n**2), Q(4, n**2)
        N = n**4
        # Exact norm² of the optimum box certificate for one heavy and N
        # equal light atoms: heavy coordinate 1 and all light coordinates 1/2.
        c = 2*alpha/N
        assert alpha/N <= c <= 1-alpha
        assert 1-alpha + alpha/2 == 1-2*e
        b2 = 1 + Q(N, 4)
        m = N - (e/16*N/alpha).__floor__()
        v2 = Q(m**3, N*N)*alpha**2
        assert b2 >= Q(N,4) and v2 <= 16*e*e*N
        assert b2 >= Q(1,64)/e**2 * max(1,v2)


if __name__ == "__main__":
    print(f"PASS: {grid()} exact probability-vector/cutoff cases (including ties and zeros)")
    gaps()
    print("PASS: five parameter scales for each of two non-comparability families")
    print("Exact arithmetic used throughout; this replay does not replace the analytic proof.")
