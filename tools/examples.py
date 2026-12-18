"""Independent exact checks of selected examples and formulas. No numerical proof claims."""
from collections import defaultdict
from itertools import permutations, product
from math import factorial, gcd, lcm
import json


def require(ok, data):
    if not ok:
        raise AssertionError(data)


def multiply(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in zip(*b)) for row in a)


def scale(n, a):
    return tuple(tuple(n*x for x in row) for row in a)


def bracket(a, b):
    return tuple(tuple(x-y for x, y in zip(row1, row2))
                 for row1, row2 in zip(multiply(a, b), multiply(b, a)))


def adjoint():
    # Irreducible sl2 module with highest weight 2, in the basis v,fv,f^2v.
    e = ((0, 2, 0), (0, 0, 2), (0, 0, 0))
    f = ((0, 0, 0), (1, 0, 0), (0, 1, 0))
    h = bracket(e, f)
    require(bracket(h, e) == scale(2, e) and bracket(h, f) == scale(-2, f), "triple")
    f2 = multiply(f, f)
    for _ in range(4):
        f2 = bracket(e, f2)
    require(f2 == scale(24, multiply(e, e)) and f2 != scale(0, e), "fourth iterate")
    return {"e_squared": multiply(e, e), "ad_e_four_f_squared": f2}


def moments():
    count = 0
    for n in range(2, 8):
        p = (n-1,) + (-1,) * (n-1)
        x = [-sum(a*b for a, b in zip(p, v)) for v in permutations(p)]
        norm2 = sum(a*a for a in p)
        require(sum(x) == 0 and (n-1)*sum(a*a for a in x) == len(x)*norm2**2, n)
        require(max(x)*(n-1) == norm2, n)
        count += len(x)
    return count


def current_step(state, a, label):
    # e(a) on a product of commuting f(b)'s over a vector killed by every e.
    # The common degree shift is fixed by the word, so only modes and
    # coefficients are needed. The level is zero.
    after = defaultdict(int)
    for modes, coef in state.items():
        for i, b in enumerate(modes):
            after[modes[:i] + modes[i+1:]] += coef*label(a + b)
            for j in range(i+1, len(modes)):
                tail = modes[:i] + modes[i+1:j] + modes[j+1:]
                after[tuple(sorted(tail + (a+b+modes[j],)))] -= 2*coef
    return {w: c for w, c in after.items() if c}


def current_formulas():
    merges, pairs = 0, 0
    for j, s, spacing in product(range(1, 10), range(-3, 4), (1, 2, 3, 4, 6)):
        coeff = (-1)**(j-1) * factorial(j) * factorial(j-1)
        state = {(s,) * j: 1}
        for _ in range(j-1):
            state = current_step(state, spacing-s, lambda m: 7 if m == 0 else 0)
        final = s+(j-1)*spacing
        require(state == {(final,): coeff}, ("merge", j, s, spacing, state))
        state = current_step(state, -final, lambda m: 7 if m == 0 else 0)
        require(state == {(): 7*coeff}, ("last", j, s, spacing, state))
        merges += 1
        state = {(s,) * j: 1}
        for _ in range(j):
            state = current_step(state, spacing-s, lambda m: 3 if m == spacing else 0)
        require(state == {(): factorial(j)*3**j}, ("pairs", j, s, spacing, state))
        pairs += 1
    return merges, pairs


def diagrams():
    # Simply laced parents of the ordinary folds, with explicit node permutations.
    for l in range(1, 9):
        for n in (2*l-1, 2*l):
            if n >= 2:
                yield "A"+str(n), 2, list(zip(range(n-1), range(1, n))), list(reversed(range(n)))
    for n in range(4, 11):
        edges = list(zip(range(n-2), range(1, n-1))) + [(n-3, n-1)]
        yield "D"+str(n), 2, edges, list(range(n-2)) + [n-1,n-2]
    yield "E6", 2, [(0,1),(1,2),(0,3),(3,4),(0,5)], [0,3,4,1,2,5]
    yield "D4", 3, [(0,1),(0,2),(0,3)], [0,2,3,1]


def components(subset, edges):
    rest = set(subset)
    while rest:
        seen = {rest.pop()}
        while True:
            more = {j for j in rest if any(frozenset((i,j)) in edges for i in seen)}
            if not more:
                break
            rest -= more
            seen |= more
        yield seen


def folds():
    diags = subs = period_tests = 0
    for name, r, edges, sigma in diagrams():
        diags += 1
        edges = {frozenset(e) for e in edges}
        require({frozenset(sigma[i] for i in e) for e in edges} == edges, name)
        unused = set(range(len(sigma)))
        orbits = []
        while unused:
            a = min(unused)
            orb = {a}
            i = sigma[a]
            while i != a:
                orb.add(i)
                i = sigma[i]
            unused -= orb
            orbits.append(orb)
        counts = []
        for orb in orbits:
            j = min(orb)
            pairing = 2 - sum(frozenset((i,j)) in edges for i in orb if i != j)
            require(pairing in [1,2], (name, orb))
            b = 2 // pairing
            require(b == 1 or (name.startswith("A") and len(sigma) % 2 == 0), (name, b))
            counts.append((len(orb), b))
        for mask in range(1, 1 << len(orbits)):
            subs += 1
            sub = set().union(*(o for i,o in enumerate(orbits) if mask & (1 << i)))
            mixed = 0
            for comp in components(sub, edges):
                image = {sigma[i] for i in comp}
                if image != comp:
                    continue
                if any(sigma[i] != i for i in comp):
                    mixed += 1
                else:
                    require(all(sum(i in e and e <= comp for e in edges) <= 2 for i in comp),
                            (name, comp, "fixed branch"))
            require(mixed <= 1, (name, sub, mixed))
        for (size,b), period, weight in product(set(counts), range(1, 19), range(0, 37)):
            e = r if size == 1 else 1
            if weight % b or (e*(weight//b)) % period:
                continue
            u = period // gcd(period,r)
            require((weight//b) % u == 0, "parent lift")
            if period % r == 0:
                require((weight//b//u) % size == 0, "symmetric orbit")
            require(lcm(period,r) == r*u, "mode")
            period_tests += 1
    return dict(folds=diags, lifted_subdiagrams=subs, admissible_label_periods=period_tests)


def parity_loop():
    # Example 7.6 of the short paper. Test the matrix-unit bracket including
    # all four tensor parities. Use the gl extension at level zero for convenience.
    n = 3
    units = [(i,j) for i in range(n) for j in range(n)]
    basis = list(product(range(n),repeat=2))
    def act(i,j,m,vector):
        out = defaultdict(int)
        for (a,b),v in vector.items():
            if a == j:
                out[i,b] += v
            if b == j:
                out[a,i] += (-1 if m % 2 else 1)*v
        return out
    num = 0
    for (i,j),(k,l),m,r,base in product(units,units,(0,1),(0,1),basis):
        v = {base:1}
        ab = act(i,j,m,act(k,l,r,v))
        ba = act(k,l,r,act(i,j,m,v))
        c = act(i,l,m+r,v)
        d = act(k,j,m+r,v)
        require(all(ab[z]-ba[z] == (j==k)*c[z]-(l==i)*d[z] for z in basis),
                (i,j,k,l,m,r,base))
        num += 1
    return num


def run():
    merges, pairs = current_formulas()
    return {"scope": "Finite exact tests only. These do not prove the classification.",
            "sl2":adjoint(), "permutation_terms":moments(),
            "merge_tests":merges,"pairing_tests":pairs, "twisted":folds(),
            "tensor_bracket_tests":parity_loop()}


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))

