#!/usr/bin/env python3
"""Deterministic verification suite for Tool 16:
Higher-Dimensional Darmon Big Image, Uniform Frey-Mazur, Witt-2 Collapse,
Uniform GFE Counting, Repaired (4,5,p), and Concrete Beal Closures
((3,4,17), Stoll Conj 8.6 & (5,5,59), (3r,4m,13k) & p = 13 mod 24, (7,7,11)).

Reproduce (assertions required, no -O; requires Python 3, NumPy, SymPy, PARI/GP + elldata):
  python3 -B scripts/verify.py | cmp - scripts/verify.log

Zero timestamps, zero hostnames, zero nondeterministic randomness.
All GP errors, including diagnostics with a zero exit code, fail this run.
"""
from __future__ import annotations

import ast
import hashlib
import itertools
import multiprocessing as mp
import os
import subprocess
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from math import gcd, isqrt, prod
from pathlib import Path

from sympy import factorint, isprime, primerange

if not __debug__ or sys.flags.optimize:
    raise SystemExit("Assertions required: run without -O or PYTHONOPTIMIZE.")

# Optional fallback for hosts where PARI/GP + elldata live in /root/wave11b_beal/deps/usr
_DEPS = Path("/root/wave11b_beal/deps/usr")
if (_DEPS / "bin" / "gp").exists():
    os.environ["PATH"] = str(_DEPS / "bin") + os.pathsep + os.environ.get("PATH", "")
    _ld = os.environ.get("LD_LIBRARY_PATH", "")
    os.environ["LD_LIBRARY_PATH"] = (
        str(_DEPS / "lib/x86_64-linux-gnu") + (os.pathsep + _ld if _ld else "")
    )
    os.environ["GP_DATA_DIR"] = str(_DEPS / "share/pari")

# ============================================================================
# PART 1: THEOREMS I-IV, PVT (5,p,3) BYPASS & REPAIRED BONUS (4,5,p)
# ============================================================================
def reduced(rows, p):
    """Unique RREF basis over F_p; preserve no zero rows."""
    a = [list(row) for row in rows]
    r = 0
    for j in range(len(a[0]) if a else 0):
        i = next((i for i in range(r, len(a)) if a[i][j] % p), None)
        if i is None:
            continue
        a[r], a[i] = a[i], a[r]
        m = pow(a[r][j], -1, p)
        a[r] = [z*m % p for z in a[r]]
        for i, row in enumerate(a):
            if i != r and (c := row[j] % p):
                a[i] = [(x-c*y) % p for x, y in zip(row, a[r])]
        r += 1
        if r == len(a):
            break
    return tuple(tuple(x) for x in a[:r])


def check_fields():
    """Enumerate all N for each test. Test the form on a complete F_p-basis."""
    from itertools import product, permutations
    from collections import Counter
    from random import Random
    from math import gcd
    rng = Random(11001213)

    def test(p, f, d):
        q, q0 = p**f, p**d
        k = range(q)
        powers = [p**j for j in range(f)]
        digits = [tuple(x//pw % p for pw in powers) for x in k]
        def val(v):
            return sum(x % p * pw for pw, x in zip(powers, v))
        add = [[val(x+y for x,y in zip(A,B)) for B in digits] for A in digits]
        neg = [val(-x for x in A) for A in digits]
        def plus(a,b): return add[a][b]
        def minus(a,b): return add[a][neg[b]]
        # Exhaustive primitive polynomial search: the orbit of X has q-1 distinct units.
        for mod in digits[1:]:
            if not mod[0]:
                continue
            logs = {0: -1}
            exps = []
            x = 1
            while x not in logs:
                logs[x] = len(exps)
                exps.append(x)
                t = digits[x]
                x = val(z-t[-1]*a for z,a in zip((0,)+t[:-1], mod))
            if len(exps) == q-1 and x == 1:
                break
        assert len(exps) == q-1 and x == 1
        def mul(a,b): return exps[(logs[a]+logs[b]) % (q-1)] if a and b else 0
        def power(a,n): return exps[(logs[a]*n) % (q-1)] if a else 0
        def div(a,b):
            assert b
            return mul(a,power(b,-1))
        k0 = [x for x in k if power(x,q0)==x]
        assert len(k0)==q0
        cosets = {logs[x] % ((q-1)//(q0-1)) for x in k[1:] if mul(x,x) in k0}
        assert len(cosets) == gcd(2,f//d)
        def trace(x, m):
            z = 0
            for _ in range(f//m):
                z, x = plus(z,x), power(x,p**m)
            return z
        tr = [trace(x,1) for x in k]
        assert all(t<p for t in tr)
        def normmat(goal):
            return [(x,y) for x in k0 for y in k0 if plus(mul(x,x),mul(y,y))==goal]
        Ns = normmat(neg[1])
        assert len(Ns) == q0 - (1 if q0%4==1 else -1)
        def N(z, x, y):
            a,b = z
            return plus(mul(a,x),mul(b,y)), minus(mul(a,y),mul(b,x))
        # Choose a non-base-field coefficient. Also check existence and nonscalarity for all c.
        def reflection(c):
            def b(x,y): return trace(mul(c,mul(x,y)), d)
            w = next(w for w in k[1:] if b(w,w))
            v = div(mul(2,w),b(w,w))
            R = [minus(x, mul(b(x,w),v)) for x in k]
            assert R[w]==neg[w] and all(R[R[x]]==x for x in k)
            assert any(R[x]!=mul(R[1],x) for x in k[1:])
            assert all(b(R[x],R[y])==b(x,y) for x in powers for y in powers)
            return R
        for c in k[1:]:
            R = reflection(c)
        c = p
        R = reflection(c)
        # Full rank k^8 by field elimination, independent of symplectic/trace test.
        def rank(A):
            a = [list(x) for x in A]
            r = 0
            for j in range(len(a[0])):
                i = next((i for i in range(r,len(a)) if a[i][j]), None)
                if i is None:
                    continue
                a[i], a[r] = a[r], a[i]
                for i in range(r+1, len(a)):
                    u = div(a[i][j],a[r][j])
                    a[i] = [minus(x,mul(u,y)) for x,y in zip(a[i],a[r])]
                r += 1
            return r
        def omega(u,v,c=c):
            x,y = u
            a,b = v
            return tr[mul(c,minus(mul(x,b),mul(y,a)))]
        def form(X,Y):
            return sum(omega(u,v) for u,v in zip(X,Y)) % p
        def graph(z,X):
            (a,b),(e,h) = X
            r,s = N(z,R[a],R[e])
            t,u = N(z,R[b],R[h])
            return X+((r,t),(s,u))
        def basis(m):
            for j in range(2*m):
                for x in powers:
                    v = [0]*(2*m)
                    v[j] = x
                    yield tuple(zip(v[::2],v[1::2]))
        def flat(X): return sum(X,())
        def unpack(X): return sum((digits[x] for x in flat(X)),())
        def act(g,X):
            a,b,c1,d1 = g
            return tuple((plus(mul(a,x),mul(b,y)),plus(mul(c1,x),mul(d1,y))) for x,y in X)
        gl = []
        while len(gl)<24:
            a,b,c1,d1 = g = tuple(rng.choice(k0) for _ in range(4))
            if mul(a,d1)!=mul(b,c1):
                gl.append(g)
        graphs, small = set(), {}
        for z in Ns:
            H = [graph(z,X) for X in basis(2)]
            assert all(not form(X,Y) for X in H for Y in H)
            assert rank([flat(X) for X in H])==8
            hg = reduced(map(unpack,H),p)
            assert len(hg)==4*f and p**len(hg)==q**4
            graphs.add(hg)
            for g in gl:
                assert all(act(g,X)==graph(z,act(g,X[:2])) for X in H)
            # Coordinate x and coordinate y give the identical subspace of k^4.
            S = [tuple(u[0] for u in X) for X in H if any(u[0] for u in X)]
            assert len(S)==2*f and all(not u[1] for X in H if any(u[0] for u in X) for u in X)
            small[reduced((sum((digits[x] for x in v),()) for v in S),p)] = S
        assert len(graphs)==len(small)==len(Ns)
        # Signed permutation orbits on all subspaces, and their intersection with this N-family.
        all_signed = list(product(permutations(range(4)), product((1,-1),repeat=4)))
        assert len(all_signed)==384
        todo = set(small)
        stats = Counter()
        while todo:
            key = min(todo)
            orbit = Counter()
            for idx,sgns in all_signed:
                rows = [sum((digits[v[j] if s>0 else neg[v[j]]] for j,s in zip(idx,sgns)),()) for v in small[key]]
                orbit[reduced(rows,p)] += 1
            assert len(set(orbit.values()))==1 and len(orbit)*orbit[key]==384
            inc = set(small).intersection(orbit)
            assert key in inc and inc<=todo
            stats[(len(orbit),len(inc),orbit[key])] += 1
            todo -= inc
        # Split Cartan scalar and two-element orbit exceptions.
        scal = {x for x in k[1:] if mul(x,x)==neg[1]}
        assert len(scal)==(2 if q%4==1 else 0)
        for x in k[1:]:
            y = neg[power(x,-1)]
            assert (x==y)==(x in scal)
            orbit = {x,neg[x],power(x,-1),neg[power(x,-1)]}
            assert len(orbit)==(2 if x in scal or x in (1,neg[1]) else 4)
        print(f"R5 p={p}, f={f}, k0=F_(p^{d}), mod(low first)={mod} + x^{f}, scalar-cosets={len(cosets)}, c-tested={q-1}, N={len(Ns)}, |H|={q**4}, Fp/k rank={4*f}/8, GL samples={len(gl)}, (O4 orbit, in family, stabilizer):multiplicity={dict(sorted(stats.items()))}")
        # §6.3. Transport second copy by Frobenius; choose its trace scalar accordingly.
        d0 = exps[1]
        c2 = power(mul(c,d0),p)
        Mset = [(a,b) for a in k for b in k if plus(mul(a,a),mul(b,b))==neg[power(d0,-1)]]
        assert len(Mset)==q-(1 if q%4==1 else -1)
        def pair(z,X):
            def block(z,U,V):
                A,B=N(z,U[0],V[0])
                C,D=N(z,U[1],V[1])
                return (power(A,p),power(C,p)),(power(B,p),power(D,p))
            return X+block(Mset[0],*X[:2])+block(z,*X[2:])
        def pairform(X,Y):
            return (form(X[:4],Y[:4])+sum(omega(u,v,c2) for u,v in zip(X[4:],Y[4:])))%p
        A = list(basis(4))
        labels = set()
        for z in Mset:
            H = [pair(z,X) for X in A]
            labels.add(tuple(H))
            # Graph outputs for a basis determine the graph, both projections are bijective.
            assert len(reduced((unpack(X[4:]) for X in H),p))==8*f
            assert all(not pairform(X,Y) for X in H for Y in H)
            g = (1,exps[1],0,1)
            gp = tuple(power(a,p) for a in g)
            assert all(act(g,X[:4])+act(gp,X[4:])==pair(z,act(g,X[:4])) for X in H)
        assert len(labels)==len(Mset)
        print(f"R6.3 twisted pair, nonprime coefficient d0={d0}, both projections full, graphs={len(labels)}")
    for parameters in [(3,2,1),(3,3,1),(3,4,1),(3,4,2),(5,2,1),(5,3,1),(5,4,1),(5,4,2),(7,2,1)]:
        test(*parameters)



def check_modules():
    import numpy as np
    from itertools import product
    I = lambda n: np.eye(n,dtype=np.int64)
    def block(A,B):
        return np.block([[A,np.zeros((len(A),len(B)),dtype=np.int64)],
                         [np.zeros((len(B),len(A)),dtype=np.int64),B]])
    def sympl(n):
        a = np.zeros((n,n),dtype=np.int64)
        return np.block([[a,I(n)],[-I(n),a]])
    def test(p):
        def inv(A):
            a=np.array(reduced(np.hstack([A,I(len(A))]).tolist(),p),dtype=np.int64)
            assert np.array_equal(a[:,:len(A)],I(len(A)))
            return a[:,len(A):]
        def span(A):
            return reduced(A.T.tolist(),p)
        def zero(A):
            assert not np.any(A%p)
        def hyp(A,u): return block(A,u*inv(A).T)%p
        # Both flags share their second character. A 2x2 natural representation
        # has cyclotomic multiplier det; for the 3x3 block use its hyperbolization.
        generators = []
        for u in (1,2):
            a = I(2) if u==1 else np.diag([1,u])
            b = I(3) if u==1 else np.diag([3,u,4])
            if u==1:
                a[0,1]=b[0,1]=b[1,2]=1
                assert len(span(a-I(2)))==1 and len(span(b-I(3)))==2
                assert (b-I(3))[0,1]*(b-I(3))[1,2]==1
            generators.append((u,a,hyp(b,u)))
        x,y=next((x,y) for x,y in product(range(p),repeat=2) if (x*x+y*y+1)%p==0)
        N = np.array([[x,y],[-y,x]])
        zero(N.T@N+I(2))
        params=[]
        for i,w in enumerate([2,6],1):
            n = 2*w
            Jw=sympl(w//2)
            Jz=block(Jw,Jw)
            J4=block(Jz,Jz)
            L=np.kron(N,I(w))
            plus=np.vstack((I(n),L))
            minus=np.vstack((I(n),-L))
            B=np.hstack((plus,minus@inv(2*Jz)))%p
            J=sympl(n)
            zero(B.T@J4@B-J)
            assert len(span(B))==2*n
            # U=<e1>, T=<e1,e2>; Ann(T) and Ann(U) are explicit in the dual basis.
            D=I(2*n)[:,[0]+list(range(n+2,2*n))]
            A=I(2*n)[:,[0,1]+list(range(n+1,2*n))]
            Q=I(2*n)[:,[1,n+1]]
            zero(D.T@J@D)
            zero(D.T@J@A)
            assert len(span(D))+len(span(A))==2*n
            assert span(np.hstack((D,Q)))==span(A)
            zero(Q.T@J@Q-sympl(1))
            acts=[]
            for g in generators:
                u,W=g[0],g[i]
                Z=block(W,W)
                W4=block(Z,Z)
                G=hyp(Z,u)
                zero(W4.T@J4@W4-u*J4)
                zero(W4@B-B@G)
                assert span(G@D)==span(D) and span(G@A)==span(A)
                assert span(np.hstack((D,G@Q-Q@np.diag([u,1]))))==span(D)
                acts.append(W4)
            params.append((B@D%p,B@A%p,B@Q%p,J4,acts))
        (D,A,Q,J,gs),(d,a,q,j,hs)=params
        labels=set()
        for t in range(1,p):
            s=np.diag([t,-pow(t,-1,p)])
            zero(s.T@sympl(1)@s+sympl(1))
            m=len(J)+len(j)
            H=np.zeros((m,m//2),dtype=np.int64)
            H[:len(J),:D.shape[1]]=D
            H[len(J):,D.shape[1]:-2]=d
            H[:len(J),-2:]=Q
            H[len(J):,-2:]=q@s
            zero(H.T@block(J,j)@H)
            assert len(span(H))==m//2
            assert span(H[:len(J)])==span(A) and span(H[len(J):])==span(a)
            for g,h in zip(gs,hs):
                assert span(block(g,h)@H)==span(H)
            labels.add(span(H))
        assert len(labels)==p-1
        print(f"G p={p}: J2/J3 nonsplit, twisted equivariant W^4 -> H(Z), dims D=({D.shape[1]},{d.shape[1]}), Dperp=({A.shape[1]},{a.shape[1]}), H(M)=2, distinct invariant Lagrangians={len(labels)}, dim={m//2}/{m}, projections fixed")
    for p in (5,7,11):
        test(p)




def check_witt():
    """W2. Tower comparisons use exponents and rational monotone majorants, never floats."""
    from fractions import Fraction as F
    from itertools import combinations_with_replacement
    from math import comb, gcd, isqrt, prod

    E, T0, R, h, s, L = 4096, 60000, 20000, 20040, 2, 1 << 66
    sigma = lambda ds: sum(F(1, d) for d in ds)
    caps = [u for u in combinations_with_replacement(range(2, 8), 3) if sigma(u) < 1]
    assert max(map(sigma, caps)) == F(41, 42) == sigma((2, 3, 7))
    # A sorted triple with largest entry > 7 can only fail the capped test
    # if both smaller entries are 2, which already fails the original test.
    assert all(sigma((a, b, 7)) < 1 for a in range(2, 8)
               for b in range(a, 8) if (a, b) != (2, 2))
    for e in [*range(2, 8*E+2), E**200-1, E**200, E**200+1, 2**100000+1]:
        j = (e+E-1)//E
        d, rem = divmod(e, j)
        assert rem*E < e and 2 <= d <= E and d >= min(e, 7)
        assert (d == e if e <= E else 2*d >= E)
    M = comb(R+2, 2)
    assert R < h < T0-R
    p = next(x for x in range(E+1, 2*E, 4) if all(x % a for a in range(2, isqrt(x)+1)))
    dim = sum((r+1)*((T0-r)*p+1) for r in range(R+1))
    assert dim == M*(p*(T0-F(2*R, 3))+1)
    assert sum(i*(R+1-i) for i in range(R+1))*3 == M*R
    def bad(d):
        return sum((R+1-i)*((p*(h*d-(d-1)*i)+d-1)//d) for i in range(R+1))
    spare = dim - sum(map(bad, (2, 3, 7)))
    excess = F(R, 126) - (3*h-T0)
    assert excess > 2 and spare >= M*(p*excess-2) > 0
    rate = min(F(h*d-9*(d+2), d) for d in range(2, E+1))
    assert rate == 20022
    r = rate*(1-F(1, E))
    assert r < min(h, T0-h)
    gains = [r*(w+v+1) - h*w - (T0-h)*v - F(T0, E) - F(2*T0, 10**6)
             for w, v in [(0,0), (0,1), (1,1)]]
    assert min(gains) == gains[-1] > 1
    print("III/W2", "p", p, "M", M, "dim", dim, "dim minus constraints", spare,
          "slope", excess, "gain(K=10^6)", gains[-1], "including w1=0", gains[1])

    a1 = T0*(1+T0)
    a2 = a1*(1+a1)
    assert a1 == 3600060000 < 2**32 and a2 < 2**64 and 2+a1+a2 < L
    c, M0, delta, C = F(1, L**10), L*L, F(1, L**20), L**100
    Cs, rho, zeta, Mt = C+4, F(1, L**200), F(1, L**200), L**1300
    l, Dmax = comb(L+2, 2), M0+3*h
    # k below is only a lower envelope for K. Divide inequalities by
    # their largest power of K before using 1/K <= 1/k.
    k = L**1000
    assert l <= L**2 and k > 10**6 and 1 < M0 < k
    assert 4*c*L**2 == F(4, L**8) < F(1, 2*E)
    # H > K^100, log y <= y (y>=1), log 2 < 1, log 3 < 2
    assert k*k > M0*k and (1-4*c)*k > 1 and 2+L+2*L**2 < F(k, 2*E)
    assert l*l < 2*c*k and 2*L+4*c+F(l,k) < M0 and c*k > 1
    assert 3*h == 60120 and 3*h*E <= 3*h*E*E < L
    assert l*(2*l+1)+3+9*E < L**10
    assert max(M0+1, 1+2*L, 3*E*(1+3*h)) < L**10
    assert L**10+2 < L**11 and 1+L**21 < k
    assert T0*(2*E+1) < L and (2*E+2)*L**11 <= L**13
    assert max(L*L**13+L**11, (2*L+1)*L**11) < L**20
    assert s*L < L**2 and 2*L+1+L**2 < L**3
    assert L**3 < k*(1-delta) and 2*L+2 < k*(c-delta)
    assert Dmax+F(2*L,k)+2*L**20 < C-1 and 2*L**2 < C
    print("III/elimination a1,a2,L", a1, a2, L, "short rows", l, "degrees+energy PASS")

    L0, W0, Us = 4*s*s, comb(s+2, 3), 3*s**3*2**s
    assert (L0, W0, Us) == (16, 4, 96)
    gi = 40000*Cs
    ai, li = 4*gi*L**200, 128*s*W0
    bi, r0 = L0*ai, 1+F(1,8*s)
    kap, Cdim = 10000*bi, (2*L0*ai)**W0
    assert gi < L**101 and ai < L**302 and bi < L**303 and li == 1024
    assert F(2, ai) < rho/gi and s*s+F(s,ai) < L0
    assert Cdim < L**1212 and r0*(kap+1)*li < L**306
    # Exact minimal j with (17/16)^j >= (kappa+1)/lambda.
    def enough(j):
        return 17**j >= ((kap+1)*li << (4*j))
    lo, hi = 0, 1
    while not enough(hi):
        lo, hi = hi, 2*hi
    while hi-lo > 1:
        mid = (hi+lo)//2
        if enough(mid):
            hi = mid
        else:
            lo = mid
    assert not enough(hi-1) and enough(hi) and 17**hi < L**306 << (4*hi)
    assert max(10**6,24*s,L0,W0,(2*Us)**s,2160*s*L0*Us,
               gi,ai,bi,Cdim,li,kap,L**306,L**200) < Mt
    # EV 2817: (1+1/(24s))^2 < r0 and log r0 >= 1-1/r0.
    assert (1+F(1,24*s))**2 < r0 and 1-1/r0 > F(1,24*s)
    b = 100_000_000                 # log2(B)
    u = 5*b                         # log2(log2(K))
    power_Q, power_n = 2, 20
    assert Mt == 2**(66*1300) and 66*1300*1000 == 85_800_000 < b
    assert u > 4*b and u > 17 and 2**17 > 66*1000
    assert power_n >= 2*power_Q and power_n > 1   # Q^2 | n, n>K
    # X=B K^20 > K^2. From log 2 > 1/2, log H > X^3/2 > 10000 X.
    assert k*k > 20000 and 10000 > 100 and 100*Mt < k*k
    assert 3*b < 4*2**30 and 30 < u and 3*power_n+4 == 2**6
    assert u+7 == 500_000_007
    print("III/EV thresholds minimal mask exponent", hi, "log2 B", b,
          "log2 log2 K", u, "log2(X^3) < 2^", u+6, "tower4 top", u+7)

    # EV 3929-3941, 8138-8178. j0 >= rho*T/3 follows from rho*T >= 9.
    assert 0 < rho < F(1,4) and 0 < zeta <= 1 and 0 < delta < M0
    assert 2*rho*C < delta/2 and max(3*rho*Dmax,(C+1)*zeta,F(2,k)) < delta/8
    assert delta/2-3*rho*Dmax-F(2,k) > (C+1)*zeta
    assert C+2+rho < Cs and C+2 < k and rho*k > 9
    assert 3/rho <= k*k and (k*C+2) < k*k
    # log r <= 1+K²(2+2K+sqrt(Hobs)), sqrt(Hobs) > K^3.
    assert 2+2*k < k*k and 4 < k and 1+4*k**3 < k**power_n
    assert L*(k+11*L)+k*C+1 < k**5 and k**5+k*C+1 < k**6
    assert 6 < 99 and C+F(2,k) < 3*(C+1) and 1+1 < 2*(C+1)
    # Interval width > e^(9600 X); after deletions >= ceil(e^(901X)).
    assert 10000-400 > 1000+2 and 2**(1000-901) > 1+3+1 and 400 < 901
    assert 900 < 901 < 999 and 2**(999-901) > 2 and 10*k > 4/rho
    assert 20*k < 9*k*k and 30*k < 249*k*k
    assert 3+(k*C+1)*k**20+k**5 < k**30
    assert (399-9,399-249) == (390,150)
    for N, cap, xy_cap, prod_cap, bez_cap, short_cap in (
        (3, L, L**3, L**2, L**10, s+L**4),
        (3*E, L**200, L**203, L**201, L**206, L**205),
    ):
        D = 0
        for _ in range(N):
            D = 2*D+s
        assert D == 2**(N+1)-2 and D < cap
        if N == 3:
            assert D == 14 and 2**(6*E)*s > L
        else:
            assert N+1 == 12289 and 2**(N+1) < L**200
        xy = s+2*E*D
        cp = L*D
        assert xy+1 < xy_cap and cp < prod_cap
        # log_l of a sum of t terms costs at most ceil(log2 t).
        err = s+cp+N.bit_length()
        corrected = 1+max(s, N*(1+cp)+err)
        assert corrected < bez_cap and s+L*xy < short_cap
        assert max(xy_cap, prod_cap, bez_cap, short_cap) < k
        assert 1+max(s*(k*M0+1), short_cap) < k*k
        digits = k*L**11
        assert max(k*k,(digits+1)*s)+digits.bit_length() < k**20
        print("III/lifts groups", N, "bound D=2^%d-2" % (N+1), "CRT+Bezout+digits PASS")
    print("III/probe and simulation envelopes PASS (exact integer/rational witnesses)")

    # Small W2: polynomial pullback in four formal slots, not pointwise tests.
    p, T, R, h = 13, 9, 2, 3
    ds = (5,7,11)
    one = {(0,0,0,0):1}
    def axpy(z, f, c):
        for u, x in f.items():
            v = (z.get(u,0) + c*x) % p
            if v:
                z[u] = v
            else:
                z.pop(u, None)
    def mul(f,g):
        z = {}
        for u, x in f.items():
            for v, y in g.items():
                w = tuple(a+b for a,b in zip(u,v))
                z[w] = (z.get(w,0)+x*y) % p
        return {u:c for u,c in z.items() if c}
    def powers(f,n):
        out = [one]
        for _ in range(n):
            out.append(mul(out[-1],f))
        return out
    laws = {}
    for sign in (1,-1):
        base = {(1,0,0,0):1,(0,1,0,0):sign}
        pos = {(0,0,1,0):1,(0,0,0,1):sign}
        for i in range(1,p):
            assert comb(p,i) % p == 0
            pos[(i,p-i,0,0)] = -(comb(p,i)//p)*sign**(p-i)
        laws[sign] = powers(base,T*p), powers(pos,R)
    def shift(u,sign):
        i,j,I,J = u
        a,b = laws[sign]
        return mul(mul(a[i],b[I]), {(0,j,0,J):1})
    def act(poly,sign):
        z = {}
        for m,c0 in poly.items():
            axpy(z,shift(m,sign),c0)
        return z
    def ok(m,d):
        i,j,I,J = m
        return d*i+p*(d-1)*I >= d*h*p
    swap = lambda u: (u[1],u[0],u[3],u[2])
    mons = [(i,(T-I-J)*p-i,I,J) for I in range(R+1) for J in range(R-I+1)
            for i in range((T-I-J)*p+1)]
    space = set(mons)
    assert len(space) == comb(R+2,2)*(p*(T-F(2*R,3))+1)
    basis, witness, under = {}, None, 0
    for m in mons:
        assert swap(m) in space
        col = shift(m,-1)
        assert col.keys() <= space and act(col,1) == {m:1}
        i,j,I,J = m
        if j == J == 0:
            # Interpret the second argument as a Witt increment.
            for x,y,A,B in shift(m,1):
                assert x+p*A == i+p*I-(y+p*B) and A+B <= I
                if i+p*I >= h*p and y+p*B <= 8*p and x+p*A < h*p:
                    under += 1
        if witness or I+J == 0 or not (ok(m,ds[0]) and ok(swap(m),ds[1])):
            continue
        col = {u:v for u,v in col.items() if not ok(u,ds[2])}
        w = {m:1}
        while col:
            pivot = min(col)
            if pivot not in basis:
                basis[pivot] = (col,w)
                break
            old, ow = basis[pivot]
            c0 = -col[pivot]*pow(old[pivot],-1,p)
            axpy(col,old,c0)
            axpy(w,ow,c0)
        if not col and w:
            witness = w
    assert witness and under
    frames = [witness, {swap(m):v for m,v in witness.items()}, act(witness,-1)]
    for d,frame in zip(ds,frames):
        assert frame and frame.keys() <= space and all(ok(m,d) for m in frame)
    print("III/formal W2 mod", p, "dim", len(mons), "three frame supports",
          [len(f) for f in frames], "degree lower-bound failures in toy derivatives", under)

    # A unit target 1^7+2^3=3^2. Verify the exact CRT, Bezout residue
    # correction and Taylor column translation at toy simulation primes.
    def bez(a,b):
        if not b:
            return a,1,0
        g,y,x = bez(b,a%b)
        return g,x,y-(a//b)*x
    def complements(gs,bs):
        powers = [a**b for a,b in zip(gs,bs)]
        return [prod(powers)//n for n in powers]
    def coeff(xs):
        g,v = xs[0],[1]
        for n in xs[1:]:
            g,a,b = bez(g,n)
            v = [a*i for i in v]+[b]
        assert g == 1 and sum(a*b for a,b in zip(xs,v)) == 1
        return v
    gs, ds, bs = [1,2,3], [7,3,2], [4,6,5]
    q = coeff(complements(gs,bs))
    for ell in [5,7,11]:
        mod = ell**s
        lifted = []
        for g in gs:
            prev = prod(lifted)
            v = 1+prev*(((g-1)*pow(prev,-1,mod))%mod)
            assert v > 0 and gcd(v,prev*ell) == 1 and v % mod == g % mod
            lifted.append(v)
        mult = prod(lifted)**(2*max(ds))
        x,y = [mult*((a*pow(mult,-1,mod))%mod) for a in (1,8)]
        for a,g,d in zip([x,y,x+y],lifted,ds):
            t,rem = divmod(a,g**d)
            assert rem == 0 and t%mod == 1
        cp = complements(lifted,bs)
        q0 = [a%mod for a in q]
        err = 1-sum(a*b for a,b in zip(q0,cp))
        assert err % mod == 0
        q1 = [a+err*b for a,b in zip(q0,coeff(cp))]
        assert sum(a*b for a,b in zip(q1,cp)) == 1
        assert all((a-b)%mod == 0 for a,b in zip(q1,q))
        J, j0, sim = 8,4,9
        assert sim < s*(J+1-j0)
        z = 1
        for i in range(18):
            for j in range(min(j0,i)+1):
                target = comb(i,j)*z**(i-j)
                helper = sum(comb(i,u)*x**(i-u) * comb(u,j)*(z-x)**(u-j)
                             for u in range(j,min(i,J)+1))
                assert (target-helper) % (ell**sim) == 0
    print("III/unit target CRT, Bezout correction, Taylor translation mod ell^9 PASS")

def check_uniform():
    from math import gcd, lcm
    from fractions import Fraction as F
    from itertools import combinations_with_replacement, product
    from collections import Counter
    import sympy as sp
    # Local data must have two equal minima. Equation imposes further
    # constraints, so this test deliberately includes a larger space.
    C = Counter()
    for E in combinations_with_replacement(range(2,10),3):
        if sum(F(1,e) for e in E)>=1:
            continue
        a,b,c=E
        cap = next(h for h in [(4,4,4),(3,4,4),(3,3,4),(2,5,5),(2,4,5),(2,3,7)]
                   if all(x>=z for x,z in zip(E,h)))
        f = [min(E[i],lcm(E[i-1],E[i-2])) for i in range(3)]
        assert f==[a,b,min(c,lcm(a,b))]
        ex=(a,b) in [(2,3),(3,3),(2,4)]
        assert (sum(F(1,x) for x in f)==1)==ex
        if not ex:
            assert all(x>=z for x,z in zip(f,cap))
        n = 4 if a>=3 else 7
        assert max(cap)<=n and sum(F(1,x) for x in cap)<=1-F(1,12 if n==4 else 42)
        for X0 in product(range(5),repeat=3):
            if min(X0):
                continue
            D=max(e*x for e,x in zip(E,X0))
            coeff=[D-e*x for e,x in zip(E,X0)]
            for X in product(range(5),repeat=3):
                if min(X):
                    continue
                raw=[u+e*x for u,e,x in zip(coeff,E,X)]
                d=min(raw)
                m=[w-d for w in raw]
                if m.count(0)!=2:
                    continue
                i=m.index(max(m))
                assert d==max(u-z for u,z in zip(coeff,m))<=D and m[i]>=f[i]
                if d<D:
                    assert not (D-d)%lcm(E[i-1],E[i-2]) and m[i]>=D-d
                if X0.count(0)>=2 and X.count(0)>=2:
                    assert d==D and m[i]>=E[i]
                    C["pairwise"]+=1
                C["d=D" if d==D else "d<D"]+=1
    assert all(C[i] for i in ("d=D","d<D","pairwise"))
    print("IV local valuation and truncation checks",dict(C))
    # Positive CRT representatives. Both choices of the primitive triples.
    primes=[5,7,11,13,17]
    for units in [True,False]:
        triples = [(1 if units else 3**j,2**j,(1 if units else 3**j)+2**j) for j in range(1,6)]
        facts=[[sp.factorint(x) for x in v] for v in triples]
        support=sorted({int(l) for row in facts for col in row for l in col})
        coef=[1]*3
        powers=[[1]*3 for _ in primes]
        mod=lcm(*primes)
        for l in support:
            i,={k for row in facts for k in range(3) if l in row[k]}
            v=[int(row[i].get(l,0)) for row in facts]
            D=sum(-m*(mod//p)*pow(mod//p,-1,p) for m,p in zip(v,primes))%mod or mod
            assert 0<D<=mod
            for j,p in enumerate(primes):
                assert (D+v[j])%p==0
                powers[j][i]*=l**((D+v[j])//p)
            for h in range(3):
                if h!=i:
                    coef[h]*=l**D
        for p,V,triple in zip(primes,powers,triples):
            assert all(gcd(V[j],V[j-1])==1 for j in range(3))
            assert units or min(V)>1
            terms=[coef[i]*x**p for i,x in enumerate(V)]
            assert terms[0]+terms[1]==terms[2]
            assert tuple(x//gcd(*terms) for x in terms)==triple
        print(f"IV CRT unit_base={units} same coefficient bit lengths={list(map(int.bit_length,coef))} exponents={primes}, distinct reduced triples={triples}")
    # GP: map three positive rational points back in each case, then clear
    # denominators simultaneously. The quartic map is degree two. Accept a
    # multiple only when it has a rational lift, checked by exact square tests.
    gp = r"""
ck(b,s)=if(!b,error(s));
{
example(m,n,r,side)=
  my(l=2,u=1,v=1,signv=if(side==0,1,-1),d,aa=0,bb=0,P,E,H,slope,expected,xx,yy,i,j,Q,xq,yq,root,U,V,pairs=List(),ns=List(),L=1,k=lcm(m,n),coeff,bbases,terms,coefs,exps,found=0);
  if(side==0,
    if(n==4,
      l=5; u=2; for(i=1,r-1,u+=l^i*lift(Mod(-(u^2+1)/l^i,l)/Mod(2*u,l))); if(u<=2,u+=l^r),
      v=2^r-1),
    if(side<0,v=2^r+1,u=2^r+1));
  d=u^m+signv*v^n;
  ck(d && d%l^r==0 && (u*v)%l!=0 && (side==0 || sign(d)==side),"seed");
  if(n==3 && m==2,
     bb=d; P=[-signv*v,u]; expected=3*v^2/(2*u));
  if(m==3,
     bb=-432*d^2; P=[12*d/(u+signv*v),36*d*(u-signv*v)/(u+signv*v)];
     expected=6*(u^2-signv*u*v+v^2)/(u-signv*v));
  if(n==4,
     aa=-signv*d; P=[-signv*v^2,u*v]; expected=(2*v^4-signv*u^2)/(2*u*v));
  E=ellinit([aa,bb]);
  ck(E.disc!=0 && ellisoncurve(E,P),"curve");
  slope=(3*P[1]^2+aa)/(2*P[2]);
  H=ellmul(E,P,2);
  ck(slope==expected && denominator(slope)>1 && H[1]==slope^2-2*P[1] && denominator(H[1])>1,"Nagell-Lutz");
  forstep(i=1,121,2,
    Q=ellmul(E,P,i);
    if(#Q!=2 || Q[1]==0,next);
    [xx,yy]=Q;
    if(m==3,
       U=(36*d+yy)/(6*xx); V=signv*(36*d-yy)/(6*xx);
       if(U+signv*V==0,next);
       ck(Q==[12*d/(U+signv*V),36*d*(U-signv*V)/(U+signv*V)],"cubic inverse"),
       if(n==3,
          U=abs(yy); V=-signv*xx,
          root=-signv*xx;
          if(!issquare(root,&V),next);
          V=abs(V); U=abs(yy/V);
          ck(xx==-signv*V^2 && yy^2==(U*V)^2,"quartic preimage")));
    ck(U^m+signv*V^n==d,"inverse equation");
    if(U<=0 || V<=0 || valuation(U,l)!=0 || valuation(V,l)!=0,next);
    if(setsearch(Set(Vec(pairs)),[U,V]),next);
    listput(pairs,[U,V]); listput(ns,i);
    L=lcm(L,lcm(denominator(U),denominator(V)));
    if(#pairs==3,break));
  ck(#pairs==3 && L%l,"not enough points");
  L*=l+1;
  while(vecmin(vector(#pairs,j,min(L^(k/m)*pairs[j][1],L^(k/n)*pairs[j][2])))<=1,L*=l+1);
  coeff=abs(d)*L^k/l^r;
  ck(type(coeff)=="t_INT" && coeff>0,"common coefficient");
  coefs=if(!side,[1,1,coeff],[1,coeff,1]);
  exps=if(!side,[m,n,r],if(side<0,[m,r,n],[n,r,m]));
  for(j=1,#pairs,
      U=L^(k/m)*pairs[j][1]; V=L^(k/n)*pairs[j][2];
      bbases=if(!side,[U,V,l],if(side<0,[U,l,V],[V,l,U]));
      ck(vecmin(bbases)>1 && gcd(bbases)==1 && denominator(bbases)==1,"primitive");
      terms=vector(3,i,coefs[i]*bbases[i]^exps[i]);
      ck(terms[1]+terms[2]==terms[3],"integer equality"));
  print("IV ",exps," seed=",[u,v]," d=",d," l=",l," slope=",slope," denom(2P.x)=",denominator(H[1])," multiples=",Vec(ns)," common coefficient bits=",logint(coeff,2)+1," primitive solutions=",#pairs);
}
for(s=-1,1,for(r=7,9,example(2,3,r,s));for(r=4,7,example(3,3,r,s));for(r=5,7,example(2,4,r,s)))
print("IV GP END")
"""
    out=subprocess.run(["gp","-q","-f","-s","128M"],input=gp,capture_output=True,text=True,check=True)
    if out.stderr:
        raise RuntimeError(out.stderr)
    assert out.stdout.count("primitive solutions=3")==30 and out.stdout.rstrip().endswith("IV GP END")
    print(out.stdout,end="")



def check_signatures():
    import sympy as sp
    from fractions import Fraction as F
    from itertools import product
    from math import gcd
    x,t,u,b,a=sp.symbols("x t u b a")
    f=5*x**6-12*x**5+10*t*x**3+t**2
    f1=x**2-x-1
    f2=5*x**2-2*x+1
    assert sp.expand(f.subs(t,1)-f1**2*f2)==0
    assert sp.resultant(f1,f2,x)==45
    assert sp.factor(sp.discriminant(f,x))==2**12*3**6*5**5*t**8*(t-1)**2
    assert sp.expand(3*(x-1)**4+8*(x-1)**3+6*(1+t)*(x-1)**2-(1+t)**2)==3*x**4-4*x**3+6*t*x**2-12*t*x+4*t-t**2
    for r in (5,7,11):
        g=(r-1)//2
        D=sum(sp.Rational(r,r-j)*sp.binomial(r-j,j)*u**j*x**(r-2*j) for j in range(g+1))
        assert sp.cancel(D.subs(x,x-u/x)-x**r+u**r/x**r)==0
        assert sp.expand(sp.discriminant(D+t,x)-(-1)**g*r**r*(t*t+4*u**r)**g)==0
        if r==5:
            assert sp.expand(D.subs(u,-1)+2-(x+2)*f1**2)==0
        for j in [-1,1]:
            F0=sp.Poly(D.subs(u,-1)+j*2,x)
            sq=sp.gcd(F0,F0.diff())
            assert sq.degree()==g and sp.gcd(sq,sq.diff()).degree()==0
            assert sp.div(F0,sq**2)[1].is_zero
        assert sp.n_order({5:3,7:3,11:13}[r],r)==r-1
    # The two Frobenius actions on Kummer classes in unramified Q_9.
    for z,co in [(2,-3),(-1,3)]:
        s2=z*(z-1)
        X=sp.Poly((-27+36*z-8*z*z+8*z*x)**8-(1+co*x),x)
        assert all(int(i)%9==0 for i in X.rem(sp.Poly(x*x-s2,x)).all_coeffs())
    A=-27+36*t-8*t*t
    assert sp.expand(A*A-64*t**3*(t-1)+(8*t-9)**3)==0
    for z,expected in [(F(-1,8),-32),(F(9,8),F(27,4))]:
        assert -27+36*z-8*z*z+8*z*F(3,8)==expected
        poly=sp.Poly(sp.expand(64*f.subs({t:sp.Rational(z.numerator,z.denominator),x:x+2})),x)
        coeff=poly.all_coeffs()
        assert all(c%5==0 for c in coeff[2:]) and coeff[-1]%25 and coeff[1]%5 and coeff[0]%25==20
        assert sp.discriminant(poly)%5**5==0 and sp.discriminant(poly)%5**6!=0
    # Riemann-Hurwitz at 0 for X0(10), via order-4 action on P^1(F5).
    pi={i:(None if i==0 else -pow(i,-1,5)%5) for i in range(5)}
    pi[None]=0
    cycles={frozenset((i,j)) for i,j in pi.items()}
    assert sorted(map(len,cycles))==[1,1,2,2]
    assert -8+sum(4-gcd(4,e) for e in (1,3,2,-6))==2
    print("B/P/10: Dickson polys, double roots, Kummer signs, discriminants, (1,1,2,2) and genus 2 PASS")
    # Re-enumerate the two-cubes residue count directly from the printed lists.
    D=set(map(int, """43 49 61 79 97 151 157 169 187 205 259 265 277 295 313
367 373 385 403 421 475 481 493 511 529 583 589 601 619 637
691 697 709 727 745 799 805 817 835 853 907 913 925 943 961
1015 1021 1033 1051 1069 1123 1129 1141 1159 1177 1231 1237 1249 1267 1285""".split()))
    count=cs=combined=0
    for j in range(1,4464720,2):
        if gcd(j,4464720)!=1:
            continue
        count+=1
        z=j%5 in (2,3) or j%78 in (17,61) or j%106 in (51,103,105) or j%1296 in D
        cs+=z
        combined+=(z or j%3==2)
    assert (count,cs,combined)==(1078272,677256,910104)
    assert F(combined,count)==F(2917,3456)
    print(f"T1 unit, CS and combined residue counts={count},{cs},{combined}")
    gp = r"""
E=ellinit([6,-7]); W=elltwist(E,-3);
if(E.j!=2048/3 || ellglobalred(E)[1]!=72 || ellglobalred(W)[1]!=24,error("Kraus"))
print("T1 ",ellidentify(E)[1][1]," / ",ellidentify(W)[1][1]," j=",E.j)
Q=[[0,0,1,0,-7],[1,-1,0,12,8],[0,1,0,-2,0],[0,0,0,3,0],[0,0,0,-3,6],[0,0,0,-24,48],[0,0,0,24,-16]];
for(i=1,7,W=ellinit(Q[i]);print(ellidentify(W)[1][1]," ",vector(4,j,ellap(W,[5,7,11,17][j]))))
"""
    out=subprocess.run(["gp","-q","-f"],input=gp,capture_output=True,text=True,check=True)
    if out.stderr:
        raise RuntimeError(out.stderr)
    import ast
    lines=out.stdout.strip().splitlines()
    assert len(lines)==8 and "72a1 / 24a4" in lines[0]
    V={w:ast.literal_eval(tr) for w,tr in (s.split(" ",1) for s in lines[1:])}
    assert list(V)==["27a1","54a1","96a1","288a1","864a1","864b1","864c1"]
    print(lines[0])
    def leg(x,q):
        z=pow(x,(q-1)//2,q)
        return z-q if z>1 else z
    for j,q in enumerate([5,7,11,17]):
        traces={-sum(leg(a**3+3*r*a-2*s*s,q) for a in range(q))
                for r,s in product(range(q),repeat=2) if (r**3+s**4)%q}
        traces.add(leg(-3,q)*(q+1))
        print("3B q",q,"good/bad traces",sorted(traces),"reference",[v[j] for v in V.values()])
        if q==7:
            for d in [1,-3]:
                w=leg(d,q)*V["54a1"][j]
                assert w==-1 and all(0<abs(w-z)<13 for z in traces)
        if q==17:
            w=leg(6,q)*V["96a1"][j]
            assert w==6 and w not in traces
            assert {int(p) for z in traces for p in sp.factorint(abs(w-z)) if p>=13}=={13}
            assert all(leg(-6,p)==-1 for p in [13,17])
    for d,x0,y0,expected in [(-3,F(-1,9),F(1,3),(-3,6)),(-6,F(-2,9),F(1,3),(-24,48)),(2,2,1,(24,-16))]:
        assert (3*d*d*x0,-2*d**3*y0*y0)==expected
    print("3B: I,V and M,R local conflicts; three rational specializations PASS")




def check_classes():
    """Test both Cartan counts and construct Borel classes over nontrivial narrow class groups."""
    import subprocess
    import re

    gp = r"""
default(realprecision,140)
setrand(11)
req(v,s)=if(!v,error(s));
uv(b)=vector(2^#b.zk,i,(-1)^bittest(i-1,0)*prod(j=1,#b.fu,b.fu[j]^bittest(i-1,j)));
pos(b,u)=vecmin(nfeltsign(b,u))>0;
unitspos(b)=select(a->pos(b,a),uv(b));
detideal(b,M)=idealmul(b,matdet(M[1]),idealmul(b,M[2][1],M[2][2]));
\\ Steinitz basis, exact determinant and an LLL reduction of the integral trace lattice.
pairform(b,ide,au,p)={
  my(G=nfhnf(b,[ide,vector(matsize(ide)[2],i,1)]),D=detideal(b,G),r=rnfsteinitz(b,G),v=bnfisprincipal(b,r[2][2],3),Q,k=#b.zk);
  req(!v[1],"Steinitz");
  req(idealhnf(b,D)==idealhnf(b,au),"det ideal");
  Q=apply(z->nfbasistoalg(b,z),r[1])*matdiagonal([1,nfbasistoalg(b,v[2])]);
  Q=Q*matdiagonal([au/matdet(Q),1]);
  req(matdet(Q)==au,"orientation unit");
  req(nfhnf(b,[Q,[1,1]])==G,"lattice");
  my(M=Q~*matdiagonal([1,p])*Q/au);
  req(matdet(M)==p&&pos(b,M[1,1]),"positive Gram");
  for(i=1,2,for(j=1,2,req(denominator(nfalgtobasis(b,M[i,j]))==1,"integrality")));
  my(E=matrix(2,2*k,i,j,if((j-1)\k+1==i,Mod(b.zk[1+(j-1)%k],b.pol),0)),T=apply(z->nfelttrace(b,z),E~*M*E));
  req(matdet(T)==b.disc^2*nfeltnorm(b,p),"trace determinant");
  my(R=qflllgram(T,1));
  return([R~*T*R,E*R,R,M]);
}

\\ Enumerate a^2+c^2=pi^2 via trace. Check the exact dual box independently.
\\ Then use projective rank-two lattices, changing one factor at each prime of I.

r3(pol,t)={
  my(B=bnfinit(pol,1),g=#B.zk,p=Mod(t,pol),I=idealhnf(B,p),F=idealfactor(B,p),m=#F[,2],N=bnrinit(B,[1,vector(g,i,1)]));
  my(L=rnfinit(B,x^2+1,1),C=nfinit(L.polabs),w=nfrootsof1(C)[1],e=B.fu[1]);
  req(bnfcertify(B)&&N.no>1&&pos(B,p)&&abs(nfeltnorm(B,e))==1&&e^2!=1,"R3 data");
  req(vecmax(F[,2])==1&&gcd(nfeltnorm(B,p),2*B.disc)==1,"R3 conductor");
  my(T=matrix(g,g,i,j,nfelttrace(B,B.zk[i]*B.zk[j])),cut=nfelttrace(B,p^2),S=qfminim(T,cut,,2),V=S[3],sq=Map(),pair=0,integral=0,ide=Map(),example);
  my(H=T^-1,box=vector(g,i,my(d=sqrtint(floor(cut*H[i,i])));[-d,d]),nexact=0);
  forvec(v=box,if(v*T*v~<=cut,nexact++));
  req(#V*2==S[1]&&S[1]+1==nexact,"exact dual-box count");
  mapput(sq,nfalgtobasis(B,0),0);
  for(i=1,#V,my(a=nfbasistoalg(B,V[,i]));mapput(sq,nfalgtobasis(B,a^2),a));
  for(i=0,#V,
    my(a=if(i,nfbasistoalg(B,V[,i]),0),c);
    if(!mapisdefined(sq,nfalgtobasis(B,p^2-a^2),&c),next);
    req(a^2+c^2==p^2,"norm equation");
    if(a&&c,example=[lift(a),lift(c)]);
    forstep(j=1,if(a,-1,1),-2,forstep(k=1,if(c,-1,1),-2,
      my(z=rnfeltreltoabs(L,j*a+x*k*c),J=idealhnf(C,z),r=0);
      mapisdefined(ide,J,&r);mapput(ide,J,r+1);pair++;
      forstep(s=-1,1,2,
        my(M=[j*a,-s*k*c;k*c,s*j*a],U=M/p);
        req(M~*M==p^2*matid(2)&&U~*(p*U)==p*matid(2),"exact isometry");
        req((e*U)~*(p*e*U)==p*e^2*matid(2)&&e^2*p!=p,"unit similitude");
        if(denominator(nfalgtobasis(B,a/p))==1&&denominator(nfalgtobasis(B,c/p))==1,
           req(a*c==0,"extra integral rotation");integral++)
      )
    ))
  );
  req(matsize(Mat(sq))[1]==#V+1,"distinct squares up to sign");
  my(Z=Mat(ide));
  req(pair>=12&&integral==8&&vecmax(Z[,2])<=w&&#Z[,1]<=3^m&&pair<=3^m*w,"R3 counts");
  my(J=if(B.no>1,B.gen[1],1),R=idealhnf(B,1),AA=[R,J],BB=[R,J]);
  for(i=1,m,
     my(ti=(i%2)+1,D=F[i,1]);
     BB[ti]=idealdiv(B,BB[ti],D);
     my(c1=bnfisprincipal(B,idealmul(B,BB[1],BB[2]),0),c0=bnfisprincipal(B,J,0),shift=bnfisprincipal(B,idealfactorback(B,Vec(F[,1])[1..i],vector(i,j,1)),0));
     req(c1==vector(#B.cyc,j,(c0[j]-shift[j])%B.cyc[j])~,"Steinitz shift")
  );
  req(idealintersect(B,idealdiv(B,BB[1],AA[1]),idealdiv(B,BB[2],AA[2]))==R,"forward Hom");
  req(idealintersect(B,idealdiv(B,AA[1],BB[1]),idealdiv(B,AA[2],BB[2]))==I,"reverse Hom");
  my(T1=nfbasistoalg(B,idealchinese(B,F,vector(m,i,i%2))),T2=nfbasistoalg(B,idealchinese(B,F,vector(m,i,i))),G=[1,T1;0,1]*[1,0;T2,1],P=matdiagonal([1,p]));
  my(X=G~*P*G,V0=G^-1);
  req(matdet(G)==1&&V0~*X*V0==P,"SL2 alignment");
  for(i=1,m,
    my(D=F[i,1]);
    req(nfmodpr(B,T1,D)==i%2&&nfmodpr(B,T2,D)==i,"CRT");
    req(nfmodpr(B,(X*V0)[1,2],D)==0&&nfmodpr(B,(X*V0)[2,2],D)==0,"root line")
  );
  for(j=0,3,
    my(Z1=if(j%2,p,T1),U=[1,Z1;0,1]*[1,0;j,1],Y=U~*P*U);
    req((denominator(nfalgtobasis(B,U[1,2]/p))==1)==(denominator(nfalgtobasis(B,Y[1,2]/p))==1&&denominator(nfalgtobasis(B,Y[2,2]/p))==1),"Gamma test")
  );
  print("R3/R4 ",[pol,B.no,N.no,bnfsignunit(B),lift(p),vector(m,i,[F[i,1].p,Vec(bnrisprincipal(N,F[i,1],0))]),example,w,#Z[,1],2*pair,2*3^m*w,integral]);
}
\\ The nonzero denominator column would give M = t/s times the identity.

cart(q)={
  my(z=ffprimroot(ffgen(q^2,'t)),one=z^0,g=z^(q+1),tr=z+z^q,zero=z-z,Id=one*matid(2));
  for(s=0,1,
    my(V=List(),scalar=0,U=List(),twos=0);
    for(i=0,q-2+2*s,
      my(a,M);
      if(!s,a=g^i;M=[a,zero;zero,-one/a],
        a=z^((q-1)/2+(q-1)*i);
        my(c=(a-a^q)/(z-z^q),d=a-c*z);
        M=[d,-g*c;c,d+c*tr];
        req([one,z]*M==a*[one,z],"multiplication basis")
      );
      req(matdet(M)==-one&&apply(u->u^q,M)==M,"Fq, det -1");
      my(sc=if(s,a^q==a,a^2==-one),hits=0);
      for(j=0,q-2,if(M==g^j*Id,hits++));
      req(sc==hits,"denominator column test");scalar+=sc;
      my(orb=Set([M,-M,M^-1,-(M^-1)]));
      req(#orb==if(sc||(!s&&a^2==one),2,4),"Cartan orbit");
      if(#orb==2,twos++);listput(U,orb);listput(V,M)
    );
    req(#Set(Vec(V))==q-1+2*s&&scalar==2*(q%4==1),"scalar count");
    my(no=#Set(Vec(U)));
    req(4*no==#V+twos,"orbits count");
    print("R3 CARTAN ",[q,if(s,"nonsplit","split"),#V,scalar,no])
  )
};
\\ For each pair, enumerate the full trace-form isometry coset and keep precisely
\\ the K-linear maps. The two columns on the vectors (1,0), (0,1) determine W.

autlist(G)={
  my(Z=qfauto(G),D=List([matid(#G)]),k=1,z);
  while(k<=#D,for(j=1,#Z[2],z=D[k]*Z[2][j];if(!setsearch(Set(Vec(D)),z),listput(D,z)));k++);
  req(#D==Z[1],"automorphism closure");
  return(D);
}
checkpairs(F)={
  my(n=#F,g=#F[1][1]/2,fix=0,pairs=0);
  for(i=1,n,
    my(U=F[i],AUT=autlist(U[1]),gx=qfisominit(U[1]));
    for(j=i,n,
      my(V=F[j],iso=qfisom(gx,V[1]));
      if(iso==0,req(i!=j,"missing identity");next);iso=iso^-1;
      req(iso~*U[1]*iso==V[1],"isometry direction");
      my(anti=0,proper=0);
      for(k=1,#AUT,
        my(Y=U[2]*(AUT[k]*iso),M=Y*(V[3]^-1),W=matconcat([M[,1],M[,g+1]]));
        if(W*V[2]!=Y,next);
        req(W~*U[4]*W==V[4],"K-isometry");
        if(matdet(W)==1,proper++,req(matdet(W)==-1,"sign");anti++)
      );
      req(proper==2*(i==j),"unexpected proper isometry");
      if(anti,req(anti==2,"anti count");if(i==j,fix++,pairs++))
    )
  );
  req(n==fix+2*pairs,"improper orbits");
  return([fix,fix+pairs]);
}
\\ In these CM fields every O_L unit belongs to the base field (checked).
\\ For each conductor f, enumerate O_L-ideal classes A prime to 2 and local
\\ units mod f*O_L up to (R/f)*. Build J=f*A+R*eA*a, eA in A, eA=1 mod f*O_L.
\\ Its determinant class is [N(A)/d]. Only the positive-generator fiber enters.

coefrel(L,w)={
  my(u=lift(rnfeltabstorel(L,w),x));
  return([polcoef(u,0,x),polcoef(u,1,x)]~);
}
orders(pol,deli)={
  my(b=bnfinit(pol,1),k=#b.zk,p=Mod(deli,pol),L=rnfinit(b,x^2+p,1),C=bnfinit(L.polabs,1));
  my(N=bnrinit(b,[1,vector(k,j,1)]),h=b.no,hp=N.no,FO=idealfactor(b,L.index),unit=unitspos(b));
  my(FL=List(),SL=List(),total=0,bound=0,gate=0);
  req(pos(b,p)&&vecmax(idealfactor(b,p)[,2])==1&&nfeltnorm(b,p)%2,"squarefree odd delta");
  req(bnfcertify(b)&&bnfcertify(C),"bnf certificate");
  req(denominator(idealdiv(b,2,L.index))==1&&idealmul(b,L.disc[1],idealpow(b,L.index,2))==idealhnf(b,4*p),"dyadic index");
  req(hp>1&&hp==#unit*h&&C.tu[1]==2,"narrow,units");
  for(j=1,#C.fu,req(coefrel(L,C.fu[j])[2]==0,"extra CM unit"));
  my(MA=List(),NC=List(),ncl=Map(),R=List());
  forvec(e=vector(#C.cyc,j,[0,C.cyc[j]-1]),
    my(A=idealfactorback(C,C.gen,e),a);
    A=idealmul(C,A,idealcoprime(C,A,2));
    a=rnfidealnormrel(L,rnfidealabstorel(L,A));
    my(w=bnrisprincipal(N,a,0));
    listput(MA,A);listput(NC,a);listput(R,w);mapput(ncl,w,1)
  );
  req(#MA==C.no&&matsize(Mat(ncl))[1]==hp,"norm onto");
  forvec(v=vector(#FO[,2],j,[0,FO[j,2]]),
    my(d=idealfactorback(b,Vec(FO[,1]),v),f=idealdiv(b,L.index,d,1),ff=rnfidealup(L,f,1),target=bnrisprincipal(N,d,0));
    my(cf=idealstar(C,ff).no/idealstar(b,f).no,hs=C.no*cf,start=#FL,ct=0,amb=b.no*2^(k+#idealfactor(b,L.disc[1])[,2]-1));
    my(A0=List(),key=Map(),BK=matrix(2*k,k,i,j,nfalgtobasis(C,rnfeltup(L,b.zk[j]))[i]));
    if(idealnorm(b,f)==1,listput(A0,1),
      for(i=1,2^(2*k)-1,
        my(z=vector(2*k,j,bittest(i,j-1))~,a=nfbasistoalg(C,z));
        if(idealnorm(C,idealadd(C,z,ff))!=1,next);
        my(tt=mathnf(matconcat([ff,matrix(2*k,k,s,t,nfalgtobasis(C,nfeltmul(C,z,BK[,t]))[s])])));
        if(!mapisdefined(key,tt),mapput(key,tt,1);listput(A0,a))
      )
    );
    req(#A0==cf,"residue unit quotient");
    for(j=1,#MA,if(R[j]==target,
      my(A=MA[j],D0=idealdiv(b,NC[j],d),w=bnfisprincipal(b,D0,3),u=nfbasistoalg(b,w[2]),u0=select(z->pos(b,u*z),uv(b)));
      req(!w[1]&&#u0==#unit,"positive determinant");
      my(FF=idealmul(C,ff,A),eA=nfbasistoalg(C,idealaddtoone(C,A,ff)[1]),T0=matconcat(vector(2*k,l,coefrel(L,FF[,l]))));
      for(r=1,#A0,
        my(T=matconcat([T0,coefrel(L,eA*A0[r])]));
        for(l=1,#u0,listput(FL,pairform(b,T,u*u0[l],p)));
        ct++
      )
    ));
    req(ct==hs/hp&&#FL-start==hs/h&&#FL-start==ct*#unit,"Pic norm fiber");
    my(ans=checkpairs(vector(#FL-start,j,FL[start+j])));
    req(ans[1]<=amb*cf*#unit,"ambiguous bound");
    total+=hs/h;bound+=ans[1];gate+=ans[2];
    listput(SL,[idealnorm(b,d),Vec(target),hs,ct,#FL-start,ans[1],ans[2]])
  );
  req(#FL==total&&checkpairs(FL)==[bound,gate],"cross-order isometries");
  print("R4 PIC ",[pol,deli,h,hp,C.no,Vec(SL),[total,bound,gate]]);
}
\\ P=m+y has prime absolute norm. Splitting in K is checked on the defining
\\ polynomial away from its discriminant. All -P coordinates must be squares.

backup(pol)={
  my(B=nfinit(pol),g=#B.zk,m=10^11,P,Q,V=List(),W=List());
  while(1,P=Mod(m+y,pol);Q=nfeltnorm(B,P);if(isprime(Q),break);m++);
  req(pos(B,P)&&idealnorm(B,P)==Q&&bnfnarrow(bnfinit(pol))[1]>1,"prime determinant");
  forprime(l=3,10000,
    if(poldisc(pol)%l==0||Q%l==0||l^(2*g)>=Q,next);
    my(r=polrootsmod(pol,l));
    if(#r!=g||!prod(j=1,g,issquare(-m-r[j])),next);
    my(v=vector(g,i,sqrt(-m-r[i])),b=Mod(lift(polinterpolate(r,v,y)),pol),c=(P+b^2)/l);
    req(denominator(nfalgtobasis(B,c))==1,"CRT root");
    my(M=[l,b;b,c],t=-b*lift(1/Mod(l,Q)),H=[1,t;0,1],S=H~*M*H);
    req(matdet(M)==P&&matdet(S)==P&&denominator(nfalgtobasis(B,S[1,2]/P))==1&&denominator(nfalgtobasis(B,S[2,2]/P))==1,"Gamma alignment");
    my(a=-b*2+1,d=y+1,h=Mod(d,pol),f=[a,h]*M*[a,h]~);
    req(l*f==(l*a+b*h)^2+P*h^2&&nfeltnorm(B,f)*l^g>=Q&&Q>l^(2*g)&&nfeltnorm(B,l)==l^g,"minimum norm");
    if(l^(3*g)<=Q,
       req(Q>2^(2*g)*l^(2*g),"relative class lower bound");
       listput(V,l),
       listput(W,l)
    )
  );
  req(#V>=2&&#W>=2,"split samples");
  print("R4 MIN ",[pol,m,Q,#V,#W,V[1],V[2],W[#W]]);
};
print("R3/R4 fields [K,h,h+,unit signs,pi,[p,narrow class],sample (a,c),w,#ideals,#M,upper,#integral U]")
r3(y^2-3,6*y+37)
r3(y^2-6,4*y+19)
r3(y^2-10,12*y+103)
r3(y^2-15,8*y+73)
r3(y^2-34,2*y+39)
r3(y^2-79,2*y+81)
r3(y^2-142,2*y+147)
r3(y^3-4*y+1,-y+8)
r3(y^3-14*y+9,4*y^2+8*y+13)
r3(y^3-12*y+1,4*y^2+8*y+5)
r3(y^2-3,5)
r3(y^3-4*y+1,5)
print("R3 Cartan [q,type,#parameters,#scalars,#orbits]")
for(i=1,6,cart([5,7,9,25,27,81][i]))
print("R4 Pic [K,delta,h,h+,hL,[N(d),[d]+,h(S),#norm fiber,h_or,Fix,h_GL],totals]")
orders(y^2-3,5)
orders(y^2-6,5)
orders(y^2-10,13)
orders(y^2-15,7)
orders(y^2-34,7)
orders(y^2-79,7)
orders(y^2-142,7)
orders(y^3-4*y+1,4+y)
orders(y^3-4*y+1,6-y)
orders(y^3-14*y+9,6+y)
orders(y^3-12*y+1,7)
print("R4 Min [K,m,Q,#l up to Q^(1/3g),#additional l to 10000,first,second,last]")
for(i=1,10,backup([y^2-3,y^2-6,y^2-10,y^2-15,y^2-34,y^2-79,y^2-142,y^3-4*y+1,y^3-14*y+9,y^3-12*y+1][i]))
print("R3/R4 GP END")
"""
    run = subprocess.run(["gp", "-fq", "-s", "256M"], input=gp, text=True,
                         capture_output=True, check=True)
    if run.stderr:
        raise RuntimeError(run.stderr)
    rows = run.stdout.splitlines()
    assert rows[-1] == "R3/R4 GP END"
    for section, count in (("R3/R4 [", 12), ("R3 CARTAN [", 12), ("R4 PIC [", 11), ("R4 MIN [", 10)):
        assert sum(line.startswith(section) for line in rows) == count, section
    # Independent checks on the output totals. Each fixed class is a singleton.
    totals = [0, 0, 0]
    mins = [0, 0]
    for row in rows:
        if row.startswith("R4 PIC ["):
            a, b, c = map(int, re.search(r"\[(\d+), (\d+), (\d+)\]\]$", row).groups())
            assert a >= b and a + b == 2*c
            totals = [i+j for i, j in zip(totals, (a,b,c))]
        if row.startswith("R4 MIN ["):
            _, q, n1, n2, first, second, last = map(int, row[:-1].split(", ")[-7:])
            g = 3 if "y^3" in row else 2
            assert first < second < last and second**(3*g) <= q < last**(3*g)
            assert last**(2*g) < q
            mins[0] += n1
            mins[1] += n2
    print(run.stdout, end="")
    print("R4 totals over the tested slices [oriented, fixed, GL]", totals,
          "split prime samples [short cutoff, additional]", mins)


def check_projective_dual():
    # R=Z[sqrt(10)], J=(2,sqrt(10)), J^2=2R. No element of norm +/-2 modulo 5.
    import sympy as sp
    assert not ({i*i%5 for i in range(5)} & {2,3})
    # Coordinates in (1,sqrt(10)), Tr(z/(2sqrt(10))) is coefficient of sqrt(10).
    B=sp.Matrix([[0,1],[1,0]])
    E=sp.zeros(2).row_join(B).col_join((-B).row_join(sp.zeros(2)))
    Lam=sp.diag(1,1,2,1)
    dual=sp.diag(1,sp.Rational(1,2),1,1)
    G=Lam.T*E*Lam
    assert G.det()==4 and abs((dual.T*E*Lam).det())==1
    assert all(x.is_Integer for x in dual.T*E*Lam)
    # Start from 3E. t=1/3 is not integral, yet 3Et is integral.
    assert (3*G).det()==(2*9)**2 and all(x.is_Integer for x in 3*G/3)
    print("R1/R2 Q(sqrt(10)), Lambda=R+J, J nonprincipal, dual=J^-1+R, pairing determinant=4; t=1/3 clears 3E")



def check_pvt():
    """Reconstruct the three columns of PVT's test data using exact genus-two point counts.
    Source https://github.com/lucasvillagra/GFE-5p3/tree/e88f914c577ab6cf9a45e5cdd82c1993477fb423
    Data.txt sha256 cc73ca915d3b25fe4def2b323b93bdc0fcdc46bbd560f16193af4dbdfae08ba5.
    """
    import hashlib
    gp = r"""
trans(p,f,d)={
    my(h=hyperellcharpoly(f*Mod(1,p)),A=-polcoef(h,3),C=polcoef(h,2)-2*p,q=p);
    while(d>1,A=A^2-2*C-4*q; C=C^2-4*q^2-2*q*A; d=d/2; q=q^2);
    my(P=x^2-A*x+C);
    if(A^2==4*C,return(x-A/2));
    if(!polisirreducible(P),error([p,P]));
    P
};
testone(p)={
    my(d=znorder(Mod(p,15)),k=if(kronecker(5,p)==1,1,2),g=lift(znprimroot(p)));
    my(S1=Set(vector(p-2,i,my(t=i+1);trans(p,5*x^6-12*x^5+10*t*x^3+t^2,k))));
    my(S0=Set(vector(5,i,trans(p,1-12*g^i*x^5,d))));
    my(Soo=Set(vector(3,i,trans(p,1-10*g^i*x^3+5*g^(2*i)*x^6,d))));
    my(A=trans(p,1-324*x^5,d),B=trans(p,125*x^6-50*x^3+1,d));
    if(!setsearch(S0,A)||!setsearch(Soo,B),error([p,A,B]));
    print(p,"|",S1,"|",S0,"|",Soo)
};
P=[7,11,13,17,19,29,31,41,59,61,71,79,89,101,109,131,139,149,151,179,181,191,199,211,229,239,241,251,269,271,281,311,331,349,359,379,389];
for(i=1,#P,testone(P[i]))
uu=Mod(y,y^2-5);jj=256*(45-36*uu)^3/(-432*(24+8*uu));if(subst(polclass(-15),x,jj)!=0,error("CM"));print("CM ",polclass(-15))
"""
    out=subprocess.run(["gp","-q","-f","-s","128M"],input=gp,capture_output=True,text=True,check=True)
    if out.stderr:
        raise RuntimeError(out.stderr)
    rows=out.stdout.strip().splitlines()
    assert len(rows)==38 and rows[-1]=="CM x^2 + 191025*x - 121287375"
    canonical=[]
    counts=[0,0,0]
    for line in rows[:-1]:
        p,*cols=line.replace(" ","").split("|")
        assert len(cols)==3 and all(s.startswith("[") and s.endswith("]") for s in cols)
        data=[sorted(set(s[1:-1].split(","))) for s in cols]
        counts=[z+len(t) for z,t in zip(counts,data)]
        canonical.append("|".join([p]+[",".join(t) for t in data]))
    # Same normalization on the reference Data.txt: remove spaces, read <p,[...],[...],[...]>,
    # sort distinct polynomials lexically in each column and join as above.
    digest=hashlib.sha256("\n".join(canonical).encode()).hexdigest()
    assert digest=="135ba5d0a55f13a12e68682bd1caac374a382ca91c8f4d81b615cd982a8fab3b"
    print("PVT: 37 primes, 6093 smooth specializations, 5+3 degenerations per prime; set counts",counts)
    print("PVT: canonical Data.txt sha256",digest)
    print("PVT: both special curves hit at every prime, 74/74.",rows[-1])


# ============================================================================
# PART 2: (3,4,17), STOLL CONJ 8.6 & (5,5,59), (3r,4m,13k), (7,7,5/11), (3,5,p)
# ============================================================================
D = [1,-1,2,-2,3,-3,6,-6]
W = ["27a1","54a1","96a1","288a1","864a1","864b1","864c1"]
HEAD = 'ds='+str(D)+'; names='+str(W).replace("'",'"')+'; es=apply(s->ellinit(s),names);\n'


def gp(s, init=False):
    code = "default(nbthreads,1);\n" + (HEAD if init else "") + s + '\nprint("GP_DONE")\n'
    r = subprocess.run(["gp","-fq","-s","128M"],input=code,text=True,capture_output=True,check=True)
    out = r.stdout.splitlines()
    if r.stderr or not out or out.pop() != "GP_DONE":
        raise RuntimeError((r.stderr,r.stdout[-500:]))
    return [ast.literal_eval(l) for l in out]


def chi(a,q):
    v = pow(a % q,(q-1)//2,q)
    return -1 if v == q-1 else v


def unit_and_modular():
    rows = gp(r"""
{forstep(s=-1,1,2,e=ellinit([0,s]);t=elltors(e);
print([s,ellrank(e)[1..2],t[1],vector(t[1],j,ellmul(e,t[3][1],j))]))}
{for(i=1,7,e=es[i];print([names[i],e[1..5],Str(e.j),e.disc,ellap(e,2),ellap(e,3)]))}
{for(i=1,8,d=ds[i];for(j=1,2,x=0;y=1;
if(j==2,x=if(d%2,-1,1);y=0);
e=ellinit([3*x*d^2,-2*y^2*d^3]);print([d,x,y,ellidentify(e)[1][1]])))}
e=ellinit("288d1");print([e[1..5],valuation(e.disc,3),elllocalred(elltwist(e,12),3)[1]])
""",True)
    for s,rank,n,pts in rows[:2]:
        assert rank == [0,0] and len(pts)==n
        assert sorted(pts)==sorted([[0],[1,0]] if s==-1 else [[0],[-1,0],[0,1],[0,-1],[2,3],[2,-3]])
        assert not any(X and Y and Y>=0 and isqrt(Y)**2==Y for X,Y in (r for r in pts if len(r)==2))
    assert rows[-1]==[[0,0,0,-9,0],6,0]
    assert [r[-1] for r in rows[9:-1] if r[1]==0 and r[0] in (-2,6)]==["27a3","27a1"]
    print("A units, W, specializations, 288d1")
    for row in rows: print(row)
    for j in (Fraction(-17**2*101**3,2),Fraction(-17*373**3,2**17)):
        v=1-j.denominator.bit_length()
        assert v in (-1,-17) and v%17!=6
        print("X0(17)",j,v)
    forms=gp(r"""
{
lv=divisors(864);tw=List();
for(i=1,7,for(k=1,8,d=ds[k];e=elltwist(es[i],if(d%4==1,d,4*d));N=ellglobalred(e)[1];
if(864%N==0,listput(tw,[N,names[i],d,ellan(e,288)]))));
listput(tw,[288,"288d1",1,ellan(ellinit("288d1"),288)]);
for(j=1,#lv,N=lv[j];m=mfinit([N,2],0);fs=mfeigenbasis(m);Ec=ellsearch(N);
cs=apply(v->[v[1],ellan(ellinit(v[2]),288)],Ec);
print(["level",N,mfdim(m),#fs]);
for(i=1,#fs,F=fs[i];P=mfparams(F)[4];v=mfcoefs(F,288)[2..289];
if(poldegree(P)==1,
print(["rat",N,i,select(t->t[2]==v,cs)[1][1],apply(t->t[2..3],select(t->t[1]==N && t[4]==v,Vec(tw)))]),
print(["irr",N,i,Str(P),poldisc(P),lift(v[5]^2),lift(v[7]^2),sum(k=1,288,conj(v[k])!=kronecker(12,k)*v[k])]))))
}
""",True)
    allowed={2**r*3**s for r in (0,1,5) for s in (1,2,3)}
    assert len([v for v in forms if v[0]=="level"])==24
    assert [v[2] for v in forms if v[0]=="level" and v[1] in allowed]==[0,0,0,0,1,2,2,5,16]
    assert [v[4:] for v in forms if v[0]=="irr"]==[[13,13,13,0]]*2
    assert all(v[1]==864 for v in forms if v[0]=="irr")
    assert sum(v[0]=="rat" and v[1] in allowed for v in forms)==22
    assert all(v[4] for v in forms if v[0]=="rat" and v[1] in allowed)
    for v in forms: print("MF",v)
    for q in [5,7]:
        h=isqrt(4*q)
        vals=[(j*j-13) for j in range(-h,h+1)]+[(q+1)**2-13]
        print("sqrt13",q,vals,"mod17",[a%17 for a in vals],"primes",sorted(factorint(abs(prod(vals)))))
        if q==5: assert all(a%17 for a in vals)


D2=dict(I=(1,-3),J=(1,-1,3,-3),K=(2,-2,6,-6),L=(-2,6),
        M=(2,-2,6,-6),X=(-2,6),N=(2,-2,6,-6))
F2=dict(I=1,J=5,K=5,L=0,M=5,N=5,X=0)
F3=dict(R=1,S=2,T=3,U=2,V=3,W=2)


def tate(q):
    h=64 if q==2 else 81
    k=6 if q==2 else 4
    records=Counter()
    samples=[]
    for x,y in itertools.product(range(h),repeat=2):
        v=x**3+y**4
        if x%q==y%q==0:
            records["imprimitive"]+=1
            continue
        if v%q==0 and v%h:
            records["low valuation"]+=1
            continue
        if v%q:
            records["unit"]+=1
            samples.append([x,y,0])
        else:
            records["liftable"]+=1
            for n in [13,17,34,85,289]:
                X,Y=x,y
                for i in range(k,n+1):
                    m=q**i
                    j=((q**n-X**3-Y**4)//m * pow(3*X**2 if q==2 else 4*Y**3,-1,q))%q
                    if q==2: X+=j*m
                    else: Y+=j*m
                assert (X**3+Y**4)%(q**(n+1))==q**n and (X%h,Y%h)==(x,y)
                samples.append([X,Y,n])
    result=defaultdict(Counter)
    for offset in range(0,len(samples),100):
        batch=samples[offset:offset+100]
        data=gp("q=%d;ds=%s;vs=%s;\n"%(q,D,batch)+r"""
{for(i=1,#vs,X=vs[i][1];Y=vs[i][2];n=vs[i][3];
for(j=1,8,d=ds[j];e=ellinit([3*d^2*X,-2*d^3*Y^2]);r=elllocalred(e,q);
if(e.c4!=-144*d^2*X || e.c6!=1728*d^3*Y^2 || e.disc!=-1728*d^6*(X^3+Y^4) || e.j!=1728*X^3/(X^3+Y^4),error("invariant"));
print([i,d,r[1],r[2],ellap(e,q),valuation(e.disc,q)-12*valuation(r[3][1],q)-n,ellrootno(e,q)])))}
""")
        assert len(data)==8*len(batch)
        for i,d,f,kod,aq,disc,root in data:
            x,y,n=batch[i-1]
            if q==2:
                row="I" if n else ("J" if x%4==1 else "K") if y%2==0 else "LMXN"[x%8//2]
                allowed=d in D2[row]
                expect=F2[row]
                if row=="I": assert x%16==15
                if row in "LX" and allowed: assert abs(aq)==(2 if row=="X" else 0)
            else:
                row="R" if n else "S" if y%3==0 else ("U" if y*y%9==4 else "T") if x%3==0 else ("W" if y*y%9==7 else "V")
                allowed=row!="R" or d in (-3,6)
                expect=F3[row]
                if row=="R": assert y*y%9==1
            if allowed:
                assert f==expect,(q,row,x,y,d,f)
                if n: assert disc==(-6 if q==2 else -3)
            result[row,d,allowed][f,kod-(n if kod>0 else -n),aq,disc,root]+=1
    assert sum(records.values())==h*h
    return q,records,len(samples)*8,result


def point_audit():
    rows=gp(r"""
{forprime(q=5,73,
n=0;ng=0;ns=0;
for(x=0,q-1,for(y=0,q-1,if(!x&&!y,next);
g=(x^3+y^4)%q; a=if(g,ellap(ellinit([3*x,-2*y^2],q)));
for(j=1,8,d=ds[j];A=3*d^2*x;B=-2*d^3*y^2;n++;
if(g,ng++;if(ellap(ellinit([A,B],q))!=a*kronecker(d,q),error("good twist")),
ns++; b=-sum(t=0,q-1,kronecker(t^3+A*t+B,q));
if(b!=kronecker(-3*d,q)||b!=kronecker(12*d*x,q)||b!=kronecker(864*B,q)||kronecker(x,q)!=kronecker(-1,q),error("node"))))));
print([q,n,ng,ns]))}
""",True)
    for q,n,g,s in rows:
        assert n==g+s==8*(q*q-1) and s==8*(q-1)
        print("Fq twist + direct nodal counts",q,n,g,s)
    assert len(rows)==len(list(primerange(5,74)))


# Table 3 as an intersection of independently specified sets of labels.
def branches():
    by2=dict(I=[1],J=[3,4,5],K=[3,4,5],L=[0],M=[2,6],N=[3,4,5])
    by3=dict(R=[2],H=[3],T=[0,5,6],V=[1,4])
    for r,c in itertools.product(by2,by3):
        for i in sorted(set(by2[r])&set(by3[c])):
            for d in D2[r]:
                if c!="R" or d in (-3,6):
                    yield r+c,i,d


def signs(c,i,d,p):
    r,j=c
    s,t=chi(2,p),chi(3,p)
    # Entries of FNS 5.2, 5.3, and 4.1. Check against Wave 10's XOR.
    A=dict(I={1:chi(-2,p)},J={3:1,4:s,5:1},K={3:s,4:1,5:s},
           L={0:0},M={2:1,6:1},N={3:1,4:s,5:1})[r][i]
    B=dict(R={2:chi(-6,p)},H={3:0},T=({0:t,5:1,6:t} if d%3 else {0:1,5:t,6:1}),
           V=({1:t,4:1} if d%3 else {1:1,4:t}))[j][i]
    assert A==(chi(-2,p) if i==1 else 0 if i==0 else s if (r=="K")!=(i==4) else 1)
    assert B==(chi(-6,p) if i==2 else 0 if i==3 else t if (d%3==0)!=(i in (0,1,6)) else 1)
    return A,B


def full(q):
    # Direct character sums for all x,y. Independent of GP E1 and scaling.
    L=[chi(i,q) for i in range(q)]
    tr={-sum(L[(t**3+3*x*t-2*y*y)%q] for t in range(q))
        for y in range(q) for x in range(q) if (x**3+y**4)%q}
    return sorted(tr)


def spectra():
    rows=gp(r"""
{forprime(q=5,200,g=znprimroot(q);S=List();
for(x=1,q-1,listput(S,ellap(ellinit([3*x,0],q))));
for(j=0,gcd(q-1,3)-1,y=lift(g^j);
for(x=0,q-1,if((x^3+y^4)%q,listput(S,ellap(ellinit([3*x,-2*y^2],q))))));
print([q,Set(Vec(S)),apply(e->ellap(e,q),es)]))}
""",True)
    for q,T,v in rows:
        if q<=31:
            assert full(q)==T
            print("Spectrum",q,T,v)
    assert [q for q,T,v in rows]==list(primerange(5,201))
    return rows


def trace13(chunk):
    # Explicit good witnesses, stopping at the first one. If none, try every orbit.
    return gp("qs="+str(chunk)+";\n"+r"""
{for(i=1,#qs,q=qs[i];g=znprimroot(q);ans=List();
for(j=1,2,d=if(j==1,2,-6);t=ellap(es[2*j+3],q);ok=0;
for(k=0,gcd(3,q-1),y=if(k==gcd(3,q-1),0,lift(g^k));
for(x=0,q-1,if((x^3+y^4)%q==0,next);
a=ellap(ellinit([3*x*d^2,-2*y^2*d^3],q));if((a-t)%13==0,listput(ans,[x,y,a,t]);ok=1;break(2))));
if(!ok,if((t-kronecker(-3*d,q)*(q+1))%13==0,listput(ans,[]),error("new gap ",q,j))));
print([q,Vec(ans)]))}
""",True)


def classify(data):
    bb=list(branches())
    assert len(bb)==len(set(bb))==45
    all_live={}
    for p in primerange(13,1001):
        live=[]; cnt=Counter()
        for c,i,d in bb:
            a,b=signs(c,i,d,p)
            name=f"{c}.{W[i]}.{d}.{a or b:+}"
            fail=[]
            for q,T,v in data:
                if q==p: continue
                t=v[i]*chi(d,q)
                if all((t-x)%p for x in T+[chi(-3,q)*(q+1)]): fail.append(q)
            if a*b==-1: reason="sign"
            elif (i==0 and p%3==1) or (i==3 and p%4==1): reason="split"
            elif fail: reason=f"q{fail[0]}"
            else:
                live.append(name);reason="local"
            cnt[reason]+=1
            if p in (13,17):
                print("branch",p,name,"s2,s3",a,b,"trace gaps",fail,"first test",reason)
        assert all("54a" not in t and "96a" not in t for t in live)
        if p>=17:
            assert all((W[0] in t or W[3] in t or t in
                       ["JV.864a1.-3.+1","JV.864a1.-3.-1","KT.864b1.-6.+1",
                        "KT.864b1.-6.-1","MT.864c1.2.+1","NT.864b1.-6.+1"]) for t in live)
        if p<=101 or p==163: print("p",p,dict(cnt),",".join(live))
        all_live[p]=tuple(live)
    assert set(all_live[17])=={"LT.27a1.-2.-1","LT.27a1.6.+1"}
    assert set(all_live[13])=={"KV.864a1.2.+1","MT.864c1.-6.+1","MT.864c1.2.+1","NT.864b1.-6.+1"}
    for c,i,d in bb:
        if i<4: continue
        gaps=[q for q,T,v in data if q<=23 and v[i]*chi(d,q) not in T+[chi(-3,q)*(q+1)]]
        print("exact gaps <=23",c,W[i],d,gaps)
        assert bool(gaps)==((i,d) not in [(4,-3),(5,-6),(6,2)])
    print("before negative pairing refinement",len(all_live),sum(map(len,all_live.values())))
    # Published/elementary negative eliminations for the named primes.
    for p,q,index in [(19,5,4),(19,7,5),(43,31,4),(43,13,5),(67,19,5)]:
        t=next(v[index] for l,T,v in data if q==l)
        assert 4*q-t*t==p and all((t+j*(q+1))%p for j in [-1,1])
        A,B=[(-3,6),(-24,48)][index-4]
        orbit={(A*u**4%q,B*u**6%q) for u in range(1,q)}
        candidates={(x,y) for x in range(q) for y in range(q) if (4*x**3+27*y*y)%q
                    and (-sum(chi(a**3+x*a+y,q) for a in range(q))-t)%p==0}
        assert candidates==orbit
        print("negative impossible p,q,W,t,all short models isomorphic",p,q,W[index],t,len(orbit))
    return all_live


def pairing13():
    # Entire orbit enumeration. For q=17,29 every nonzero y can go to 1.
    tasks=[]
    for q,d,A,B in [(17,2,-3,6),(29,-6,24,-16)]:
        trace=lambda u,v: -sum(chi(i**3+u*i+v,q) for i in range(q))
        t=trace(A,B)
        assert gcd(3,q-1)==1 and (t-chi(-3*d,q)*(q+1))%13!=0
        models=[[A,B,t]]
        for y in (0,1):
            for x in range(q):
                if (x**3+y**4)%q==0:continue
                u=3*d*d*x%q;v=-2*d**3*y**2%q
                a=trace(u,v)
                if (a-t)%13==0:
                    models.append([u,v,a])
                    print("P local",q,d,x,y,u,v,a,t,"bad",chi(-3*d,q)*(q+1))
        assert len(models)==(2 if q==17 else 3)
        tasks.append(f"cert({q},13,{t},{models})")
    rows=gp(r"""
setrand(20261213);
cert(q,p,a,models)={
my(l=lift(Mod(a/2,p)),n=znorder(Mod(l,p))*p,h=ffgen(ffinit(q,n,'Z),'v),ref=0);
for(i=1,#models,my(A=models[i][1],B=models[i][2],t=models[i][3],E=ellinit([A,B],h),M=polresultant(x^2-t*x+q,x^n-1),k=valuation(M,p),P,Q,w,ok=0);
for(j=1,1000,Q=ellmul(E,random(E),M/p^k);if(#Q==1||#ellmul(E,Q,p)!=1,next);
P=ellsub(E,[Q[1]^q,Q[2]^q],ellmul(E,Q,l));if(#P!=1,ok=1;break));
if(!ok||!ellisoncurve(E,P)||!ellisoncurve(E,Q)||#ellmul(E,P,p)!=1||[P[1]^q,P[2]^q]!=ellmul(E,P,l),error("invalid Jordan basis"));
w=ellweilpairing(E,P,Q,p);if(w==1||w^p!=1,error("invalid pairing"));
if(i==1,ref=w);
print([q,n,l,A,B,t,k,select(j->ref^j==w,[1..p-1])]))
};
"""+"\n".join(tasks))
    assert len(rows)==5
    for q,n,l,A,B,t,k,h in rows:
        assert len(h)==1 and k==3
        expected=1 if (A,B) in [(-3,6),(24,-16)] else -1
        assert chi(h[0],13)==expected
        print("Weil q,n,lambda,A,B,t,v13(#),log,chi",q,n,l,A,B,t,k,h[0],expected)


def sweep(pool,workers):
    qs=[q for q in primerange(5,50001) if q!=13]
    result=sorted(itertools.chain.from_iterable(pool.map(trace13,[qs[i::workers] for i in range(workers)])))
    assert [q for q,v in result]==qs and all(len(v)==2 for q,v in result)
    print("13 all auxiliary primes",len(qs),"q=13k+1",sum(q%13==1 for q in qs),"max",max(qs))
    print("13 witness sha256",sha256(repr(result).encode()).hexdigest())
    for j in (0,1):
        for q,vs in result:
            if vs[j]:
                x,y,a,t=vs[j]
                assert (x**3+y**4)%q and (a-t)%13==0 and a*a<=4*q
        print("branch",["KV 2","MT -6"][j],"bad-only",[q for q,v in result if not v[j]])
    print("last",result[-2:])
    for d,x,y,A,B in [(-3,Fraction(-1,9),Fraction(1,3),-3,6),
                      (-6,Fraction(-2,9),Fraction(1,3),-24,48),(2,2,1,24,-16)]:
        assert (3*x*d*d,-2*y*y*d**3)==(A,B)
        v=x**3+y**4
        assert set(factorint(abs(v.numerator)*v.denominator))<={2,3}
        print("shadow",d,str(x),str(y),str(v),A,B)


def stoll():
    small=gp(r"""
default(nbthreads,1);
{forprime(p=7,19,b=bnfinit(x^p-2,1);P=idealprimedec(b,5);r=idealprimedec(b,2)[1];a=Mod(x,b.pol);Z=[1+a^(2*p-1),1+2*a^2/(1+a^2),1+2*sum(i=1,(p-1)/2,if(valuation(i,2)%2==0,a^(2*i),0))];U=apply(u->nfbasistoalg(b,nffactorback(b,u)),bnfunits(b,P)[1]);L=idealstar(b,8,2);M=matconcat(apply(u->ideallog(b,u,L),U));N=matrix(2,#U,i,j,if(i==1,norm(U[j])<0,valuation(norm(U[j]),5)%2));A=Mod(M,2)*matker(Mod(N,2));print([p,b.no,#P,#U,L.cyc,matsize(A),matrank(A),apply(z->matrank(matconcat([A,ideallog(b,z,L)])),Z)]))}
""")
    for p,h,n5,n,cyc,dim,r,aug in small:
        assert h==1 and dim[1]==r==(p-1)//2+n5-1 and aug==[r+1]*3
        assert n==(p+1)//2+n5 and all((k & (k-1))==0 for k in cyc)
        print("55 S-unit log mod8",p,h,n5,n,cyc,dim,r,aug)
    assert len(small)==5
    for p in list(primerange(7,60)):
        coeff=[]
        for i in range((p-1)//2):
            coeff.append(1 if i%2==0 else 1^coeff[(i-1)//2])
        assert coeff==[int(((j & -j).bit_length()-1)%2==0) for j in range(1,(p+1)//2)]
        assert pow(2,p-1,p*p)!=1
        print("55 local p,Fermat quotient,sigma offsets",p,(pow(2,p-1,p*p)-1)//p,[2*i+2 for i,b in enumerate(coeff) if b])
    rows=gp(r"""
b=nfinit(x^59-2);r=idealprimedec(b,2)[1];P=idealprimedec(b,5);a=Mod(x,b.pol);
Z=[1+a^117,1+2*a^2/(1+a^2),1+2*sum(i=1,29,if(valuation(i,2)%2==0,a^(2*i),0))];
U=[1+a^5+a^32,-1-a+a^2+a^3,-1+a-a^3+a^4,-1+a-a^30+a^58];
print(["field",b.sign,b.index,apply(t->t.f,P),r.e]);
{for(j=1,4,u=U[j];F=idealfactor(b,u);
print(["tester",Str(lift(u)),norm(u),vector(matsize(F)[1],i,[F[i,1].p,F[i,1].f,F[i,2]]),apply(t->nfeltval(b,u,t),P),apply(t->nfislocalpower(b,t,u,2),P),apply(z->nfhilbert(b,lift(u),lift(z),r),Z)]))}
""")
    print("59",rows[0])
    assert rows[0][1:]==[[1,29],1,[1,29,29],59]
    assert len(rows)==5
    for row in rows[1:]:
        print("59",row)
        assert all(e%2==0 for q,f,e in row[3]) and row[2]>0
    assert [r[-2] for r in rows[1:]]==[[0,0,1],[0,1,0],[1,1,1],[0,0,1]]
    for target in [[1]*4]+[list(x) for x in zip(*(r[-1] for r in rows[1:]))]:
        matches=[bits for bits in itertools.product((0,1),repeat=3) if sum(bits)%2==0
                 and all((-1)**sum(k*(1-s) for k,s in zip(bits,r[-2]))==t for r,t in zip(rows[1:],target))]
        print("59 parity target",target,"matches",matches)
        assert matches==([(0,0,0)] if target==[1]*4 else [])
    assert rows[1][-1]==[1,-1,1] and rows[2][-1]==[-1,-1,1]
    assert rows[3][-1]==[-1,-1,1] and rows[4][-1]==[-1,-1,-1]


def ds7():
    out=gp(r"""
F=y^3+y^2-2*y-1;K=nfinit(F);b=Mod(y,F);
{for(i=1,2,p=if(i==1,5,11);qs=if(i==1,[3,11],[5,13]);
C=4*(b^2+3*b+2)*x^p+1;
H=if(i==1,-4*(-b^2+4*b+3)/7^3*x^p+1,196*x^p-(4*b^2+12*b+9)/7);
print(["irreducible",p,#nffactor(K,lift(C))~,#nffactor(K,lift(H))~,norm(2*b+3)]);
for(j=1,2,q=qs[j];P=idealprimedec(K,q)[1];u=nfmodpr(K,y,P);
T=if(i==1,-4*(-u^2+4*u+3)/7^3*x^p+1,196*x^p-(4*u^2+12*u+9)/7);
G=hyperellcharpoly(T);print([p,q,P.f,Str(G),subst(G,x,1)])))} 
""")
    for i,p in enumerate((5,11)):
        a,b,c=out[3*i:3*i+3]
        assert a==["irreducible",p,1,1,-7]
        assert (b[-1],c[-1])==((730,1882705) if p==5 else (30517463376,371294))
        assert gcd(b[-1],c[-1])==(5 if p==5 else 2)
        print("77 descent",a,b,c)
    # Kraus Frey traces and all allowable unit exponent pairs at split q.
    from sympy import primitive_root
    def local(q):
        return gp("q="+str(q)+";\n"+r"""
v=[ellap(ellinit("196a1"),q),ellap(ellinit("392c1"),q)];print(v)
{for(i=0,q,X=if(i==q,1,i);Y=if(i==q,0,1);
A=-(X-Y)^2;B=-2*X^4+X^3*Y-5*X^2*Y^2+X*Y^3-2*Y^4;
C=X^6-6*X^5*Y+8*X^4*Y^2-13*X^3*Y^3+8*X^2*Y^4-6*X*Y^5+Y^6;
H=sum(k=0,6,X^k*(-Y)^(6-k));e=ellinit([0,A,0,B,C]);
if(e.disc!=16*49*H^2,error("Kraus discriminant"));
print([X,Y,H%q,if(H%q,ellap(e,q),-sum(t=0,q-1,kronecker(t^3+A*t^2+B*t+C,q))*(q+1))]))}
""")
    for p in [5,11]:
        for d in [1,7]:
            possible=set(itertools.product(range(p),range(p),[int(d==7)]))
            for q in primerange(3,5000):
                if (q-1)%(7*p): continue
                v,*data=local(q)
                g=int(primitive_root(q))
                log={pow(g,j,q):j%p for j in range(q-1)}
                roots=[pow(g,i*((q-1)//7),q) for i in range(1,7)]
                eq=[(z,log[(1+z)%q],log[(1+z*z)%q],log[(1-z)%q] if d==7 else 0) for z in roots]
                surv=set()
                for X,Y,H,a in data:
                    # multiplier of the projective representative in Fq*/(Fq*)^p
                    m=(-log[d*(X+Y)%q])%p if (X+Y)%q else (log[d]-log[H])*pow(6,-1,p)%p
                    if H and (6*m+log[H]-log[d])%p:continue
                    for r,s,k in possible-surv:
                        if (a-v[k])%p:continue
                        if all((X+z*Y)%q==0 or (m+log[(X+z*Y)%q]-w-r*u-s*b)%p==0 for z,u,b,w in eq):
                            surv.add((r,s,k))
                if possible!=surv:print("77 exponent sieve p,d,q,traces,counts",p,d,q,v,len(possible),len(surv),sorted(surv) if len(surv)<9 else "")
                possible=surv
                if len(surv)==1:break
            assert possible and all((r,s)==(0,0) for r,s,k in possible), possible
            print("77 residual p,d,(r,s,index)",p,d,sorted(possible))


def ds7_levels():
    # Compare entire q-expansions at all primes <= 47. A norm zero
    # is only a necessary condition, which suffices for rejection.
    rows=gp(r"""
{for(i=1,2,N=[196,392][i];s=mfinit([N,2],0);fs=mfeigenbasis(s);
cs=ellsearch(N);R=apply(v->[v[1],ellan(ellinit(v[2]),112)],cs);
for(j=1,#fs,v=mfcoefs(fs[j],112)[2..113];P=mfparams(fs[j])[4];
name=if(poldegree(P)==1,select(t->v==t[2],R)[1][1],Str(P));
forprime(q=3,47,if(q==7,next);
S=List();for(t=0,q,X=if(t==q,1,t);Y=if(t==q,0,1);
A=-(X-Y)^2;B=-2*X^4+X^3*Y-5*X^2*Y^2+X*Y^3-2*Y^4;
C=X^6-6*X^5*Y+8*X^4*Y^2-13*X^3*Y^3+8*X^2*Y^4-6*X*Y^5+Y^6;
e=ellinit([0,A,0,B,C]);if(e.disc%q,listput(S,ellap(e,q)),listput(S,q+1);listput(S,-q-1)));
print([N,j,name,q,apply(t->if(poldegree(P)==1,v[q]-t,norm(v[q]-t)),Set(Vec(S)))]))))}
print(["v7",valuation(ellinit("196a1").disc,7),valuation(ellinit("392c1").disc,7)])
""")
    assert rows.pop()==["v7",2,4]
    for p in [5,11]:
        gaps={}
        for n,j,s,q,v in rows:
            gaps.setdefault((n,j,s),[])
            if p!=q and all(k%p for k in v):gaps[n,j,s].append(q)
        print("77 form gaps",p,[(n,j,s,qs[:2]) for (n,j,s),qs in gaps.items()])
        assert len(gaps)==11
        assert {s for (_,_,s),g in gaps.items() if not g}=={"196a1","392c1"}


def pvt():
    excluded=[{2,3,5,11,19,29},{2,3,5,7,11,13,19,29,31},
              {2,3,5,7,11,19,29,41,61},{2,3,5,7,11,13,19,29,31,41,61,71,79,89,101,109}]
    print("PVT copied exceptions (unverified Hilbert space input)",sorted(set.union(*excluded)))
    for p in [7,11,13,17,19,23,29,37]:
        print("PVT p,5/p,exceptional levels",p,chi(5,p),[s for s,e in zip([22,23,32,33],excluded) if p in e])
    assert chi(5,17)==-1 and all(17 not in s for s in excluded)
    # F4 = F2[w]/(w^2+w+1). Elements 0,1,w,w+1. Points at infinity included.
    def mul(x,y):
        return 0 if x*y==0 else 1+(x+y-2)%3
    def power(x,k):
        return 0 if not x else 1+(x-1)*k%3
    for a,c in [(0,1),(1,0),(1,1)]:
        nums=[];nodes=[]
        for q in (2,4):
            count=0
            for x,z in itertools.product(range(q),repeat=2):
                if power(z,2)^mul(a*power(x,3)^1,z)^a*power(x,6)^c*power(x,5):continue
                count+=1
                if not (a*power(x,3)^1) and not (mul(a*power(x,2),z)^c*power(x,4)):
                    nodes.append((x,z))
            count+=sum((power(z,2)^a*z^a)==0 for z in range(q))
            nums.append(count)
        print("PVT a,c mod2",a,c,"counts",nums,"affine singular",nodes)
        if a*c==0:assert nums==[3,5 if not a else 7] and not nodes
        else:assert nodes==[(2,3),(3,2)]
    r=gp(r"""
E=Mod(x,Mod(1,17)*(x^2-x-1));print([lift(znorder(Mod(5,17))),liftall(E^9),liftall(E^36)])
""")
    assert r==[[16,4,1]]
    traces={int((u+4*pow(u,-1,17))%17) for u in range(1,17) if pow(u,4,17)==1}
    assert traces=={5,12}
    print("PVT inert; epsilon^9,epsilon^36",r,"ray traces",sorted(traces))
    # F289 and possible CM eigenvalue multiples at (2). For K(sqrt(-3))/K
    # use the conservative set alpha*mu6. Roots of -15 are +/-6 in F17.
    def mm(x,y):return ((x[0]*y[0]+5*x[1]*y[1])%17,(x[0]*y[1]+x[1]*y[0])%17)
    def pw(x,n):
        r=(1,0)
        for _ in range(n):r=mm(r,x)
        return r
    mu=[s for s in itertools.product(range(17),repeat=2) if pw(s,6)==(1,0)]
    assert len(mu)==6
    poss=set()
    for h,u in itertools.product([2,6,12],mu):
        z=mm((h,0),u);w=mm((4,0),pw(z,287))
        poss.add(tuple((a+b)%17 for a,b in zip(z,w)))
    assert poss & {(0,0),(16,0),(12,0)}=={(16,0)}
    print("PVT CM upper set mod17 in basis 1,sqrt5",sorted(poss))
    for Q in (5,9):
        assert all((t-Q-1)%17 for t in range(-isqrt(4*Q),isqrt(4*Q)+1))
    # All good-prime shadows simultaneously satisfy the parameter conditions
    # prime by prime. The formula also works in the pro-q unit group.
    for p in [7,11,13,17,19,23,29,37]:
        for t in (Fraction(-1,8),Fraction(9,8)):
            # c = (-t)^h (t-1)^k, making -tc^3 and (t-1)c^3 powers.
            h=next(i for i in range(5*p) if (3*i+1)%5==i%p==0)
            k=next(i for i in range(5*p) if (3*i+1)%p==i%5==0)
            c=(-t)**h*(t-1)**k
            a=(-t)**((3*h+1)//5)*(t-1)**(3*k//5)
            b=(-t)**(3*h//p)*(t-1)**((3*k+1)//p)
            assert a**5+b**p+c**3==0 and -a**5/c**3==t
            assert all(set(factorint(abs(n.numerator*n.denominator)))<={2,3} for n in [a,b,c])
            print("ghost outside 2,3",p,str(t),h,k,"valuations c",[(q,valuation(c,q)) for q in (2,3)])


def valuation(c,q):
    n=abs(c.numerator);m=c.denominator;v=0
    while n%q==0:v+=1;n//=q
    while m%q==0:v-=1;m//=q
    return v


def chocian():
    rows=gp(r"""
pat(f)=vecsort(Vec(apply(poldegree,factormod(f,29)[,1])));
F=x^7-483*x^2+3955*x-3945;G=15*x^7-35*x^6+21*x^5;print(pat(F))
{for(e=2,28,if(pat(G-e)!=[1,3,3],next);
t=Mod(e,29)/(e-1);v=hyperellcharpoly(5*x^6-12*x^5+10*t*x^3+t^2);
P=x^2+polcoef(v,3)*x+polcoef(v,2)-58;
print([e,lift(t),Vec(v),Vec(P)%7,apply(f->polresultant(P,f)%7,[x,x^2,x^2+5*x+2,x^2+3*x+4,x-2,x-5])]))}
""")
    assert rows.pop(0)==[1,3,3]
    assert [v[0] for v in rows]==[10,14,24,28]
    assert [v[3] for v in rows]==[[1,6,6],[1,6,4],[1,0,4],[1,2,3]]
    for v in rows:
        assert len(v[4])==6 and all(v[4])
        print("Chocian downstream only",v)



def number_field_checks():
    rows=gp(r"""
{for(i=1,2,j=[-13824,1536][i];
F=(x^2+3*x+9)*(x^4+3*x^3+5*x^2-4*x-4)^3-j*(x-1);B=bnfinit(F,1);
print([j,polisirreducible(F),B.sign,B.no,Str(factor(B.disc)),vector(3,k,apply(t->[t.e,t.f],idealprimedec(B,[2,3,13][k])))]);
v=Mod(x,F);d=(v+2)^2+4;
P=polresultant(F,(lift(d)*y^2+1)^2+3*(lift(d)*y^2+1)+9,x);
print([norm(d),poldegree(P),polisirreducible(P)]))}
f(j)=(x^2+3*x+9)*(x^4+3*x^3+5*x^2-4*x-4)^3-j*(x-1);
print([nfisisom(f(-13824),f(1536)),vector(2,i,vecsort(Vec(apply(poldegree,factormod(f([-13824,1536][i]),7)[,1]))))])
""")
    assert rows[-1]==[0,[[14],[1,1,4,4,4]]]
    for i in (0,2):
        assert rows[i][1:4]==[1,[2,6],1] and rows[i+1][1:]==[56,1]
        assert sorted(rows[i][-1][1])==[[2,1],[3,2],[6,1]]
    for r in rows:print("13 descent fields",r)
    rows=gp(r"""
G=y^3+y^2-4*y+1;K=nfinit(G);r=Mod(y,G);pii=r^2-r+1;F=x^4+r*x^3+(r^2+r-1)*x^2+r*x+1;H=x^2+(-2*r^2+8)/5*x+1;d=1/(4*r^2);
print([norm(pii), (1+d)*H^2==F+d*(x+1)^4,vecsort(Vec(apply(poldegree,nffactor(K,lift(F-H^2))[,1])))])
{for(i=1,2,p=if(i==1,5,7);U=4*pii;V=2^(p-1)*pii^((p+1)/2)*(r^2+r-5);C=x^p+4^(p-1)*pii^p/r^2;
print([p,subst(C,x,U)==V^2,polisirreducible(polresultant(G,lift(C),y))]);
if(p==5,X=4*r-4;Y=176*r^2-288*r+96;R=F-(X/U)^p/(Y/V)^2*H^2;print([subst(C,x,X)==Y^2,vecsort(Vec(apply(poldegree,nffactor(K,lift(R))[,1])))])))}
""")
    assert rows==[[13,1,[1,2]],[5,1,1],[1,[2,2]],[7,1,1]]
    for r in rows:print("BDF endpoint algebra only",r)


def minus_witnesses(live):
    # Numeric reproduction of the sufficient FMS predicate, not an invocation
    # of their theorem. The five small exclusions have direct certificates above.
    rows=gp('forprime(q=5,62500,print([q,vector(3,i,ellap(es[i+4],q))]))',True)
    results={}
    for q,v in rows:
        for i,t in enumerate(v,4):
            if not t: continue
            n=4*q-t*t
            for p in factorint(n):
                if p%24!=19 or p>=1000 or q==p or 16*q>=p*p: continue
                u=isqrt(n//p)
                if n==p*u*u and all(chi(r,p)==1 for r in factorint(u)):
                    results.setdefault((i,p),(q,t,u))
    sizes=[sum(idx==i for idx,p in results) for i in (4,5,6)]
    assert sizes==[12,12,8]
    removed=0
    for (i,p),v in sorted(results.items()):
        kills=sum(W[i] in item and item.endswith("-1") for item in live[p])
        removed+=kills
        print("FMS numerical predicate",W[i],p,v,"matched negative",kills)
    assert removed==24
    print("Negative comparison only, counts",sizes,removed,"remain",sum(map(len,live.values()))-removed)


def verify_59_crosscheck():
    # Independent mod-2 logarithmic derivative checksum, no need to
    # assume an explicit reciprocity formula for the proof.
    rows=gp(r"""
{for(i=1,4,U=[x^32+x^5+1,x^3+x^2-x-1,x^4-x^3+x-1,x^58-x^30+x-1][i];
b=Mod(1,2)*x*deriv(U)/(U+O(x^59));print([i,lift(polcoef(b,1)),lift(sum(j=1,29,polcoef(b,59-2*j))),lift(sum(j=1,29,if(valuation(j,2)%2==0,polcoef(b,59-2*j),0)))]))}
""")
    assert rows==[[1,0,1,0],[2,1,1,0],[3,1,1,0],[4,1,1,1]]
    print("59 logarithmic derivative checksum",rows)


def main() -> None:
    if not __debug__ or sys.flags.optimize:
        raise RuntimeError("Assertions are required.")
    print("================================================================================")
    print("TOOL 16 DETERMINISTIC VERIFICATION SUITE (PART 1 + PART 2)")
    print("================================================================================", flush=True)

    print("\n--- PART 1: Theorems I-IV, PVT Bypass & Repaired (4,5,p) ---", flush=True)
    for check in (
        check_projective_dual,
        check_classes,
        check_fields,
        check_modules,
        check_signatures,
        check_pvt,
        check_witt,
        check_uniform,
    ):
        print("\n==", check.__name__, "==", flush=True)
        check()
        print("PASS", check.__name__, flush=True)
    print("END PART 1: all assertions passed.", flush=True)

    print("\n--- PART 2: Concrete Beal Closures & Exponent Certificates ---", flush=True)
    unit_and_modular()
    point_audit()
    minus_witnesses(classify(spectra()))
    cpus = min(
        len(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else (os.cpu_count() or 1),
        64,
    )
    with mp.get_context("fork").Pool(cpus) as pool:
        for q, counts, n, recs in pool.map(tate, [2, 3]):
            print("Tate", q, counts, "calls", n, "nonunits n=13,17,34,85,289")
            print("key (row,d,allowed); data (f,Kod adjusted,ap,vDelta-n,root):count")
            for key, ctr in sorted(recs.items()):
                print("local", q, key, dict(sorted(ctr.items())))
        sweep(pool, cpus)
    pairing13()
    stoll()
    verify_59_crosscheck()
    number_field_checks()
    ds7_levels()
    ds7()
    pvt()
    chocian()
    print("END PART 2: all assertions passed.")
    print("\n================================================================================")
    print("ALL TOOL 16 PART 1 & PART 2 ASSERTIONS PASSED.")
    print("================================================================================", flush=True)


if __name__ == "__main__":
    main()
