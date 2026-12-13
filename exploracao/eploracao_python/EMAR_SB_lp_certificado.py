"""Finite rational vector LP: exact verification of primal/dual bounds.
A floating solver proposes candidates; the certificate uses only rational arithmetic.
For ill-conditioned instances the interval may be wide, never silently exact.
"""
from fractions import Fraction as F
from EMAR_SB_v2 import q
from scipy.optimize import linprog


def solve_joint_certified(distances, targets, L, scales, C_ub=(), b_ub=(), C_eq=(), b_eq=(), denominator=10**8):
    d=[list(map(q,r)) for r in distances];g=[list(map(q,r)) for r in targets];s=list(map(q,scales));L=q(L)
    n=len(g);m=len(s); N=n*m+1
    if n<1 or m<1 or L<0 or min(s)<=0 or any(len(r)!=m for r in g) or len(d)!=n or any(len(r)!=n for r in d): raise ValueError('shape or scale')
    if any(d[i][i]!=0 or any(d[i][j]<0 or d[i][j]!=d[j][i] or any(d[i][j]>d[i][k]+d[k][j] for k in range(n)) for j in range(n)) for i in range(n)): raise ValueError('not a pseudometric')
    U=[list(map(q,r)) for r in C_ub];u=list(map(q,b_ub));Q=[list(map(q,r)) for r in C_eq];f=list(map(q,b_eq))
    if len(U)!=len(u) or len(Q)!=len(f) or any(len(r)!=m for r in U+Q): raise ValueError('polyhedron shape')
    def dot(a,b): return sum(x*y for x,y in zip(a,b))
    if any(any(dot(r,t)>b for r,b in zip(U,u)) or any(dot(r,t)!=b for r,b in zip(Q,f)) for t in g): raise ValueError('target outside C')
    A=[];b=[];B=[];h=[]
    def row(): return [F(0)]*N
    def add(r,v): A.append(r);b.append(v)
    for i in range(n):
        for j in range(m):
            for sign in (-1,1):
                r=row();r[i*m+j]=F(sign);r[-1]=-s[j];add(r,sign*g[i][j])
                for k in range(i):
                    r=row();r[i*m+j]=F(sign);r[k*m+j]=F(-sign);add(r,L*s[j]*d[i][k])
        for p,v in zip(U,u): r=row();r[i*m:(i+1)*m]=p;add(r,v)
        for p,v in zip(Q,f): r=row();r[i*m:(i+1)*m]=p;B.append(r);h.append(v)
    r=row();r[-1]=-1;add(r,F(0));c=row();c[-1]=F(1)
    # A constant target is exactly feasible, so an exact upper bound always exists.
    def cost(vals): return max(abs(vals[i*m+j]-g[i][j])/s[j] for i in range(n) for j in range(m))
    z=g[0]*n;z=z+[cost(z)]
    def feasible(z): return all(dot(r,z)<=v for r,v in zip(A,b)) and all(dot(r,z)==v for r,v in zip(B,h))
    assert feasible(z)
    r=linprog(list(map(float,c)),A_ub=[list(map(float,r)) for r in A],b_ub=list(map(float,b)),A_eq=[list(map(float,r)) for r in B] or None,b_eq=list(map(float,h)) or None,bounds=[(None,None)]*N,method='highs')
    if not r.success: raise RuntimeError(r.message)
    zz=[F(float(v)).limit_denominator(denominator) for v in r.x[:-1]];zz=zz+[cost(zz)]
    if feasible(zz) and zz[-1]<=z[-1]: z=zz
    upper=z[-1]
    lo=[g[i][j]-upper*s[j] for i in range(n) for j in range(m)]+[F(0)]
    hi=[g[i][j]+upper*s[j] for i in range(n) for j in range(m)]+[upper]
    lam=[max(F(0),-F(float(v)).limit_denominator(denominator)) for v in r.ineqlin.marginals]
    mu=[-F(float(v)).limit_denominator(denominator) for v in r.eqlin.marginals]
    residual=[c[j]+sum(l*p[j] for l,p in zip(lam,A))+sum(l*p[j] for l,p in zip(mu,B)) for j in range(N)]
    lower=max(F(0),-dot(lam,b)-dot(mu,h)+sum(min(v*l,v*u) for v,l,u in zip(residual,lo,hi)))
    assert feasible(z) and lower<=upper
    return dict(lower=lower,upper=upper,gap=upper-lower,values=[z[i*m:(i+1)*m] for i in range(n)],lambda_ub=lam,mu_eq=mu,dual_residual=residual,numeric=float(r.fun),scope='finite exact rational bounds; no global extension')
