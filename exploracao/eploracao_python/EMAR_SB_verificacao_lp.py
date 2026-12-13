"""Verificação opcional e independente: SciPy/HiGHS, 100 problemas finitos."""
import json, random
from fractions import Fraction as F
from scipy.optimize import linprog
import scipy
from EMAR_SB_validacao import emin_sorted

def verify():
    rng=random.Random(82731); maxdiff=0.0
    for _ in range(100):
        n=rng.randint(2,10); xs=[F(rng.randint(-12,12),4) for _ in range(n)]
        gs=[F(rng.randint(-20,20),3) for _ in range(n)]; L=F(rng.randint(0,12),2)
        rows=[]; rhs=[]
        for i in range(n):
            for sign in (-1,1):
                row=[0]*(n+1); row[i]=sign; row[-1]=-1
                rows.append(row); rhs.append(float(sign*gs[i]))
        for i in range(n):
            for j in range(i+1,n):
                for sign in (-1,1):
                    row=[0]*(n+1); row[i]=sign; row[j]=-sign
                    rows.append(row); rhs.append(float(L*abs(xs[i]-xs[j])))
        sol=linprog([0]*n+[1],A_ub=rows,b_ub=rhs,bounds=[(None,None)]*n+[(0,None)],method='highs')
        if not sol.success: raise RuntimeError(sol.message)
        diff=abs(sol.fun-float(emin_sorted(xs,gs,L))); maxdiff=max(maxdiff,diff)
        if diff>1e-7: raise AssertionError(diff)
    return {'scipy':scipy.__version__,'instances':100,'tolerance':1e-7,'max_abs_difference':maxdiff,'passed':100}
if __name__=='__main__': print(json.dumps(verify(),indent=2))
