"""Regression, exact enumeration oracle, and independent LP cross-checks."""
from fractions import Fraction as F
from itertools import combinations
import json, random
from scipy.optimize import linprog
from EMAR_SB_v5 import star_profile, global_witness_family, star_certificate, star_normal_form, star_marginal, star_global_prefix, star_residual, approximate_order, trimmed_prior_bound, _ratio
from EMAR_SB_v4 import vector_coordinate_recovery, robust_kernel_recovery, hybrid_recovery, kernel_tv_bound

if not __debug__:
    raise RuntimeError('test_v5.py requires Python assertions; do not run with -O or -OO')


def lp(K,g,s):
    n=len(g); m=len(K[0]); N=m+n*m+1; rows=[]; rhs=[]
    for i in range(n):
        for j in range(m):
            for sign in (1,-1):
                row=[0]*N; row[j]=sign; row[m+i*m+j]=-1; rows.append(row); rhs.append(sign*float(g[i]))
        row=[0]*N
        for j in range(m): row[m+i*m+j]=float(K[i][j]/s[i])
        row[-1]=-1; rows.append(row); rhs.append(0)
    r=linprog([0]*(N-1)+[1],A_ub=rows,b_ub=rhs,bounds=[(None,None)]*m+[(0,None)]*(n*m+1),method='highs')
    assert r.success
    return r.fun


def main():
    rng=random.Random(20261209); star_cases=0; subset_checks=0; certificate_checks=0; witness_family_checks=0; lp_checks=0; perturb_checks=0; trimmed_checks=0
    # Both outer and inner iterators; also repeated scales/targets in robust scenarios.
    K=[[1,0],[0,1]]; g=[[0,0],[0,1]]; edges=[(0,1,0)]
    a=vector_coordinate_recovery(K,g,[1,1],edges)
    b=vector_coordinate_recovery((iter(row) for row in K),iter(g),iter([1,1]),iter(edges))
    assert a['lower']==a['upper']==b['lower']==b['upper']==F(1,2)
    ks=[K,K[::-1]]
    a=robust_kernel_recovery(ks,[0,1],[1,2],edges)
    b=robust_kernel_recovery(iter(ks),iter([0,1]),iter([1,2]),iter(edges))
    assert a['lower']==b['lower'] and a['upper']==b['upper']
    example=star_profile([F(1,20)]*3+[F(17,20)],[1,1,1,0]); assert example['risk']==F(3,23) and example['profile'][1]==F(1,21) and example['kappa']==4
    assert example['risk']/example['profile'][1]==F(63,23)>F(5,2)
    base=star_profile([F(1,2),F(1,2)],[1,F(1,3)])
    perturbed=star_profile([F(1,2)-F(1,100),F(1,2)+F(1,100)],[1,F(1,3)])
    assert base['risk']==F(1,3) and base['kappa']==2 and base['active']==(0,)
    assert perturbed['risk']==F(33,100) and perturbed['profile'][1]==F(49,149)
    assert perturbed['kappa']==3 and perturbed['active']==(0,1)
    tied=global_witness_family([F(1,2),F(1,2)],[1,F(1,3)])
    assert tied['tied']==(1,) and tied['ratio_maximizer_count']==2 and tied['global_witness_count']==2 and tied['classification']=='global_family_threshold'
    assert star_residual([F(1,2),F(1,2)],[1,F(1,3)],e=F(1,3))==0
    assert star_global_prefix([F(1,2),F(1,2)],[1,F(1,3)])['risk']==F(1,3)
    mixed=global_witness_family([F(1,2),F(3,10),F(1,5)],[2,-1,3],1,[1,2,F(1,2)])
    assert mixed['active']==(0,2) and mixed['global_witness_count']==2 and mixed['ratio_maximizer_count']==1
    shifted=star_profile([F(1,2),F(1,2)],[4,F(10,3)],center_target=3)
    assert shifted['profile']==base['profile'] and shifted['risk']==base['risk'] and shifted['kappa']==base['kappa']
    shifted_cert=star_certificate([F(1,2),F(1,2)],[4,F(10,3)],leaves=[0,1],center_target=3)
    assert shifted_cert['lower']==base['risk'] and shifted_cert['gap']==0
    normal=star_normal_form([F(1,100),F(99,100)],[10,2])
    assert normal['relative_contrasts']==[F(10),F(2)]
    naive_sort=star_profile([F(1,100),F(99,100)],[10,2])
    assert naive_sort['profile'][1]==F(198,199) and naive_sort['witnesses'][1]==(1,)
    for m in range(1,8):
        for _ in range(20):
            raw=[rng.randrange(1,10) for _ in range(m)]; w=[F(x,sum(raw)) for x in raw]
            b=[F(rng.randrange(-5,6),rng.randrange(1,5)) for _ in w]; s=[F(rng.randrange(1,8),rng.randrange(1,5)) for _ in w]; s0=F(rng.randrange(1,8),rng.randrange(1,5))
            p=star_profile(w,b,s0,s); oracle=[F(0)]*(m+1)
            for l in range(1,m+1):
                for T in combinations(range(m),l):
                    value=sum(w[j]*abs(b[j]) for j in T)/(s0+sum(w[j]*s[j] for j in T)); oracle[l]=max(oracle[l],value); subset_checks+=1
                oracle[l]=max(oracle[l],oracle[l-1])
            assert p['profile']==oracle
            normal=star_normal_form(w,b,s0,s)
            for T in [tuple(),tuple(range(m))]:
                direct=_ratio(w,b,s0,s,T)
                q=normal['leaf_masses']; rho=normal['relative_contrasts']
                represented=sum((q[j]*rho[j] for j in T),F(0))/(normal['center_mass']+sum((q[j] for j in T),F(0)))
                assert direct==represented
            for j in range(m):
                if j not in p['witnesses'][min(1,m)]:
                    T=p['witnesses'][min(1,m)]
                    assert star_marginal(w,b,s0,s,T,j)==_ratio(w,b,s0,s,T+(j,))-_ratio(w,b,s0,s,T)
            if p['risk']>0:
                family=global_witness_family(w,b,s0,s)
                active=set(p['active'])
                tied={j for j in range(m) if abs(b[j])==p['risk']*s[j]}
                assert set(family['active'])==active and set(family['tied'])==tied
                assert family['critical_order']==p['kappa']
                assert family['ratio_maximizer_count']==2**len(tied)
                assert family['global_witness_count']==2**(m-len(active))
                global_subsets=set()
                for size in range(1,m+1):
                    for T in combinations(range(m),size):
                        if _ratio(w,b,s0,s,T)==p['risk']:
                            global_subsets.add(frozenset(T))
                expected={frozenset(T) for size in range(len(active),len(active|tied)+1)
                          for T in combinations(sorted(active|tied),size)
                          if active <= set(T)}
                assert global_subsets==expected
                assert len(global_subsets)==2**len(tied)
                for size in range(len(active),m+1):
                    for J in combinations(range(m),size):
                        if not active <= set(J):
                            continue
                        family_risk=max((_ratio(w,b,s0,s,T) for r in range(0,len(J)+1)
                                         for T in combinations(J,r)),default=F(0))
                        assert family_risk==p['risk']
                assert min(map(len,global_subsets))==len(active)
                witness_family_checks+=1
            for l,T in enumerate(p['witnesses']):
                cert=star_certificate(w,b,s0,s,T); assert cert['gap']==0 and cert['lower']==oracle[l]; certificate_checks+=1
            cert=star_certificate(w,b,s0,s); assert cert['lower']==p['risk']; certificate_checks+=1
            assert approximate_order(oracle)==p['kappa']
            assert all(p['risk']<=F(m,l)*oracle[l] for l in range(1,m+1))
            K=[w]+[[F(int(j==v)) for v in range(m)] for j in range(m)]; g=[F(0)]+b; sc=[s0]+s
            if m<=5:
                assert abs(lp(K,g,sc)-float(p['risk']))<1e-8; lp_checks+=1
            if p['risk']>0:
                keep=[0]+[j+1 for j in p['active'][:1]]
                tr=trimmed_prior_bound(K,g,sc,[],cert['decoder'],cert['prior'],cert['signed'],[],keep)
                rr=star_certificate(w,b,s0,s,[j-1 for j in keep[1:]])
                assert tr['lower']<=rr['lower'] and tr['tolerance']>=p['risk']-rr['lower']; trimmed_checks+=1
            w2=[(x+F(1,m))/2 for x in w]; K2=[w2]+K[1:]; p2=star_profile(w2,b,s0,s)
            delta=kernel_tv_bound(K,K2,g,sc)
            assert abs(p['risk']-p2['risk'])<=delta
            assert all(abs(x-y)<=delta for x,y in zip(p['profile'],p2['profile']))
            for eps in [F(0),F(1,10),F(1)]: assert approximate_order(p2['profile'],eps+2*delta)<=approximate_order(p['profile'],eps)
            perturb_checks+=1; star_cases+=1
    # Uniform/rare-active extremizers and weighted limits.
    for m in range(1,9):
        for l in range(1,m+1):
            exact_constant=max(F(m+l,2*l),F(m-1,l))
            for s0 in [F(1),F(10**6)]:
                p=star_profile([F(1,m)]*m,[1]*m,s0); ratio=p['risk']/p['profile'][l]
                assert ratio==(F(m,l)*s0+1)/(s0+1)
                if s0==1:
                    assert ratio==F(m+l,2*l) and ratio<=exact_constant
            if m>1:
                eta=F(1,10**6); p=star_profile([eta]*(m-1)+[1-(m-1)*eta],[1]*(m-1)+[0]); ratio=p['risk']/p['profile'][l]
                assert ratio<=exact_constant
                if l<m-2:
                    assert exact_constant==F(m-1,l) and ratio<exact_constant
    # Exact ties, signs, zero risk, very small probabilities and scales.
    for w,b,s0,s in [([F(1,2)]*2,[1,-1],1,[1,1]),([F(1,2)]*2,[0,0],1,[1,1]),([F(1,10**100),1-F(1,10**100)],[1,0],1,[1,1]),([F(1,2)]*2,[1,2],F(1,10**100),[F(1,10**100),1])]:
        p=star_profile(w,b,s0,s); assert star_certificate(w,b,s0,s)['lower']==p['risk']
    print(json.dumps(dict(iterator_regressions=2,star_cases=star_cases,subset_checks=subset_checks,certificate_checks=certificate_checks,witness_family_checks=witness_family_checks,lp_checks=lp_checks,perturbation_checks=perturb_checks,trimmed_prior_checks=trimmed_checks,extremal_combinations=36,edge_cases=4,counterexample=dict(risk='3/23',pair='1/21',ratio='63/23',critical_order=4)),indent=2))
if __name__=='__main__': main()
