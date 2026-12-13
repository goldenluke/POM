"""Exact heterogeneous stars and certified approximate witnesses.
All numbers use Fraction; subset indices are zero-based leaf indices.
"""
from fractions import Fraction as F
from itertools import combinations
from EMAR_SB_v2 import q
from EMAR_SB_v3 import _data, verify_hybrid
from EMAR_SB_v4 import vector_coordinate_recovery, robust_kernel_recovery


def _star_data(weights, targets, center_scale=1, scales=None):
    w=list(map(q,weights)); b=list(map(q,targets)); s0=q(center_scale)
    s=[F(1)]*len(w) if scales is None else list(map(q,scales))
    if not w or len(w)!=len(b) or len(w)!=len(s) or min(w)<=0 or sum(w)!=1 or s0<=0 or min(s)<=0:
        raise ValueError('invalid star weights, targets or scales')
    return w,b,s0,s


def _relative_star_data(weights, targets, center_scale=1, scales=None, center_target=0):
    w,b,s0,s=_star_data(weights,targets,center_scale,scales)
    c=q(center_target)
    return w,[x-c for x in b],s0,s,c


def _ratio(w,b,s0,s,T):
    return sum((w[j]*abs(b[j]) for j in T),F(0))/(s0+sum((w[j]*s[j] for j in T),F(0)))


def star_normal_form(weights,targets,center_scale=1,scales=None,center_target=0):
    """Return the exact normal form q0=s0, qj=w_j*s_j, rho_j=|b_j|/s_j."""
    w,b,s0,s,c=_relative_star_data(weights,targets,center_scale,scales,center_target)
    q=[w[j]*s[j] for j in range(len(w))]
    rho=[abs(b[j])/s[j] for j in range(len(w))]
    return dict(weights=w,relative_targets=b,center_scale=s0,scales=s,
                center_target=c,center_mass=s0,leaf_masses=q,
                relative_contrasts=rho)


def star_marginal(weights,targets,center_scale=1,scales=None,T=(),j=None,center_target=0):
    """Exact change R(T union {j})-R(T), using the normal-form identity."""
    data=star_normal_form(weights,targets,center_scale,scales,center_target)
    if j is None or type(j) is not int or not 0<=j<len(data['leaf_masses']):
        raise ValueError('invalid leaf index')
    T=tuple(T)
    if len(set(T))!=len(T) or any(type(i) is not int or not 0<=i<len(data['leaf_masses']) for i in T) or j in T:
        raise ValueError('invalid leaf subset')
    q0=data['center_mass']; q=data['leaf_masses']; rho=data['relative_contrasts']
    r=sum((q[i]*rho[i] for i in T),F(0))/(q0+sum((q[i] for i in T),F(0)))
    gain=q[j]*(rho[j]-r)/(q0+sum((q[i] for i in T),F(0))+q[j])
    direct=_ratio(data['weights'],data['relative_targets'],q0,data['scales'],T+(j,))-_ratio(data['weights'],data['relative_targets'],q0,data['scales'],T)
    if gain!=direct: raise ArithmeticError('normal-form marginal identity failed')
    return gain


def star_global_prefix(weights,targets,center_scale=1,scales=None,center_target=0):
    """Compute the global risk by sorting relative contrasts.

    Sorting by contrast is exact for the unrestricted global maximum,
    but not for the cardinality-limited profile.
    """
    data=star_normal_form(weights,targets,center_scale,scales,center_target)
    order=sorted(range(len(data['leaf_masses'])),
                 key=lambda j:(-data['relative_contrasts'][j],j))
    num=F(0); den=data['center_mass']; prefixes=[()]
    values=[F(0)]
    current=[]
    for j in order:
        current.append(j)
        num+=data['leaf_masses'][j]*data['relative_contrasts'][j]
        den+=data['leaf_masses'][j]
        prefixes.append(tuple(sorted(current)))
        values.append(num/den)
    risk=max(values)
    best=values.index(risk)
    active=tuple(j for j in range(len(order))
                  if data['relative_contrasts'][j]>risk)
    tied=tuple(j for j in range(len(order))
                if data['relative_contrasts'][j]==risk)
    return dict(risk=risk, witness=prefixes[best], active=active, tied=tied,
                prefixes=prefixes, values=values)


def star_residual(weights,targets,center_scale=1,scales=None,e=None,center_target=0):
    """Return the exact global residual F(e)."""
    data=star_normal_form(weights,targets,center_scale,scales,center_target)
    if e is None:
        e=star_global_prefix(weights,targets,center_scale,scales,center_target)['risk']
    e=q(e)
    residual=sum((data['weights'][j]*max(F(0),abs(data['relative_targets'][j])-e*data['scales'][j])
                  for j in range(len(data['weights']))),F(0))-e*data['center_scale']
    return residual


def star_profile(weights,targets,center_scale=1,scales=None,center_target=0):
    """Exact entire profile via order/sign breakpoints; O(m^3 log(m+1)) arithmetic."""
    w,b,s0,s,_=_relative_star_data(weights,targets,center_scale,scales,center_target); m=len(w)
    A=[w[j]*abs(b[j]) for j in range(m)]; B=[w[j]*s[j] for j in range(m)]
    end=max(abs(b[j])/s[j] for j in range(m)); cuts={F(0),end}
    for j in range(m): cuts.add(A[j]/B[j])
    for i,j in combinations(range(m),2):
        if B[i]!=B[j]:
            t=(A[i]-A[j])/(B[i]-B[j])
            if 0<=t<=end: cuts.add(t)
    cuts=sorted(cuts); samples=cuts+[(a+b)/2 for a,b in zip(cuts,cuts[1:])]
    best=[F(0)]*(m+1); witness_refs=[None]*(m+1)
    for sample_index,t in enumerate(samples):
        order=sorted(range(m),key=lambda j:(-(A[j]-t*B[j]),j))
        num=F(0); den=s0; T=[]
        for j in order:
            if A[j]-t*B[j]<=0: break
            T.append(j); num+=A[j]; den+=B[j]; l=len(T); value=num/den
            if value>best[l]: best[l]=value; witness_refs[l]=(sample_index,l)
    for l in range(1,m+1):
        if best[l-1]>=best[l]:
            best[l]=best[l-1]; witness_refs[l]=witness_refs[l-1]
    # Store only a sample/prefix reference during the O(m^2) scan. Rebuild
    # sorted witness indices once the values have been determined, so copying
    # witness tuples does not inflate the stated arithmetic complexity.
    witnesses=[()]
    for ref in witness_refs[1:]:
        if ref is None:
            witnesses.append(())
            continue
        sample_index,l=ref; t=samples[sample_index]
        order=sorted(range(m),key=lambda j:(-(A[j]-t*B[j]),j))
        witnesses.append(tuple(sorted(j for j in order[:l] if A[j]-t*B[j]>0)))
    E=best[-1]; active=tuple(j for j in range(m) if abs(b[j])>E*s[j])
    kappa=1+len(active) if E else 1
    if best[kappa-1]!=E or (kappa>1 and best[kappa-2]>=E): raise ArithmeticError('critical order inconsistent')
    return dict(profile=best,witnesses=witnesses,risk=E,kappa=kappa,active=active,breakpoints=len(cuts))


def global_witness_family(weights,targets,center_scale=1,scales=None,center_target=0):
    """Classify every minimum-risk leaf subset without enumerating subsets.

    For positive global risk, the exact family is
    ``active <= T <= active | tied`` where ``active`` uses ``>`` and
    ``tied`` uses equality at the global risk.  The returned count is
    therefore exact; the degenerate zero-risk case is reported separately.
    """
    w,b,s0,s,_=_relative_star_data(weights,targets,center_scale,scales,center_target)
    result=star_profile(w,b,s0,s)
    E=result['risk']
    active=tuple(j for j in range(len(w)) if abs(b[j])>E*s[j])
    tied=tuple(j for j in range(len(w)) if abs(b[j])==E*s[j])
    return dict(risk=E,critical_order=result['kappa'],active=active,tied=tied,
                minimum_leaf_witness=active,
                ratio_maximizer_count=(2**len(tied) if E else None),
                global_witness_count=(2**(len(w)-len(active)) if E else None),
                classification='global_family_threshold' if E else 'zero_risk_degenerate')


def star_certificate(weights,targets,center_scale=1,scales=None,leaves=None,center_target=0):
    """Certify the risk for center plus given leaves using the exact v3 verifier.
    Absent leaves are unconstrained outputs, not deleted outputs.
    """
    w,b,s0,s,c=_relative_star_data(weights,targets,center_scale,scales,center_target); m=len(w)
    J=tuple(range(m)) if leaves is None else tuple(leaves)
    if len(set(J))!=len(J) or any(type(j) is not int or not 0<=j<m for j in J): raise ValueError('invalid leaf subset')
    # Find the root by active-set removal, starting with every selected leaf.
    # Removing a term with |b_j| <= e*s_j cannot decrease the ratio.
    T=list(J)
    while True:
        e=_ratio(w,b,s0,s,T); active=[j for j in T if abs(b[j])>e*s[j]]
        if active==T: break
        T=active
    e=_ratio(w,b,s0,s,T)
    sign=lambda x: (x>0)-(x<0)
    a=[c+sign(b[j])*max(F(0),abs(b[j])-e*s[j]) if j in J else c for j in range(m)]
    K=[w]+[[F(int(v==j)) for v in range(m)] for j in J]; g=[c]+[c+b[j] for j in J]; scales=[s0]+[s[j] for j in J]
    den=s0+sum((w[j]*s[j] for j in T),F(0)); p=[s0/den]+[w[j]*s[j]/den if j in T else F(0) for j in J]
    z=[[F(0)]*m for _ in g]
    for i,j in enumerate(J,1):
        if j in T: z[0][j]=-sign(b[j])*w[j]/den; z[i][j]=-z[0][j]
    r=verify_hybrid(K,g,scales,[],a,p,z,[])
    if r['lower']!=e or r['upper']!=e or not r['dual_feasible']: raise ArithmeticError('star certificate failed')
    return dict(r,decoder=a,prior=p,signed=z,active=tuple(T),leaves=J)


def approximate_order(profile,epsilon=0):
    """Exact order from a complete exact monotone profile (not intervals)."""
    vals=list(map(q,profile)); eps=q(epsilon)
    if not vals or vals[0]!=0 or eps<0 or any(a>b for a,b in zip(vals,vals[1:])): raise ValueError('invalid profile or tolerance')
    return next(i+1 for i,x in enumerate(vals) if vals[-1]-x<=eps)


def trimmed_prior_bound(K,g,scales,edges,decoder,prior,signed,flow,keep):
    """Verify original certificate then derive a lower bound for a subfamily.
    Returns a certified absolute tolerance, not an exact critical order.
    """
    K,g,s,edges=_data(K,g,scales,edges); p=list(map(q,prior)); keep=tuple(keep)
    if not keep or len(set(keep))!=len(keep) or any(type(i) is not int or not 0<=i<len(g) for i in keep): raise ValueError('invalid witness indices')
    cert=verify_hybrid(K,g,s,edges,decoder,p,signed,flow)
    mass=sum(p[i] for i in keep)
    if mass<=0: raise ValueError('zero retained prior mass')
    D=max(g)-min(g); excluded=sum(p[i]*D/s[i] for i in range(len(g)) if i not in keep)
    lower=max(F(0),(cert['lower']-excluded)/mass)
    return dict(lower=lower,global_upper=cert['upper'],tolerance=cert['upper']-lower,mass=mass,keep=keep)
