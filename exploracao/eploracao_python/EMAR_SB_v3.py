"""EMAR-SB 3: finite rational data, exact bounds, numerical LP proposals.
No external attestation; legacy code remains unchanged for regression.
"""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import hashlib
from EMAR_SB_v2 import q, network_recovery, bind_v2, certify_v2
from EMAR_SB_validacao import digest


def weighted_error(distances, targets, L, scales=None):
    """Teorema 6.3: distances between nonempty uncertainty sets (or points).
    Caller must justify distances; they need not form a metric on the sets.
    """
    g=list(map(q,targets)); n=len(g); L=q(L)
    s=[F(1)]*n if scales is None else list(map(q,scales))
    d=[list(map(q,row)) for row in distances]
    if not n or L<0 or len(s)!=n or min(s)<=0 or len(d)!=n or any(len(row)!=n for row in d): raise ValueError('invalid dimensions or scales')
    if any(d[i][j]<0 or d[i][j]!=d[j][i] or (i==j and d[i][j]!=0) for i in range(n) for j in range(n)): raise ValueError('invalid distances')
    return max(max(F(0),abs(g[i]-g[j])-L*d[i][j])/(s[i]+s[j]) for i in range(n) for j in range(n))


def minimum_lipschitz(distances, targets, epsilon=0):
    """None = no finite admissible L; distances must be a pseudometric."""
    g=list(map(q,targets)); eps=q(epsilon); d=[list(map(q,row)) for row in distances]
    if eps<0: raise ValueError('negative tolerance')
    weighted_error(d,g,0)
    if any(d[i][j]>d[i][k]+d[k][j] for i in range(len(g)) for j in range(len(g)) for k in range(len(g))): raise ValueError('not a pseudometric')
    ans=F(0)
    for i in range(len(g)):
        for j in range(len(g)):
            num=max(F(0),abs(g[i]-g[j])-2*eps)
            if d[i][j]==0:
                if num: return None
            else: ans=max(ans,num/d[i][j])
    return ans


def _data(K,g,s,edges):
    K=[list(map(q,r)) for r in K]; g=list(map(q,g)); n=len(g); m=len(K[0]) if K else 0
    s=[F(1)]*n if s is None else list(map(q,s))
    if not n or not m or len(K)!=n or len(s)!=n or min(s)<=0 or any(len(r)!=m or min(r)<0 or sum(r)!=1 for r in K): raise ValueError('invalid kernel or scales')
    edges=[(u,v,q(c)) for u,v,c in edges]
    if any(type(u) is not int or type(v) is not int or not 0<=u<m or not 0<=v<m or c<0 for u,v,c in edges): raise ValueError('invalid edge')
    return K,g,s,edges


def verify_hybrid(K,g,s,edges,a,p,qv,f):
    """Exact rational upper/lower bounds; residual-aware dual box bound.
    Exact dual feasibility iff residual is zero. All arithmetic exact.
    """
    K,g,s,edges=_data(K,g,s,edges); n=len(g); m=len(K[0]); lo,hi=min(g),max(g)
    a=list(map(q,a)); p=list(map(q,p)); qv=[list(map(q,row)) for row in qv]; f=list(map(q,f))
    if len(a)!=m or len(p)!=n or len(qv)!=n or any(len(r)!=m for r in qv) or len(f)!=len(edges): raise ValueError('certificate shape')
    if any(not lo<=x<=hi for x in a) or any(a[v]-a[u]>c for u,v,c in edges): raise ValueError('infeasible decoder')
    if min(p)<0 or sum(p)!=1 or any(x<0 for x in f) or any(abs(qv[i][v])>p[i]*K[i][v]/s[i] for i in range(n) for v in range(m)): raise ValueError('invalid dual capacities')
    residual=[-sum(qv[i][v] for i in range(n)) for v in range(m)]
    for (u,v,c),flow in zip(edges,f): residual[u]-=flow; residual[v]+=flow
    B=sum(g[i]*qv[i][v] for i in range(n) for v in range(m))-sum(c*flow for (_,_,c),flow in zip(edges,f))
    B=max(F(0),B+sum(min(r*lo,r*hi) for r in residual))
    U=max(sum(K[i][v]*abs(a[v]-g[i]) for v in range(m))/s[i] for i in range(n))
    if B>U: raise ArithmeticError('inconsistent certificate')
    return dict(lower=B,upper=U,gap=U-B,dual_feasible=not any(residual),residual=residual)


def hybrid_recovery(K,g,scales=None,edges=()):
    """Primal/dual LP separately solved, then bounds verified rationally.
    Decoder repaired by shortest-path closure. Dual residual corrected on box.
    """
    import numpy as np
    from scipy.optimize import linprog
    K,g,s,edges=_data(K,g,scales,edges); n=len(g); m=len(K[0]); nm=n*m; b=[]; A=[]
    for i in range(n):
        for v in range(m):
            for sign in (1,-1):
                row=np.zeros(m+nm+1); row[v]=sign; row[m+i*m+v]=-1; A.append(row); b.append(float(sign*g[i]))
        row=np.zeros(m+nm+1); row[m+i*m:m+(i+1)*m]=[float(x/s[i]) for x in K[i]]; row[-1]=-1; A.append(row); b.append(0.)
    for u,v,c in edges:
        row=np.zeros(m+nm+1); row[v]+=1; row[u]-=1; A.append(row); b.append(float(c))
    lo,hi=min(g),max(g)
    r=linprog([0]*(m+nm)+[1],A_ub=A,b_ub=b,bounds=[(float(lo),float(hi))]*m+[(0,None)]*(nm+1),method='highs')
    if not r.success: raise RuntimeError(r.message)
    # Dual variables p, q signed, f nonnegative; separate LP.
    N=n+nm+len(edges); obj=np.zeros(N); ub=[]; eq=np.zeros((m+1,N)); eq[0,:n]=1
    for i in range(n):
        for v in range(m):
            j=n+i*m+v; obj[j]=-float(g[i]); eq[v+1,j]=-1
            for sign in (1,-1):
                row=np.zeros(N); row[i]=-float(K[i][v]/s[i]); row[j]=sign; ub.append(row)
    for j,(u,v,c) in enumerate(edges):
        idx=n+nm+j; obj[idx]=float(c); eq[u+1,idx]-=1; eq[v+1,idx]+=1
    d=linprog(obj,A_ub=ub,b_ub=np.zeros(len(ub)),A_eq=eq,b_eq=[1]+[0]*m,bounds=[(0,None)]*n+[(None,None)]*nm+[(0,None)]*len(edges),method='highs')
    if not d.success: raise RuntimeError(d.message)
    def rat(x): return F(float(x)).limit_denominator(10**9)
    a=[min(hi,max(lo,rat(x))) for x in r.x[:m]]
    # Nonnegative costs ensure closure remains in [lo,hi].
    for _ in range(m-1):
        for u,v,c in edges: a[v]=min(a[v],a[u]+c)
    p=[max(F(0),rat(x)) for x in d.x[:n]]; total=sum(p); p=[x/total for x in p] if total else [F(1,n)]*n
    qv=[[min(p[i]*K[i][v]/s[i],max(-p[i]*K[i][v]/s[i],rat(d.x[n+i*m+v]))) for v in range(m)] for i in range(n)]
    f=[max(F(0),rat(x)) for x in d.x[n+nm:]]
    out=verify_hybrid(K,g,s,edges,a,p,qv,f)
    out.update(decoder=a,prior=p,signed=qv,flow=f,primal_numeric=float(r.fun),dual_numeric=float(-d.fun))
    return out


def network_affine_dimension(m,edges):
    """Number of SCCs in zero-cost subgraph; costs are nonnegative."""
    if type(m) is not int or m<1: raise ValueError('invalid vertex count')
    _,_,_,edges=_data([[F(1,m)]*m],[0],None,edges)
    reach=[[i==j for j in range(m)] for i in range(m)]
    for u,v,c in edges:
        if c==0: reach[u][v]=True
    for k in range(m):
        for i in range(m):
            if reach[i][k]:
                for j in range(m): reach[i][j]=reach[i][j] or reach[k][j]
    return sum(not any(reach[i][j] and reach[j][i] for j in range(i)) for i in range(m))


def obstruction_profile(K,g,scales=None,edges=(),max_subsets=10000):
    """Exhaustive small-instance profile; interval, not unjustified equality.
    Helly saturation at min(n,d+1), d = network affine dimension; graph fixed.
    """
    from math import comb
    K,g,s,edges=_data(K,g,scales,edges); n=len(g); m=len(K[0]); kmax=min(n,network_affine_dimension(m,edges)+1)
    if sum(comb(n,k) for k in range(1,kmax+1))>max_subsets: raise ValueError('subset budget exceeded')
    profile=[]
    for k in range(1,kmax+1):
        lower=upper=F(0); witness=None
        for J in combinations(range(n),k):
            r=hybrid_recovery([K[i] for i in J],[g[i] for i in J],[s[i] for i in J],edges)
            if witness is None or r['lower']>lower: lower=r['lower']; witness=J
            upper=max(upper,r['upper'])
        if profile:
            if profile[-1]['lower']>lower: lower=profile[-1]['lower']; witness=profile[-1]['witness']
            upper=max(upper,profile[-1]['upper'])
        profile.append(dict(k=k,lower=lower,upper=upper,witness=witness))
    profile.extend(dict(profile[-1],k=k) for k in range(kmax+1,n+1))
    final=profile[-1]; possible=[z['k'] for z in profile if z['upper']>=final['lower']]; proven=[z['k'] for z in profile if z['lower']>=final['upper']]
    return dict(profile=profile,kappa_interval=(min(possible),min(proven) if proven else kmax))


def extremal_family(weights):
    """Nonuniform star; closed profile using k-1 largest weights."""
    w=list(map(q,weights)); m=len(w)
    if not m or min(w)<=0 or sum(w)!=1: raise ValueError('positive normalized weights required')
    K=[w]+[[F(i==j) for j in range(m)] for i in range(m)]
    p=F(0); profile=[p]
    for x in sorted(w,reverse=True): p+=x; profile.append(p/(1+p))
    return dict(K=K,g=[0]+[1]*m,profile=profile,kappa=m+1)


def hybrid_exact(K,g,edges=()):
    K,g,s,edges=_data(K,g,None,edges); m=len(K[0])
    r=network_recovery(m,edges,[(v,g[i],1) for i,row in enumerate(K) for v,w in enumerate(row) if w>0])
    return dict(exact=r['error']==0,witness=r['witness'],witness_path=r['witness_path'])


def _code_hash(): return hashlib.sha256(Path(__file__).read_bytes()).hexdigest()


def bind_v3(legacy_manifest):
    body=dict(version='3.0',v2=bind_v2(legacy_manifest),code=_code_hash())
    return dict(body=body,sha256=digest(body))


def certify_v3(manifests,expected,protocol,expected_protocol):
    """Scope explicitly bound: first_numeric or full (all masks and values, max norm).
    Radius denotes closed balls in ambient real vector space, not valid schemas.
    v2 retained only for binding, transport and operation; recompute recovery.
    """
    out=dict(binding='invalid',integrated='inconclusive')
    try:
        if digest(protocol)!=expected_protocol or type(expected) is not dict: raise ValueError('unbound protocol')
        scope=protocol['recovery_projection']
        if scope not in ('first_numeric','full'): raise ValueError('unknown projection')
        p={k:v for k,v in protocol.items() if k!='recovery_projection'}
        ms=[]; refs={}; payloads=[]
        for entry in manifests:
            body=entry['body']; v=body['v2']; payload=v['body']['legacy']['payload']; rid=payload['run_id']
            if rid in refs or body['version']!='3.0' or body['code']!=_code_hash() or digest(body)!=entry['sha256'] or expected[rid]!=entry['sha256']: raise ValueError('invalid binding')
            ms.append(v); refs[rid]=v['sha256']; payloads.append(payload)
        if set(refs)!=set(expected): raise ValueError('incomplete domain')
        out=certify_v2(ms,refs,p,digest(p))
        if out['binding']!='pass': return out
        for key in ('error','robust_error','error_scope'): out.pop(key,None)
        available=[x for x in payloads if x['target'] is not None and (scope=='full' or x['out'][0][0]==1)]
        out.update(recovery_projection=scope,metric='absolute' if scope=='first_numeric' else 'max norm on flattened (mask,value) pairs',uncertainty='closed ambient real balls',case_coverage='complete' if len(available)==len(payloads) else 'evaluable_subset_lower_bound',n_evaluable=len(available),missing_targets=len(payloads)-len(available),recovery='inconclusive')
        if available:
            xs=[(x['out'][0][1],) if scope=='first_numeric' else tuple(z for pair in x['out'] for z in pair) for x in available]; g=[x['target'] for x in available]
            d=[[max(abs(u-v) for u,v in zip(a,b)) for b in xs] for a in xs]; radius=p['radius']; rd=[[max(F(0),v-2*radius) for v in row] for row in d]
            err=weighted_error(d,g,p['L']); robust=weighted_error(rd,g,p['L'])
            out.update(error=str(err),robust_error=str(robust),recovery='violated' if robust>p['epsilon'] else 'pass' if len(available)==len(payloads) else 'inconclusive')
        states=[out[k] for k in ('operation','transport','recovery')]
        out['integrated']='inconclusive' if out['evidence']=='invalid' else 'violated' if 'violated' in states else 'pass' if all(x=='pass' for x in states) and out['execution_assurance']=='synthetic_only' else 'inconclusive'
    except (ValueError,TypeError,KeyError,IndexError,AttributeError,OverflowError) as e: out.update(binding='invalid',integrated='inconclusive',diagnostic=str(e))
    return out
