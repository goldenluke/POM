"""v4: rational certificates, sparse normalized LP, exact two-history solver.
Legacy v3 remains unchanged. Numerical failure never becomes a proof.
"""
from fractions import Fraction as F
from itertools import combinations
from math import comb
from EMAR_SB_v3 import _data, verify_hybrid, weighted_error, minimum_lipschitz, extremal_family
from EMAR_SB_v2 import q


def network_affine_dimension(m, edges):
    """Iterative Kosaraju, O(m+|E|) graph work, no recursion limit."""
    if type(m) is not int or m < 1: raise ValueError('invalid vertex count')
    adj=[[] for _ in range(m)]; rev=[[] for _ in range(m)]
    for u,v,c in edges:
        if type(u) is not int or type(v) is not int or not 0<=u<m or not 0<=v<m or q(c)<0: raise ValueError('invalid edge')
        if q(c)==0: adj[u].append(v); rev[v].append(u)
    seen=set(); order=[]
    for root in range(m):
        if root in seen: continue
        seen.add(root); stack=[(root,iter(adj[root]))]
        while stack:
            u,it=stack[-1]; v=next(it,None)
            if v is None: order.append(u); stack.pop()
            elif v not in seen: seen.add(v); stack.append((v,iter(adj[v])))
    seen.clear(); count=0
    for root in reversed(order):
        if root in seen: continue
        count+=1; seen.add(root); stack=[root]
        while stack:
            for v in rev[stack.pop()]:
                if v not in seen: seen.add(v); stack.append(v)
    return count


def _cert(K,g,s,edges,a,p,z,f,method):
    r=verify_hybrid(K,g,s,edges,a,p,z,f)
    return dict(r,decoder=a,prior=p,signed=z,flow=f,method=method,optimal=r['gap']==0)


def _solve_full_rank(rows, rhs):
    """Solve a small exact affine system, or return ``None`` if impossible."""
    if not rows:
        return [] if not rhs else None
    M=[list(row)+[value] for row,value in zip(rows,rhs)]
    n=len(M); m=len(M[0])-1; pivot_row=0; pivots=[]
    for column in range(m):
        pivot=next((row for row in range(pivot_row,n) if M[row][column]),None)
        if pivot is None:
            continue
        M[pivot_row],M[pivot]=M[pivot],M[pivot_row]
        scale=M[pivot_row][column]
        M[pivot_row]=[value/scale for value in M[pivot_row]]
        for row in range(n):
            if row==pivot_row or not M[row][column]:
                continue
            scale=M[row][column]
            M[row]=[left-scale*right for left,right in zip(M[row],M[pivot_row])]
        pivots.append(column)
        pivot_row+=1
    for row in range(pivot_row,n):
        if all(M[row][column]==0 for column in range(m)) and M[row][-1]!=0:
            return None
    if len(pivots)!=m:
        return None
    solution=[F(0)]*m
    for row,column in enumerate(pivots):
        solution[column]=M[row][-1]
    return solution


def _active_exact_decoder(K,g,s,result):
    """Repair a near-optimal rational decoder on its active affine region.

    The LP proposal may differ from an exact vertex only by rounded
    coordinates.  Coordinates not equal to a target value are the affine
    variables on the current sign region.  Solving the active risk equations
    over ``Fraction`` values yields an exact primal certificate when all
    risks are at most the existing exact lower bound.
    """
    candidate=list(result.get('decoder',[]))
    lower=result.get('lower')
    if not candidate or lower is None:
        return None
    target_values=set(g)
    free=[v for v,value in enumerate(candidate) if value not in target_values]
    if not free:
        risks=[sum(K[i][v]*abs(candidate[v]-g[i]) for v in range(len(candidate)))/s[i] for i in range(len(g))]
        return candidate if max(risks,default=F(0))==lower else None
    if len(free)>len(g):
        return None

    def affine_risk(index):
        constant=F(0); coefficients=[F(0)]*len(free)
        for state,probability in enumerate(K[index]):
            weight=probability/s[index]
            if state in free:
                column=free.index(state)
                sign=1 if candidate[state]>=g[index] else -1
                coefficients[column]+=weight*sign
                constant-=weight*sign*g[index]
            else:
                constant+=weight*abs(candidate[state]-g[index])
        return constant,coefficients

    affine=[affine_risk(index) for index in range(len(g))]
    for active in combinations(range(len(g)),len(free)):
        rows=[affine[index][1] for index in active]
        rhs=[lower-affine[index][0] for index in active]
        solution=_solve_full_rank(rows,rhs)
        if solution is None:
            continue
        repaired=candidate[:]
        for column,state in enumerate(free):
            repaired[state]=solution[column]
        lo,hi=min(g),max(g)
        if any(value<lo or value>hi for value in repaired):
            continue
        risks=[sum(K[i][v]*abs(repaired[v]-g[i]) for v in range(len(repaired)))/s[i] for i in range(len(g))]
        if max(risks,default=F(0))==lower:
            return repaired
    return None


def _network_feasible(decoder, edges):
    """Verifica exatamente todas as restrições dirigidas do decodificador."""
    return all(decoder[v]-decoder[u] <= c for u,v,c in edges)


def pair_recovery(K,g,scales=None):
    """Exact rational two-history problem, O(m log m) arithmetic operations.
    Sort likelihood-ratio breakpoints, sweep the concave Bayes risk slopes.
    """
    K,g,s,_=_data(K,g,scales,()); m=len(K[0])
    if len(g)!=2: raise ValueError('two histories required')
    if g[0]>g[1]:
        r=pair_recovery(K[::-1],g[::-1],s[::-1]); return _cert(K,g,s,[],r['decoder'],r['prior'][::-1],r['signed'][::-1],[],'exact_pair')
    A=[x/s[0] for x in K[0]]; B=[x/s[1] for x in K[1]]; D=g[1]-g[0]
    bp=sorted((b/(a+b),v) for v,(a,b) in enumerate(zip(A,B)) if a and b)
    slope=sum(A[v] for _,v in bp); p=F(1,2); j=0
    while j<len(bp):
        p=bp[j][0]; end=j
        while end<len(bp) and bp[end][0]==p:
            v=bp[end][1]; slope-=A[v]+B[v]; end+=1
        if slope<=0: break
        j=end
    z=[min(p*a,(1-p)*b) for a,b in zip(A,B)]
    x=[]; ties=[]
    for v,(a,b) in enumerate(zip(A,B)):
        if p*a<(1-p)*b: x.append(F(1))
        else:
            x.append(F(0))
            if p*a==(1-p)*b and a+b: ties.append(v)
    diff=sum(a*t-b*(1-t) for a,b,t in zip(A,B,x))
    for v in ties:
        if diff>=0: break
        t=min(F(1),-diff/(A[v]+B[v])); x[v]=t; diff+=(A[v]+B[v])*t
    r=_cert(K,g,s,[],[g[0]+D*t for t in x],[p,1-p],[[-t for t in z],z],[],'exact_pair')
    if not r['optimal']: raise ArithmeticError('pair construction failed')
    return r


def hybrid_recovery(K,g,scales=None,edges=()):
    """Always returns a valid interval for well-formed finite rational input,
    subject to resource availability. Normalized sparse solver is only a proposal.
    """
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    K,g,s,edges=_data(K,g,scales,edges); n=len(g); m=len(K[0]); lo,hi=min(g),max(g); D=hi-lo; S=min(s)
    if n==2 and not edges: return pair_recovery(K,g,s)
    p=[F(1,n)]*n; zero=[[F(0)]*m for _ in g]; f=[F(0)]*len(edges)
    # best constant decoder exactly, all edges nonnegative
    e=max(max(F(0),g[j]-g[i])/(s[i]+s[j]) for i in range(n) for j in range(n)) if n<=256 else D/S
    a0=max(g[i]-e*s[i] for i in range(n)); a0=max(lo,min(hi,a0))
    best=_cert(K,g,s,edges,[a0]*m,p,zero,f,'constant_fallback')
    if best['optimal']: return best
    # Pair lower bound with zero flow remains valid even with network edges.
    # Bound work on large n; does not assert a complete profile.
    for i,j in combinations(range(min(n,16)),2):
        pair=pair_recovery([K[i],K[j]],[g[i],g[j]],[s[i],s[j]])
        if pair['lower']>best['lower']:
            pp=[F(0)]*n; zz=[row[:] for row in zero]; pp[i],pp[j]=pair['prior']; zz[i],zz[j]=pair['signed']
            best=_cert(K,g,s,edges,best['decoder'],pp,zz,f,'pair_bound')
    if best['optimal']: return best
    # x=(a-lo)/D; normalized objective e*S/D; capacities K*S/s.
    G=[(v-lo)/D for v in g]; W=[[v*S/t for v in row] for row,t in zip(K,s)]
    # omit edges >= D in solver (automatically satisfied in box)
    active=[j for j,(_,_,c) in enumerate(edges) if c<D]
    nm=n*m; N=m+nm+1; rows=[]; cols=[]; vals=[]; rhs=[]
    def add(entries,b):
        r=len(rhs); rhs.append(float(b))
        for c,v in entries:
            if v: rows.append(r); cols.append(c); vals.append(float(v))
    def mat(nc): return coo_matrix((vals,(rows,cols)),shape=(len(rhs),nc)).tocsr()
    for i in range(n):
        for v in range(m):
            for sign in (1,-1): add([(v,sign),(m+i*m+v,-1)],sign*G[i])
        add([(m+i*m+v,W[i][v]) for v in range(m)]+[(N-1,-1)],0)
    for j in active:
        u,v,c=edges[j]; add([(v,1),(u,-1)],c/D)
    try:
        r=linprog([0]*(N-1)+[1],A_ub=mat(N),b_ub=rhs,bounds=[(0,1)]*m+[(0,None)]*(nm+1),method='highs')
        if r.success:
            a=[lo+D*min(F(1),max(F(0),F(float(x)).limit_denominator(10**12))) for x in r.x[:m]]
            for _ in range(m-1):
                changed=False
                for u,v,c in edges:
                    if a[v]>a[u]+c: a[v]=a[u]+c; changed=True
                if not changed: break
            candidate=_cert(K,g,s,edges,a,best['prior'],best['signed'],best['flow'],'sparse_normalized')
            if candidate['upper']<best['upper']: best=candidate
        if best['optimal']: return best
        rows=[]; cols=[]; vals=[]; rhs=[]; M=n+nm+len(active); obj=np.zeros(M)
        er=[]; ec=[]; ev=[]
        def eq(row,col,value): er.append(row); ec.append(col); ev.append(value)
        for i in range(n):
            eq(0,i,1)
            for v in range(m):
                j=n+i*m+v; obj[j]=-float(G[i]); eq(v+1,j,-1)
                for sign in (1,-1): add([(i,-W[i][v]),(j,sign)],0)
        for t,j in enumerate(active):
            u,v,c=edges[j]; idx=n+nm+t; obj[idx]=float(c/D); eq(u+1,idx,-1); eq(v+1,idx,1)
        d=linprog(obj,A_ub=mat(M),b_ub=rhs,A_eq=coo_matrix((ev,(er,ec)),shape=(m+1,M)).tocsr(),b_eq=[1]+[0]*m,bounds=[(0,None)]*n+[(None,None)]*nm+[(0,None)]*len(active),method='highs')
        if d.success:
            rat=lambda x:F(float(x)).limit_denominator(10**12)
            pp=[max(F(0),rat(x)) for x in d.x[:n]]; total=sum(pp); pp=[x/total for x in pp] if total else p
            zz=[[max(-pp[i]*K[i][v]/s[i],min(pp[i]*K[i][v]/s[i],rat(d.x[n+i*m+v])/S)) for v in range(m)] for i in range(n)]
            ff=f[:]
            for t,j in enumerate(active): ff[j]=max(F(0),rat(d.x[n+nm+t])/S)
            candidate=_cert(K,g,s,edges,best['decoder'],pp,zz,ff,'sparse_normalized')
            if candidate['lower']>best['lower']: best=candidate
        best['solver_status']=[int(r.status),int(d.status)]
    except (ValueError,OverflowError,ArithmeticError) as exc:
        best['solver_diagnostic']=str(exc)
    repaired=_active_exact_decoder(K,g,s,best)
    if repaired is not None and _network_feasible(repaired,edges):
        best=_cert(K,g,s,edges,repaired,best['prior'],best['signed'],best['flow'],'active_exact_repair')
    return best


def obstruction_profile(K,g,scales=None,edges=(),max_subsets=10000):
    """Exact bounds on profile and critical order, with fixed graph."""
    K,g,s,edges=_data(K,g,scales,edges); n=len(g); cap=min(n,network_affine_dimension(len(K[0]),edges)+1)
    if sum(comb(n,k) for k in range(1,cap+1))>max_subsets: raise ValueError('subset budget exceeded')
    profile=[]; lower=upper=F(0); witness=None
    for k in range(1,cap+1):
        for J in combinations(range(n),k):
            r=hybrid_recovery([K[i] for i in J],[g[i] for i in J],[s[i] for i in J],edges)
            if witness is None or r['lower']>lower: lower=r['lower']; witness=J
            upper=max(upper,r['upper'])
        profile.append(dict(k=k,lower=lower,upper=upper,witness=witness))
    profile.extend(dict(profile[-1],k=k) for k in range(cap+1,n+1))
    return dict(profile=profile,kappa_interval=(next(x['k'] for x in profile if x['upper']>=lower),next((x['k'] for x in profile if x['lower']>=upper),cap)))


def sparse_witness(K,g,scales=None,edges=(),budget=100):
    """Greedy deletion; exact equality required, no claim of global minimum support."""
    K,g,s,edges=_data(K,g,scales,edges); n=len(g); base=hybrid_recovery(K,g,s,edges); J=list(range(n)); calls=0
    # The support of a certified optimal dual is already a valid witness.
    if base['optimal']:
        J=[i for i,p in enumerate(base['prior']) if p>0]
    for i in J[:]:
        if len(J)==1 or calls>=budget: break
        T=[j for j in J if j!=i]; calls+=1
        r=hybrid_recovery([K[j] for j in T],[g[j] for j in T],[s[j] for j in T],edges)
        if r['lower']>=base['upper']: J=T
    return dict(witness=J,lower=base['lower'],upper=base['upper'],proven=base['optimal'],calls=calls)


def robust_kernel_recovery(kernels,g,scales=None,edges=()):
    """One shared decoder, finite scenarios or their row-wise convex hulls."""
    g=list(g); scales=None if scales is None else list(scales)
    edges=list(edges)
    K=[]; G=[]; S=[]
    for kernel in kernels:
        k,t,s,_=_data(kernel,g,scales,()); K.extend(k); G.extend(t); S.extend(s)
    return hybrid_recovery(K,G,S,edges)


def vector_coordinate_recovery(K,targets,scales=None,edges=()):
    """Loss max over coordinates of per-coordinate expected absolute errors.
    Not expectation of vector max norm; independent coordinate constraints only.
    """
    g=[list(row) for row in targets]
    if not g or not g[0] or any(len(row)!=len(g[0]) for row in g): raise ValueError('invalid vector targets')
    K,_,scales,edges=_data(K,[row[0] for row in g],scales,edges)
    results=[hybrid_recovery(K,column,scales,edges) for column in zip(*g)]
    lo=max(r['lower'] for r in results); hi=max(r['upper'] for r in results)
    return dict(lower=lo,upper=hi,gap=hi-lo,decoder=list(map(list,zip(*(r['decoder'] for r in results)))),coordinates=results)


def kernel_tv_bound(K,K2,g,scales=None):
    """Uniform risk perturbation bound for fixed network, same g and scales."""
    K,g,s,_=_data(K,g,scales,()); K2,_,_,_=_data(K2,g,s,())
    if len(K[0])!=len(K2[0]): raise ValueError('different output alphabets')
    return (max(g)-min(g))*max(sum(abs(a-b) for a,b in zip(r,t))/(2*z) for r,t,z in zip(K,K2,s))
