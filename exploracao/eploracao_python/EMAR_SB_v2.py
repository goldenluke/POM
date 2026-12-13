"""EMAR-SB v2: exact finite recovery on constraint networks; scoped certification.
Legacy modules are retained for historical reproduction. No external attestation.
"""
from fractions import Fraction as F
from pathlib import Path
import hashlib
from EMAR_SB_validacao import bound_run, verify_bound, digest, canonical
from EMAR_SB_certificacao import certify as legacy_certify


def q(x):
    if type(x) not in (int,F): raise ValueError('use int or Fraction')
    return F(x)


def network_recovery(n, edges, observations):
    """a[v]-a[u]<=c for edges; |a[v]-g|<=e*s for observations.
    Nonnegative rational edge budgets, positive rational scales. None = unreachable.
    Returns exact optimum, feasible decoder, discriminating pair, distances.
    """
    if type(n) is not int or n<1: raise ValueError('invalid size')
    def vertex(v):
        if type(v) is not int or not 0<=v<n: raise ValueError('invalid vertex')
        return v
    D=[[None]*n for _ in range(n)]
    nxt=[[None]*n for _ in range(n)]
    for i in range(n): D[i][i]=F(0); nxt[i][i]=i
    for u,v,c in edges:
        u,v,c=vertex(u),vertex(v),q(c)
        if c<0: raise ValueError('negative budget')
        if D[u][v] is None or c<D[u][v]: D[u][v]=c; nxt[u][v]=v
    obs=[(vertex(v),q(g),q(s)) for v,g,s in observations]
    if not obs or any(s<=0 for _,_,s in obs): raise ValueError('invalid observations')
    for k in range(n):
        for i in range(n):
            if D[i][k] is None: continue
            for j in range(n):
                if D[k][j] is None: continue
                d=D[i][k]+D[k][j]
                if D[i][j] is None or d<D[i][j]: D[i][j]=d; nxt[i][j]=nxt[i][k]
    e=F(0); witness=None
    for i,(u,g,s) in enumerate(obs):
        for j,(v,h,t) in enumerate(obs):
            if D[u][v] is not None:
                z=(h-g-D[u][v])/(s+t)
                if z>e: e,witness=z,(i,j)
    # All vertices have finite upper fallback; nonnegative edges preserve it.
    M=max(g+e*s for _,g,s in obs)
    a=[min([M]+[g+e*s+D[u][v] for u,g,s in obs if D[u][v] is not None]) for v in range(n)]
    assert all(abs(a[v]-g)<=e*s for v,g,s in obs)
    assert all(a[j]-a[i]<=D[i][j] for i in range(n) for j in range(n) if D[i][j] is not None)
    path=None
    if witness is not None:
        u,v=obs[witness[0]][0],obs[witness[1]][0]
        path=[u]
        while u!=v:
            u=nxt[u][v]; path.append(u)
            if len(path)>n: raise RuntimeError('unexpected path cycle')
    return dict(error=e,values=a,witness=witness,witness_path=path,distances=D)


def code_hashes():
    base=Path(__file__).resolve().parent
    return {name:hashlib.sha256((base/name).read_bytes()).hexdigest() for name in ('EMAR_SB_validacao.py','EMAR_SB_certificacao.py','EMAR_SB_v2.py')}


def replay_ledger(p):
    """Content-addressed logical replay DAG; not a capture of actual reads."""
    r=bound_run(p['run_id'],p['rows'],p['t'],p['cutoff'],p['domains'],p['refs'],transport_id=p['transport_id'],encoder_id=p['encoder_id'])['payload']
    config={k:r[k] for k in ('t','cutoff','domains','refs','encoder_id','transport_id','procedure','serialization')}
    ledger={}
    def stage(name,op,parents,value):
        ledger[name]={'operation':op,'inputs':tuple((k,ledger[k]['artifact']) for k in parents),'artifact':digest(value)}
    stage('snapshot','declared-input',(),r['rows']); stage('config','declared-config',(),config)
    stage('history','materialize',('snapshot','config'),r['hist'])
    stage('output','encode',('snapshot','config'),r['out'])
    stage('old','encode-old',('snapshot','config'),r['old'])
    stage('transport','transport',('output','config'),r['transport'])
    stage('target','select-target',('history','config'),r['target'])
    return ledger


def bind_v2(legacy_manifest):
    p=legacy_manifest['payload']
    if not verify_bound(legacy_manifest,legacy_manifest['sha256']): raise ValueError('invalid replay')
    body={'legacy':legacy_manifest,'ledger':replay_ledger(p),'code':code_hashes(),'version':'2.0'}
    return {'body':body,'sha256':digest(body)}


def certify_v2(manifests, expected, protocol, expected_protocol):
    """Always scope real operational execution to inconclusive absent external capture.
    The old audit is a declared-trace diagnostic, never an external attestation.
    """
    out={'binding':'invalid','artifact_correspondence':'inconclusive','execution_assurance':'not_attested','operation':'inconclusive','integrated':'inconclusive'}
    try:
        ms=tuple(manifests); legacy=[]; refs={}; matches=[]
        if type(expected) is not dict or not expected: raise ValueError('no trusted reference')
        for m in ms:
            b=m['body']; old=b['legacy']; p=old['payload']; rid=p['run_id']
            if rid in refs or set(m)!={'body','sha256'} or set(b)!={'legacy','ledger','code','version'}: raise ValueError('shape or duplicate')
            if m['sha256']!=expected[rid] or digest(b)!=m['sha256'] or b['version']!='2.0': raise ValueError('binding mismatch')
            if b['code']!=code_hashes() or not verify_bound(old,old['sha256']) or canonical(b['ledger'])!=canonical(replay_ledger(p)): raise ValueError('artifact or code mismatch')
            default=bound_run(rid,p['rows'],p['t'],p['cutoff'],p['domains'],p['refs'],transport_id=p['transport_id'],encoder_id=p['encoder_id'])['payload']
            matches.append(p['synthetic_trace'] is True and p['output']==default['output'] and canonical(p['trace'])==canonical(default['trace']))
            refs[rid]=old['sha256']; legacy.append(old)
        if set(refs)!=set(expected): raise ValueError('domain mismatch')
        report=legacy_certify(legacy,refs,protocol,expected_protocol)
        if report['binding']!='pass': raise ValueError(report.get('diagnostic','invalid protocol'))
        out.update(report); out['declared_operation']=report['operation']; out['artifact_correspondence']='pass' if all(matches) else 'inconclusive'
        out['execution_assurance']='synthetic_only' if all(matches) else 'not_attested'
        # Retain independently established violations; don't promote a declaration to real conformity.
        if not all(matches):
            out['operation']='violated' if report['operation']=='violated' else 'inconclusive'
        out['integrated']='inconclusive' if report['evidence']=='invalid' else 'violated' if 'violated' in (out['operation'],out['recovery'],out['transport']) else 'pass' if all(matches) and all(out[k]=='pass' for k in ('operation','recovery','transport')) else 'inconclusive'
        out['scope']='finite synthetic replay only; no real execution attestation'
    except (ValueError,TypeError,KeyError,IndexError,AttributeError,OverflowError) as exc:
        out.update(binding='invalid',integrated='inconclusive',diagnostic=str(exc))
    return out


def stochastic_absolute(K, targets):
    """Finite minimax absolute-loss recovery, primal and dual numerical LP.
    Returns numeric residuals and exact rational risk bound for returned decoder
    and prior, using rational input (not an exact optimality claim).
    """
    import numpy as np
    from scipy.optimize import linprog
    K=[[q(x) for x in row] for row in K]; g=list(map(q,targets))
    n=len(g); m=len(K[0]) if K else 0
    if not n or not m or len(K)!=n or any(len(r)!=m or min(r)<0 or sum(r)!=1 for r in K): raise ValueError('invalid finite kernel')
    # Actions can be restricted to observed target values for randomized policies.
    # Conditional mean has no greater absolute risk by Jensen.
    actions=sorted(set(g)); k=len(actions)
    loss=[[[K[i][j]*abs(a-g[i]) for a in actions] for j in range(m)] for i in range(n)]
    A=np.array([[float(x) for r in L for x in r]+[-1.] for L in loss]); c=np.zeros(m*k+1); c[-1]=1
    eq=np.zeros((m,m*k+1))
    for j in range(m): eq[j,j*k:(j+1)*k]=1
    res=linprog(c,A_ub=A,b_ub=np.zeros(n),A_eq=eq,b_eq=np.ones(m),bounds=(0,None),method='highs')
    if not res.success: raise RuntimeError(res.message)
    def prob(xs):
        z=[max(F(0),F(float(x))) for x in xs]; s=sum(z)
        return [x/s for x in z] if s else [F(1,len(z))]*len(z)
    prior=prob(-res.ineqlin.marginals)
    decoder=[sum(p*a for p,a in zip(prob(res.x[j*k:(j+1)*k]),actions)) for j in range(m)]
    upper=max(sum(K[i][j]*abs(decoder[j]-g[i]) for j in range(m)) for i in range(n))
    lower=sum(min(sum(prior[i]*loss[i][j][a] for i in range(n)) for a in range(k)) for j in range(m))
    assert lower<=upper
    return dict(lower=lower,upper=upper,gap=upper-lower,decoder=decoder,prior=prior,numeric=float(res.fun))
