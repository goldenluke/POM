"""Otimização finita (C.2): alvo vetorial, norma máxima ponderada, C poliédrico.
Não certifica extensão global. HiGHS retorna solução numérica; verifica-se viabilidade
com tolerância explícita, sem pretensão de prova exata do ótimo.
"""
import numpy as np
from scipy.optimize import linprog

def solve_joint(distances, targets, L, scales, C_ub=None, b_ub=None, C_eq=None, b_eq=None, tol=1e-7):
    d,g,s=np.asarray(distances,float),np.asarray(targets,float),np.asarray(scales,float)
    if g.ndim!=2 or not all(g.shape) or not np.isfinite(g).all(): raise ValueError('alvos inválidos')
    n,m=g.shape
    if d.shape!=(n,n) or not np.isfinite(d).all() or np.any(d<0) or not np.array_equal(d,d.T) or np.any(np.diag(d)!=0): raise ValueError('distâncias inválidas')
    if any(np.any(d>d[:,k,None]+d[None,k,:]+tol) for k in range(n)): raise ValueError('desigualdade triangular')
    if s.shape!=(m,) or not np.isfinite(s).all() or np.any(s<=0) or not np.isfinite(L) or L<0 or not np.isfinite(tol) or tol<=0: raise ValueError('orçamento inválido')
    def constraint(M,b):
        if M is None and b is None: return np.empty((0,m)),np.empty(0)
        M,b=np.asarray(M,float),np.asarray(b,float)
        if M.ndim!=2 or M.shape[1]!=m or b.shape!=(M.shape[0],) or not np.isfinite(M).all() or not np.isfinite(b).all(): raise ValueError('restrições inválidas')
        return M,b
    U,u=constraint(C_ub,b_ub); Q,q=constraint(C_eq,b_eq)
    if np.any(g@U.T>u+tol) or np.any(abs(g@Q.T-q)>tol): raise ValueError('alvo fora de C')
    # Trabalhe em unidades adimensionais; não permita overflow silencioso.
    with np.errstate(over='ignore', invalid='ignore', divide='ignore'):
        z=g/s; U_scaled=U*s; Q_scaled=Q*s; budget=L*d
    if not all(np.isfinite(v).all() for v in (z,U_scaled,Q_scaled,budget)):
        raise ValueError('normalização não representável em float64')
    def normalized_rows(M,b):
        # Escalonamento por linha; preserva o poliedro em aritmética exata.
        r=np.maximum(np.max(abs(M),axis=1),abs(b))
        r=np.where(r==0,1,r)
        return M/r[:,None], b/r
    U_scaled,u_scaled=normalized_rows(U_scaled,u)
    Q_scaled,q_scaled=normalized_rows(Q_scaled,q)
    if np.any(z@U_scaled.T>u_scaled+tol) or np.any(abs(z@Q_scaled.T-q_scaled)>tol): raise ValueError('alvo fora de C após normalização')
    rows=[]; rhs=[]; eq=[]; erhs=[]; size=n*m+1
    def row(): return np.zeros(size)
    for i in range(n):
        for k in range(m):
            for sign in (-1,1):
                a=row(); a[i*m+k]=sign; a[-1]=-1; rows.append(a); rhs.append(sign*z[i,k])
        for j in range(i):
            for k in range(m):
                for sign in (-1,1):
                    a=row(); a[i*m+k]=sign; a[j*m+k]=-sign; rows.append(a); rhs.append(budget[i,j])
        for v,b in zip(U_scaled,u_scaled):
            a=row(); a[i*m:(i+1)*m]=v; rows.append(a); rhs.append(b)
        for v,b in zip(Q_scaled,q_scaled):
            a=row(); a[i*m:(i+1)*m]=v; eq.append(a); erhs.append(b)
    c=row(); c[-1]=1
    res=linprog(c,A_ub=rows,b_ub=rhs,A_eq=eq or None,b_eq=erhs or None,bounds=[(None,None)]*(n*m)+[(0,None)],method='highs')
    if not res.success: raise RuntimeError(res.message)
    violation=max(0.,float(np.max(np.asarray(rows)@res.x-rhs)),float(np.max(abs(np.asarray(eq)@res.x-erhs))) if eq else 0.)
    a=res.x[:-1].reshape(n,m)*s
    if not np.isfinite(a).all(): raise RuntimeError('solução não representável')
    b=a/s
    violation=max(violation,float(np.max(abs(b-z)-res.fun)),
                  max(float(np.max(abs(b[i]-b[j])-budget[i,j])) for i in range(n) for j in range(n)),
                  float(np.max(b@U_scaled.T-u_scaled)) if len(U) else 0.,
                  float(np.max(abs(b@Q_scaled.T-q_scaled))) if len(Q) else 0.)
    if not np.isfinite(violation) or violation>tol: raise RuntimeError('solução numérica excede tolerância normalizada')
    # Validação independente nas unidades originais. Falha fechada: não devolve
    # solução inviável mesmo quando HiGHS descarta coeficientes muito pequenos.
    with np.errstate(over='ignore', invalid='ignore'):
        raw_ub=a@U.T-u
        raw_eq=a@Q.T-q
    if not np.isfinite(raw_ub).all() or not np.isfinite(raw_eq).all():
        raise RuntimeError('resíduo original não representável')
    raw_violation=max(0., float(np.max(raw_ub)) if len(U) else 0.,
                      float(np.max(abs(raw_eq))) if len(Q) else 0.)
    if raw_violation>tol:
        raise RuntimeError('solução numérica viola restrições nas unidades originais')
    return {'error':float(res.fun),'values':a.tolist(),'max_constraint_residual':violation,'max_original_polyhedral_residual':raw_violation,'tolerance':tol,'scope':'finite numeric LP; no global extension certificate'}
