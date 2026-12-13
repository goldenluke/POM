"""EMAR-SB: demonstrador independente finito. Python 3.10+; biblioteca padrão.
Não é um monitor de sistema operacional nem um validador clínico.
Execute: python EMAR_SB_validacao.py
"""
from dataclasses import dataclass, replace
from fractions import Fraction as F
from itertools import product
from math import isclose, sqrt, exp
import json, random, unittest, sys, hashlib
from dataclasses import fields
from collections import Counter, deque
from collections.abc import Mapping

@dataclass(frozen=True)
class Event:
    uid: str
    domain: str
    tau: F
    acquired: F | None
    available: F
    version: int
    status: str
    value: F | None
    unit: str

UNITS = {'D1':'bpm','D2':'u','D3':'count','D4':'u'}

def rational(x): return type(x) in (int,F)
def clock(x): return rational(x) and x>=0

def snapshot(log, cutoff):
    # O serviço recebe o log; o cliente recebe apenas o snapshot.
    if not clock(cutoff): raise ValueError('corte inválido')
    rows=tuple(log)
    if any(not isinstance(e,Event) or not clock(e.available) for e in rows):
        raise ValueError('disponibilidade inválida')
    return tuple(e for e in rows if e.available <= cutoff)

def materialize(rows, t, cutoff):
    latest, seen = {}, {}
    # O caso-base usa relógios e valores racionais finitos.
    if not rational(t) or not rational(cutoff) or min(t,cutoff)<0:
        raise ValueError("corte inválido")
    for e in rows:
        if (not isinstance(e,Event) or type(e.uid) is not str or not e.uid
            or type(e.domain) is not str or e.domain not in UNITS
            or type(e.version) is not int or type(e.status) is not str
            or not rational(e.tau) or not rational(e.available)
            or min(e.tau,e.available)<0
            or (e.acquired is not None and (not rational(e.acquired) or e.acquired<0))
            or (e.value is not None and not rational(e.value))):
            raise ValueError('registro mal tipado')
        if e.available > cutoff:
            raise ValueError('snapshot contém futuro')
        key = (e.domain, e.uid)
        vk = (*key, e.version)
        if e.version < 1 or type(e.unit) is not str or e.unit != UNITS.get(e.domain):
            raise ValueError('tipo/unidade/versão')
        if e.status not in ('realizado','corrigido','cancelado','agendado'):
            raise ValueError('estado desconhecido')
        if e.status in ('realizado','corrigido') and (
            e.acquired is None or not e.tau <= e.acquired <= e.available
            or e.value is None):
            raise ValueError('relógios ou valor inválidos')
        # Canonicaliza todos os racionais do histórico, não a identidade tipada do log.
        e = replace(e, tau=F(e.tau), acquired=None if e.acquired is None else F(e.acquired),
                    available=F(e.available), value=None if e.value is None else F(e.value))
        if vk in seen and canonical(seen[vk]) != canonical(e):
            raise ValueError('versão conflitante')
        seen[vk] = e
        if key not in latest or latest[key].version < e.version:
            latest[key] = e
    # Contrato específico: versões lineares; datas corrigíveis; seleção antes do filtro.
    return tuple(sorted((e for e in latest.values() if e.tau <= t and
                         e.status in ('realizado','corrigido','cancelado')),
                        key=lambda e:(e.domain,e.tau,e.uid,e.version)))

def extract_valid_measurements(hist):
    return tuple(e for e in hist if e.status in ('realizado','corrigido'))

def encode(rows, t, cutoff, domains=('D1','D2','D3'), refs=None):
    domains=tuple(domains)
    if any(type(d) is not str or d not in UNITS for d in domains):
        raise ValueError('domínio desconhecido')
    if len(set(domains)) != len(domains):
        raise ValueError('domínio duplicado')
    hist = extract_valid_measurements(materialize(rows,t,cutoff))
    refs = {} if refs is None else refs
    if not isinstance(refs,Mapping): raise ValueError('referências mal tipadas')
    # Toda referência fornecida pertence à configuração, mesmo se inativa.
    for d,ref in refs.items():
        if type(d) is not str or d not in UNITS:
            raise ValueError('referência para domínio desconhecido')
        if (not isinstance(ref,(tuple,list)) or len(ref)!=2 or
            not all(rational(a) for a in ref) or ref[1]<=0):
            raise ValueError('referência inválida')
    out=[]
    for d in domains:
        mu,s = refs.get(d,(F(0),F(1)))
        if type(mu) not in (int,F) or type(s) not in (int,F) or s <= 0:
            raise ValueError('referência inválida')
        es=[e for e in hist if e.domain==d]
        e=max(es,key=lambda e:(e.tau,e.uid,e.version)) if es else None
        out.append((1,(F(e.value)-F(mu))/F(s)) if e else (0,F(0)))
    return tuple(out)

@dataclass(frozen=True)
class Node:
    name: str
    created: F | int
    available: F | int
    parents: tuple = ()
    source: bool = False
    # Each read: (parent name, actual read time, authorization: True/False/None)
    reads: tuple = ()
    # Source in execution means actual ingress; a catalog entry is not ingress.
    catalog_only: bool = False
    # Intervalo de atividade, opcional no modo legado; obrigatório no modo estrito.
    started: F | int | None = None
    finished: F | int | None = None
    physical_available: F | int | None = None  # None: relógio físico não documentado


def audit_report(nodes, cutoff, delivery, complete=None, *, output=None,
                 execution_deadline=None, delivered_at=None, completed_at=None,
                 require_receipt=False, require_activity_intervals=False):
    """Separate evidence validity and operational verdict. Authenticated trace,
    declared scope and coverage remain external assumptions. No OS monitoring.
    Invalid evidence blocks inference about the whole execution. A well-typed
    local denial/future source remains a witness when coverage is incomplete.
    """
    invalid=[]; gaps=[]; violations=[]; by={}; catalog=set(); names=set()
    def report():
        evidence='invalid' if invalid else 'incomplete' if gaps else 'valid'
        operational=('inconclusive' if invalid else 'violated' if violations else
                     'inconclusive' if gaps else 'pass')
        return dict(evidence=evidence, operational=operational,
                    invalid=invalid, gaps=gaps, violations=violations)
    if not clock(cutoff) or not clock(delivery) or cutoff>delivery:
        invalid.append('cortes inválidos'); return report()
    if (execution_deadline is not None and (not clock(execution_deadline) or execution_deadline<cutoff)) or type(require_receipt) is not bool or type(require_activity_intervals) is not bool:
        invalid.append('política de prazo inválida'); return report()
    for stamp in (delivered_at,completed_at):
        if stamp is not None and not clock(stamp):
            invalid.append('relógio de recibo inválido'); return report()
    if require_receipt and delivered_at is None: gaps.append('recibo de entrega ausente')
    if execution_deadline is not None and completed_at is None: gaps.append('recibo de término ausente')
    if delivered_at is not None and delivered_at>delivery: violations.append('entrega física tardia')
    if execution_deadline is not None and completed_at is not None and completed_at>execution_deadline:
        violations.append('término global tardio')
    if complete is not None and type(complete) is not bool:
        invalid.append('tipo de cobertura inválido')
    if complete is not True: gaps.append('cobertura não demonstrada')
    try: nodes=tuple(nodes)
    except TypeError:
        invalid.append('rastro não iterável'); return report()
    if not nodes: gaps.append('rastro vazio')
    if type(output) is not str or not output: gaps.append('saída não identificada')
    for n in nodes:
        if (not isinstance(n,Node) or type(n.name) is not str or not n.name or
            not clock(n.created) or not clock(n.available) or type(n.source) is not bool or type(n.catalog_only) is not bool or
            type(n.parents) is not tuple or type(n.reads) is not tuple or
            any(type(p) is not str or not p for p in n.parents)):
            invalid.append('nó mal tipado'); continue
        if n.name in names: invalid.append('identificador duplicado'); continue
        names.add(n.name)
        if n.created>n.available: invalid.append('criação posterior à disponibilidade')
        if n.physical_available is not None and (not clock(n.physical_available) or not n.created<=n.physical_available<=n.available):
            invalid.append('disponibilidade física incompatível')
        if n.catalog_only:
            if not n.source or n.parents or n.reads or n.started is not None or n.finished is not None:
                invalid.append('entrada de catálogo com atividade de execução')
            catalog.add(n.name)
            continue
        by[n.name]=n
        if n.started is None and n.finished is None:
            if require_activity_intervals and not n.source: gaps.append('intervalo de atividade ausente')
        elif not clock(n.started) or not clock(n.finished) or not n.started<=n.created<=n.finished:
            invalid.append('intervalo de atividade inválido')
        elif completed_at is not None and n.finished>completed_at:
            invalid.append('término global anterior ao término da atividade')
        if n.source and n.available>cutoff: violations.append('fonte futura')
        if n.source and (n.parents or n.reads): invalid.append('fonte com predecessores')
        if not n.source and not n.parents: gaps.append('origem não declarada')
        good=[]
        for rr in n.reads:
            if (type(rr) is not tuple or len(rr)!=3 or type(rr[0]) is not str or
                not rr[0] or not clock(rr[1]) or (rr[2] is not None and type(rr[2]) is not bool)):
                invalid.append('leitura mal tipada'); continue
            good.append(rr[0]); p,r,ok=rr
            if ok is False: violations.append('sem autorização')
            elif ok is None: gaps.append('autorização desconhecida')
            if r>n.created: invalid.append('leitura posterior à criação')
            if clock(n.started) and clock(n.finished) and not n.started<=r<=n.finished:
                invalid.append('leitura fora do intervalo de atividade')
        if Counter(n.parents)!=Counter(good): gaps.append('leituras e dependências divergentes')
    if type(output) is str and output in catalog:
        invalid.append('saída identificada como catálogo')
    if type(output) is str and output in by:
        if by[output].source: gaps.append('saída é fonte')
        if by[output].available>delivery: violations.append('saída disponível após prazo')
        if delivered_at is not None:
            o=by[output]
            if delivered_at<o.created or (clock(o.physical_available) and delivered_at<o.physical_available):
                invalid.append('recibo fisicamente impossível')
            elif delivered_at<o.available:
                violations.append('entrega anterior à liberação legítima')
    else: gaps.append('saída ausente')
    if completed_at is not None and any(n.created>completed_at for n in by.values()):
        invalid.append('término anterior à criação de nó executado')
    # Kahn iterativo na união das arestas declaradas e leituras bem tipadas.
    # Multiplicidades são checadas separadamente por Counter.
    indegree={v:0 for v in by}; children={v:[] for v in by}
    for n in by.values():
        deps=set(n.parents)
        for p in n.parents:
            if p in catalog: invalid.append('dependência de nó apenas catalogado'); continue
            if p not in by: gaps.append('predecessor ausente'); continue
            if by[p].created>n.created: invalid.append('ordem física de derivação')
            if by[p].available>n.available: violations.append('liberação derivada anterior à fonte')
            indegree[n.name]+=1; children[p].append(n.name)
        for rr in n.reads:
            if (type(rr) is not tuple or len(rr)!=3 or type(rr[0]) is not str or
                not rr[0] or not clock(rr[1]) or (rr[2] is not None and type(rr[2]) is not bool)): continue
            p,r,_=rr
            if p in catalog: invalid.append('leitura de nó apenas catalogado'); continue
            if p not in by: gaps.append('leitura sem origem'); continue
            parent=by[p]
            if r<parent.created or (clock(parent.physical_available) and r<parent.physical_available):
                invalid.append('leitura fisicamente impossível')
            elif r<parent.available:
                # Uma leitura declarada autenticamente é evidência de acesso,
                # não de legitimidade; o relógio físico ausente não o contradiz.
                violations.append('leitura antes da liberação legítima')
            if p not in deps:
                deps.add(p); indegree[n.name]+=1; children[p].append(n.name)
    queue=deque(v for v,d in indegree.items() if d==0); visited=0
    while queue:
        v=queue.popleft(); visited+=1
        for u in children[v]:
            indegree[u]-=1
            if indegree[u]==0: queue.append(u)
    if visited!=len(by): invalid.append('ciclo')
    return report()


def audit(nodes, cutoff, delivery, complete=None, *, output=None):
    """Legacy combined CONTRACT status; not a standalone operational verdict."""
    r=audit_report(nodes,cutoff,delivery,complete,output=output)
    return 'violated' if r['evidence']=='invalid' else r['operational']


def recovery_inputs(xs,gs,L):
    xs,gs=tuple(xs),tuple(gs)
    if (not xs or len(xs)!=len(gs) or not rational(L) or L<0 or
        not all(rational(a) for a in xs+gs)):
        raise ValueError('problema minimax fora do domínio racional')
    return tuple(map(F,xs)),tuple(map(F,gs)),F(L)


def emin(xs,gs,L):
    xs,gs,L=recovery_inputs(xs,gs,L)
    return max(abs(a-b)-L*abs(x-y) for (x,a),(y,b) in
               product(zip(xs,gs),repeat=2))/2


def emin_sorted(xs,gs,L):
    """Exact scalar-coordinate minimax in O(N log N) comparisons."""
    xs,gs,L=recovery_inputs(xs,gs,L)
    pairs=sorted(zip(xs,gs))
    min_minus=max_plus=None
    best=F(0)
    for x,g in pairs:
        minus,plus=g-L*x,g+L*x
        if min_minus is not None:
            best=max(best,minus-min_minus,max_plus-plus)
        min_minus=minus if min_minus is None else min(minus,min_minus)
        max_plus=plus if max_plus is None else max(plus,max_plus)
    return best/2


def decoder(xs,gs,L,x):
    xs,gs,L=recovery_inputs(xs,gs,L)
    if not rational(x): raise ValueError('coordenada inválida')
    e=emin_sorted(xs,gs,L)
    return max(g-e-L*abs(F(x)-y) for y,g in zip(xs,gs))

LOG=(Event('u1','D1',F(1),F(1),F('1.1'),1,'realizado',F(70),'bpm'),
     Event('u2','D2',F(1),F('1.5'),F(3),1,'realizado',F('2.1'),'u'),
     Event('u2','D2',F(1),F('1.5'),F(4),2,'corrigido',F('2.4'),'u'),
     Event('u3','D3',F('1.2'),F('1.2'),F('1.2'),1,'realizado',F(4200),'count'))
BASE=(Node('snapshot',1,1,source=True),Node('output',2,2,('snapshot',),False,(('snapshot',2,True),)))
FUTURE=Node('future',3,3,source=True)
def audit_fixture(nodes, cutoff, delivery, complete=None):
    return audit(nodes, cutoff, delivery, complete, output='output')

class Tests(unittest.TestCase):
    def test_cut2(self):self.assertEqual(encode(snapshot(LOG,2),2,2),((1,70),(0,0),(1,4200)))
    def test_cut3(self):self.assertEqual(encode(snapshot(LOG,3),3,3)[1],(1,F('2.1')))
    def test_cut4(self):self.assertEqual(encode(snapshot(LOG,4),4,4)[1],(1,F('2.4')))
    def test_future_invariance(self):self.assertEqual(encode(snapshot(LOG,2),2,2),encode(snapshot(LOG[:2]+LOG[3:],2),2,2))
    def test_cancel(self):
        e=replace(LOG[2],version=3,available=F(5),status='cancelado',value=None)
        self.assertEqual(encode(snapshot(LOG+(e,),5),5,5)[1],(0,0))
    def test_zero(self):
        e=replace(LOG[2],version=3,available=F(5),value=F(0))
        self.assertEqual(encode(snapshot(LOG+(e,),5),5,5)[1],(1,0))
    def test_conflict(self):
        with self.assertRaises(ValueError):materialize(LOG+(replace(LOG[2],value=F(9)),),4,4)
    def test_duplicate_identical(self):self.assertEqual(materialize(LOG+(LOG[2],),4,4),materialize(LOG,4,4))
    def test_permutation(self):self.assertEqual(materialize(LOG[::-1],4,4),materialize(LOG,4,4))
    def test_revised_reference(self):
        e=replace(LOG[2],version=3,tau=F(5),acquired=F(5),available=F(5))
        self.assertEqual(encode(LOG+(e,),4,5)[1],(0,0))
    def test_invalid_unit(self):
        with self.assertRaises(ValueError):materialize((replace(LOG[0],unit='Hz'),),2,2)
    def test_invalid_times(self):
        with self.assertRaises(ValueError):materialize((replace(LOG[0],acquired=F(2)),),2,2)
    def test_snapshot_violation(self):
        with self.assertRaises(ValueError):materialize(LOG,2,2)
    def test_scale(self):
        with self.assertRaises(ValueError):encode(snapshot(LOG,2),2,2,refs={'D1':(0,0)})
    def test_affine(self):
        z=encode(LOG,4,4,refs={'D2':(F(2),F('0.5'))})[1][1]
        self.assertEqual(F('0.5')*z+2-1,F('1.4'))
    def test_extension(self):self.assertEqual(encode(LOG,4,4,('D1','D2','D3','D4'))[:3],encode(LOG,4,4))
    def test_normalization(self):self.assertEqual((70-60,70-F(160,2)),(10,-10))
    def test_normalized_collision(self):self.assertEqual(tuple(x/F(2) for x in (4,8,20)),(2,4,10))
    def test_norm_defect(self):self.assertTrue(isclose(sqrt(20)*(1-1/sqrt(120)),4.0638876645357165))
    def test_minimax(self):self.assertEqual([emin([F(0),F('0.1'),F(1)],[0,4,5],L) for L in (0,10,40)],[F(5,2),F(3,2),0])
    def test_envelopes(self):
        rng=random.Random(623)
        for _ in range(100):
            xs=[F(rng.randrange(5),4) for _ in range(6)]; gs=[F(rng.randrange(-9,10)) for _ in xs]; L=F(rng.randrange(9)); e=emin(xs,gs,L)
            aa=[decoder(xs,gs,L,x) for x in xs]
            self.assertEqual(max(abs(a-g) for a,g in zip(aa,gs)),e)
            for i,j in product(range(len(xs)),repeat=2):self.assertLessEqual(abs(aa[i]-aa[j]),L*abs(xs[i]-xs[j]))
    def test_zero_fiber(self):self.assertEqual(emin([F(10),F(10)],[F(2),F(8)],100),3)
    def test_near_pair(self):self.assertEqual(emin([F(0),F(1,10**6)],[0,1],10),F(99999,200000))
    def test_coverage_bound(self):
        xs=[F(i,100) for i in range(101)]; gs=[x*x for x in xs]; q=xs[::10]; L=F(1)
        exact=emin(xs,gs,L); lower=emin(q,[x*x for x in q],L)
        self.assertLessEqual(lower,exact);self.assertLessEqual(exact,lower+F(3,20))
    def test_vector_counterexample(self):self.assertGreater(2/sqrt(3),1)
    def test_time_instability(self):self.assertEqual(F(40)/F(1,10**6),40_000_000)
    def test_contraction(self):self.assertTrue(isclose(10+exp(-2)*(30-10),12.706705664732254))
    def test_valid_trace(self):self.assertEqual(audit_fixture(BASE,2,2,True),'pass')
    def test_unknown_coverage(self):self.assertEqual(audit_fixture(BASE,2,2,None),'inconclusive')
    def test_ingested_future_disconnected(self):self.assertEqual(audit_fixture(BASE+(FUTURE,),2,4,True),'violated')
    def test_unauthorized(self):self.assertEqual(audit_fixture((BASE[0],replace(BASE[1],reads=(('snapshot',2,False),))),2,2,True),'violated')
    def test_unknown_authorization(self):self.assertEqual(audit_fixture((BASE[0],replace(BASE[1],reads=(('snapshot',2,None),))),2,2,True),'inconclusive')
    def test_missing_parent(self):self.assertEqual(audit_fixture((BASE[1],),2,2,True),'inconclusive')
    def test_cycle(self):self.assertEqual(audit_fixture((Node('a',1,1,('b',),False,(('b',1,True),)),Node('b',1,1,('a',),False,(('a',1,True),))),2,2,True),'violated')
    def test_late_output(self):self.assertEqual(audit_fixture((BASE[0],replace(BASE[1],created=4,available=4,reads=(('snapshot',3,True),))),2,4,True),'pass')
    def test_invalid_read(self):self.assertEqual(audit_fixture((BASE[0],replace(BASE[1],reads=(('snapshot',0,True),))),2,2,True),'violated')
    def test_empty_trace(self):self.assertEqual(audit_fixture((),2,2,True),'inconclusive')
    def test_conflict_visible_even_if_incomplete(self):self.assertEqual(audit_fixture(BASE+(FUTURE,),2,4,None),'violated')
    def test_tv_bound(self):
        # Q0=(.8,.2), Q1=(.3,.7), targets 0 and 2; test finite estimators
        for a,b in product(range(3),repeat=2):
            r0=F(4,5)*a+F(1,5)*b;r1=F(3,10)*abs(a-2)+F(7,10)*abs(b-2)
            self.assertGreaterEqual(max(r0,r1),F(1,2))


    def test_missing_parent_unauthorized(self):
        n=replace(BASE[1],reads=(('snapshot',2,False),))
        self.assertEqual(audit_fixture((n,),2,2,True),'violated')
    def test_authorization_bad_type(self):
        n=replace(BASE[1],reads=(('snapshot',2,'denied'),))
        self.assertEqual(audit_fixture((BASE[0],n),2,2,True),'violated')
    def test_authorization_numeric(self):
        n=replace(BASE[1],reads=(('snapshot',2,1),))
        self.assertEqual(audit_fixture((BASE[0],n),2,2,True),'violated')
    def test_unknown_domain(self):
        with self.assertRaises(ValueError):encode(snapshot(LOG,2),2,2,('UNKNOWN',))
    def test_duplicate_domain(self):
        with self.assertRaises(ValueError):encode(snapshot(LOG,2),2,2,('D1','D1'))
    def test_missing_output_id(self):self.assertEqual(audit(BASE,2,2,True),'inconclusive')
    def test_missing_output_node(self):self.assertEqual(audit_fixture((BASE[0],),2,2,True),'inconclusive')
    def test_source_as_output(self):self.assertEqual(audit((BASE[0],),2,2,True,output='snapshot'),'inconclusive')
    def test_cancel_preserved(self):
        e=replace(LOG[2],version=3,available=F(5),status='cancelado',value=None)
        h=materialize(LOG+(e,),5,5)
        self.assertIn(e,h);self.assertNotIn(e,extract_valid_measurements(h))
    def test_boolean_version(self):
        with self.assertRaises(ValueError):materialize((replace(LOG[0],version=True),),2,2)
    def test_future_read_missing_origin(self):
        n=replace(BASE[1],reads=(('snapshot',3,True),))
        self.assertEqual(audit_fixture((n,),2,3,True),'violated')
    def test_unknown_reference_domain(self):
        with self.assertRaises(ValueError):encode(snapshot(LOG,2),2,2,refs={'UNKNOWN':(0,1)})

    def test_negative_clock(self):
        n=replace(BASE[0],created=-2,available=-1)
        self.assertEqual(audit_report((n,BASE[1]),2,2,True,output='output')['evidence'],'invalid')
    def test_deep_dag(self):
        chain=[Node('n0',0,0,source=True)]
        for i in range(1,2000):
            p=f'n{i-1}'; chain.append(Node(f'n{i}',i,i,(p,),False,((p,i,True),)))
        self.assertEqual(audit(reversed(chain),1999,1999,True,output='n1999'),'pass')
    def test_exact_integer(self):
        m=2**53+1
        self.assertEqual(encode((replace(LOG[0],value=m),),2,2,refs={'D1':(0,1)})[0],(1,F(m)))
    def test_negative_lipschitz(self):
        with self.assertRaises(ValueError):emin([0,1],[0,1],-1)
    def test_mismatched_lengths(self):
        with self.assertRaises(ValueError):emin([0,1],[0],1)
    def test_inactive_reference(self):
        with self.assertRaises(ValueError):encode(snapshot(LOG,2),2,2,refs={'D4':(0,0)})
    def test_empty_recovery(self):
        with self.assertRaises(ValueError):emin([],[],0)
    def test_exact_minimax_integer(self):
        self.assertEqual(emin([0,0],[0,2**53+1],0),F(2**53+1,2))
    def test_evidence_not_access(self):
        n=replace(BASE[1],reads=(('snapshot',2,'denied'),))
        r=audit_report((BASE[0],n),2,2,True,output='output')
        self.assertEqual((r['evidence'],r['operational']),('invalid','inconclusive'))
    def test_denial_with_gap(self):
        n=replace(BASE[1],reads=(('snapshot',2,False),))
        r=audit_report((n,),2,2,False,output='output')
        self.assertEqual((r['evidence'],r['operational']),('incomplete','violated'))
    def test_boolean_clock(self):
        self.assertEqual(audit_report(BASE,True,2,True,output='output')['evidence'],'invalid')
    def test_malformed_read(self):
        n=replace(BASE[1],reads=(('snapshot',),))
        self.assertEqual(audit_report((BASE[0],n),2,2,True,output='output')['evidence'],'invalid')
    def test_untyped_coverage(self):
        self.assertEqual(audit_report(BASE,2,2,1,output='output')['evidence'],'invalid')
    def test_benchmark_contracts(self):
        b=benchmark()
        self.assertEqual(sum(sum(v['emar'].values()) for v in b.values()),480)
        self.assertEqual(b['target_collapse']['emar']['violated'],40)
        self.assertEqual(b['conservative_extension']['emar']['pass'],40)

    def test_catalog_future_not_ingested(self):
        r=audit_report(BASE+(replace(FUTURE,catalog_only=True),),2,2,True,output='output')
        self.assertEqual((r['evidence'],r['operational']),('valid','pass'))
    def test_catalog_read_conflict(self):
        n=replace(BASE[1],parents=('future',),reads=(('future',4,True),),created=4,available=4)
        r=audit_report((replace(FUTURE,catalog_only=True),n),2,4,True,output='output')
        self.assertEqual((r['evidence'],r['operational']),('invalid','inconclusive'))
    def test_catalog_activity_invalid(self):
        r=audit_report(BASE+(replace(FUTURE,catalog_only=True,source=False),),2,4,True,output='output')
        self.assertEqual(r['evidence'],'invalid')
    def test_catalog_role_bad_type(self):
        r=audit_report(BASE+(replace(FUTURE,catalog_only=1),),2,4,True,output='output')
        self.assertEqual(r['evidence'],'invalid')
    def test_sorted_exact(self):
        rng=random.Random(41021)
        for _ in range(250):
            xs=[F(rng.randint(-20,20),rng.randint(1,7)) for i in range(rng.randint(1,15))]
            gs=[F(rng.randint(-50,50),rng.randint(1,7)) for x in xs]
            L=F(rng.randint(0,20),rng.randint(1,7))
            self.assertEqual(emin_sorted(xs,gs,L),emin(xs,gs,L))
    def test_sorted_large_collision(self):
        self.assertEqual(emin_sorted([0,0],[0,2**53+1],0),F(2**53+1,2))
    def test_sorted_invalid(self):
        with self.assertRaises(ValueError): emin_sorted([1],[1],-1)
    def test_axes_counts(self):
        b=benchmark(detailed=True)
        self.assertEqual(sum(v['operational']['violated'] for v in b.values()),120)
        self.assertEqual(sum(v['evidence']['incomplete'] for v in b.values()),40)
        self.assertEqual(sum(v['recovery']['violated'] for v in b.values()),40)
        self.assertEqual(sum(v['transport']['violated'] for v in b.values()),40)
    def test_mixed_faults_axes(self):
        s=make_scenario('target_collapse',random.Random(9))
        s=replace(s,trace=(BASE[0],replace(BASE[1],reads=(('snapshot',2,'denied'),))))
        r=classify_details(s)
        self.assertEqual((r['evidence'],r['operational'],r['recovery'],r['emar']),('invalid','inconclusive','violated','violated'))
    def test_real_encoder_conservation(self):
        rng=random.Random(44)
        for _ in range(30):
            h=LOG+(Event('u4','D4',1,1,2,1,'realizado',rng.randint(-9,9),'u'),)
            ref={'D2':(F(2),F(1,2)),'D4':(0,1)}
            self.assertEqual(encode(h,4,4,('D1','D2','D3','D4'),ref)[:3],encode(h,4,4,refs=ref))


@dataclass(frozen=True)
class Scenario:
    rows: tuple
    trace: tuple
    complete: bool | None
    xs: tuple
    gs: tuple
    # Each pair: transported new coordinates, expected old coordinates.
    transports: tuple
    cutoff: int=2
    delivery: int=4
    output: str='output'


def make_scenario(kind,rng):
    """Ground-truth label stays in the generator/evaluator, never in detector."""
    v=F(rng.randrange(1,100)); w=F(rng.randrange(-100,101)); rows=snapshot(LOG,2)
    trace=BASE; complete=True
    # Two synthetic histories with scalar target and representation.
    # Default representation is identity on this target; transport pr1.
    gs=(w,w+v); xs=gs
    old=(w,w+v); expanded=old+(v,); transported=expanded[:2]
    if kind=='future_input':
        rows=rows+(replace(LOG[1],value=v),)
        trace=trace+(Node('late_observation',3,3,source=True),)
    if kind=='future_training':
        trace=trace+(Node('training_data',3,3,source=True),
                     Node('fit',3,3,('training_data',),False,(('training_data',3,True),)))
        trace=(trace[0],Node('output',4,4,('snapshot','fit'),False,(('snapshot',3,True),('fit',4,True))))+trace[2:]
    if kind=='redundant_read':
        trace=trace+(Node('late_probe',3,3,source=True),
                     Node('unused',4,4,('late_probe',),False,(('late_probe',4,True),)))
    if kind=='hidden_read':complete=None  # fixture with known gap, not automatic detection
    if kind=='unit_mismatch':rows=tuple(replace(e,unit='Hz') if e.domain=='D1' else e for e in rows)
    if kind=='version_conflict':rows=rows+(replace(rows[0],value=rows[0].value+v),)
    if kind=='target_collapse':xs=(w,w) # constant encoder on the two histories
    if kind=='schema_defect':transported=tuple(a+v for a in expanded[:2])
    if kind=='benign_duplicate':rows=rows+(rows[0],)
    if kind=='conservative_extension':transported=expanded[:2]
    if kind=='recoverable_target':xs=tuple(a+v for a in gs) # shift, 1-Lipschitz decoder
    return Scenario(rows,trace,complete,xs,gs,((transported,old),))


def classify_details(s):
    """Legacy synthetic fixture assessment, NOT a bound execution certificate.
    Malformed individual contracts cannot suppress independent diagnostics.
    For replay-bound certificates use EMAR_SB_certificacao.certify.
    """
    diagnostics={}
    def run(key,fn):
        try: return 'violated' if fn() else 'pass'
        except (ValueError,TypeError,AttributeError,KeyError,IndexError,OverflowError) as exc:
            diagnostics[key]=type(exc).__name__+': '+str(exc)
            return 'violated'  # contract invalid, not an operational witness
    def check_snapshot():
        if not clock(s.cutoff) or not isinstance(s.rows,tuple) or any(not isinstance(e,Event) or not clock(e.available) for e in s.rows):
            raise ValueError('snapshot mal tipado')
        return any(e.available>s.cutoff for e in s.rows)
    snap=run('snapshot',check_snapshot)
    r=audit_report(s.trace,s.cutoff,s.delivery,s.complete,output=s.output)
    prov='violated' if r['evidence']=='invalid' else r['operational']
    typing=run('typing',lambda: (encode(s.rows,s.cutoff,s.cutoff),False)[1])
    recovery=run('recovery',lambda:emin_sorted(s.xs,s.gs,F(1))>0)
    def check_transport():
        if not isinstance(s.transports,tuple) or not s.transports: raise ValueError('sondas ausentes ou mal tipadas')
        mismatch=False
        for pair in s.transports:
            if not isinstance(pair,tuple) or len(pair)!=2: raise ValueError('sonda mal tipada')
            a,b=pair
            if not isinstance(a,tuple) or not isinstance(b,tuple) or not all(rational(x) for x in a+b): raise ValueError('coordenadas mal tipadas')
            mismatch |= (a!=b)
        return mismatch
    transport=run('transport',check_transport)
    pv='violated' if 'violated' in (snap,prov,typing) else prov
    emar='violated' if 'violated' in (pv,recovery,transport) else pv
    return dict(snapshot=snap,provenance=prov,validated=pv,emar=emar,
                evidence=r['evidence'],operational=r['operational'],
                typing=typing,recovery=recovery,transport=transport,
                diagnostics=diagnostics)


def classify(s):
    """Compatibility: aggregated contracts, not operational verdicts."""
    d=classify_details(s)
    return {k:d[k] for k in ('snapshot','provenance','validated','emar')}


def benchmark(detailed=False):
    kinds=['clean','future_input','future_training','redundant_read','hidden_read',
           'unit_mismatch','version_conflict','target_collapse','schema_defect',
           'benign_duplicate','conservative_extension','recoverable_target']
    rng=random.Random(20261209)
    methods=('snapshot','provenance','validated','emar')
    if detailed: methods+=('evidence','operational','typing','recovery','transport')
    results={k:{p:{s:0 for s in (('valid','incomplete','invalid') if p=='evidence' else ('pass','violated','inconclusive'))} for p in methods} for k in kinds}
    scenarios=[(k,make_scenario(k,rng)) for k in kinds for _ in range(40)]
    rng.shuffle(scenarios)
    for label,scenario in scenarios:
        for p,status in (classify_details(scenario) if detailed else classify(scenario)).items():
            if p in methods: results[label][p][status]+=1
    return results

# Finite, deterministic execution binding. Hashes are not signatures or coverage proofs.
def canonical(obj):
    """Version 3 + optional physical clock: disjoint type tags (Node activity interval), recursive field encoding, sorted keys.
    Reject unsupported types. Equality is typed, not Python's cross-type ==.
    """
    t=type(obj)
    if obj is None: return ['none']
    if t is bool: return ['bool',obj]
    if t is int: return ['int',str(obj)]
    if t is str: return ['str',obj]
    if t is F: return ['fraction',str(obj.numerator),str(obj.denominator)]
    if t in (Event,Node):
        return [t.__name__,[[f.name,canonical(getattr(obj,f.name))] for f in fields(obj) if not (t is Node and f.name=='physical_available' and obj.physical_available is None)]]
    if t is dict:
        if any(type(k) is not str for k in obj): raise ValueError('chave não textual')
        return ['dict',[[k,canonical(v)] for k,v in sorted(obj.items())]]
    if t is tuple: return ['tuple',[canonical(v) for v in obj]]
    raise ValueError('objeto não suportado para manifesto')

def digest(obj):
    return hashlib.sha256(json.dumps(canonical(obj),sort_keys=True,separators=(',',':'),ensure_ascii=False).encode()).hexdigest()

def bound_run(run_id, rows, t, cutoff, domains=('D1','D2','D3'), refs=None, *, transport_id='projection', encoder_id='latest', trace=None, coverage=None, delivery=None, completed=None, output='output', synthetic_trace=True):
    if type(run_id) is not str or not run_id: raise ValueError('identificador inválido')
    rows=tuple(rows); domains=tuple(domains); refs={} if refs is None else dict(refs)
    if not domains: raise ValueError('esquema vazio para alvo observado')
    # Normalize the admitted rational parameters before hashing.
    refs={k:tuple(v) for k,v in refs.items()}
    hist=materialize(rows,t,cutoff); out=encode(rows,t,cutoff,domains,refs)
    old_domains=domains[:-1] if len(domains)>1 else domains
    old=encode(rows,t,cutoff,old_domains,refs)
    if encoder_id == 'quantized_first':
        # Compressão determinística: bins de largura 10 na coordenada normalizada.
        def quantize(z):
            return ((z[0][0], F(10)*(z[0][1]//10) if z[0][0] else F(0)),)+z[1:]
        out,old=quantize(out),quantize(old)
    elif encoder_id != 'latest': raise ValueError('codificador desconhecido')
    transport=out[:len(old_domains)]
    # Registro finito de operadores, incluindo controle negativo reexecutável.
    if transport_id == "shift_first":
        transport=((transport[0][0],transport[0][1]+1),)+transport[1:]
    elif transport_id != "projection": raise ValueError("transporte desconhecido")
    # For an observed target, recover the selected first-domain raw value.
    d=domains[0]; selected=[e for e in extract_valid_measurements(hist) if e.domain==d]
    g=max(selected,key=lambda e:(e.tau,e.uid,e.version)).value if selected else None
    mu,scale=refs.get(d,(0,1)); decoded=out[0][1]*F(scale)+F(mu) if out[0][0] else None
    default_trace=(Node('snapshot',cutoff,cutoff,source=True),Node('config',cutoff,cutoff,source=True),
           Node('output',cutoff,cutoff,('snapshot','config'),False,(('snapshot',cutoff,True),('config',cutoff,True)),started=cutoff,finished=cutoff))
    # A evidência operacional é vinculada por digest, não inferida do replay.
    if trace is None:
        if synthetic_trace is not True: raise ValueError('rastro externo ausente')
        trace=default_trace
        coverage=True if coverage is None else coverage
        delivery=cutoff if delivery is None else delivery
        completed=cutoff if completed is None else completed
    else:
        trace=tuple(trace)
        synthetic_trace=False
    payload={'run_id':run_id,'rows':rows,'t':t,'cutoff':cutoff,'domains':domains,'refs':refs,
             'procedure':'EMAR-SB-procedure-1','serialization':'typed-v3','transport_id':transport_id,'encoder_id':encoder_id,'hist':hist,'out':out,'old':old,'transport':transport,
             'target':g,'decoded':decoded,'trace':trace,'delivery':delivery,'completed':completed,'coverage':coverage,'output':output,'synthetic_trace':synthetic_trace}
    return {'payload':payload,'sha256':digest(payload)}

def verify_bound(manifest, expected_digest):
    try:
        p=manifest['payload']
        if manifest['sha256']!=expected_digest or digest(p)!=expected_digest: return False
        replay=bound_run(p['run_id'],p['rows'],p['t'],p['cutoff'],p['domains'],p['refs'],transport_id=p['transport_id'],encoder_id=p['encoder_id'])
        # A referência confiável cobre todos os campos, inclusive o rastro declarado.
        # O replay compara apenas os campos computacionais, nunca recria evidência real.
        if set(manifest)!={'payload','sha256'} or set(p)!=set(replay['payload']): return False
        evidence_keys={'trace','delivery','completed','coverage','output','synthetic_trace'}
        if type(p['synthetic_trace']) is not bool or type(p['trace']) is not tuple: return False
        return all(canonical(p[k])==canonical(replay['payload'][k]) for k in p if k not in evidence_keys)
    except (ValueError,TypeError,KeyError,IndexError,AttributeError): return False

class RevisionTests(unittest.TestCase):
    def test_read_only_cycle(self):
        a=Node('a',1,1,(),False,(('b',1,True),)); b=Node('b',1,1,('a',),False,(('a',1,True),))
        r=audit_report((a,b),1,1,True,output='b'); self.assertIn('ciclo',r['invalid']); self.assertEqual(r['operational'],'inconclusive')
    def test_malformed_recovery_independent(self):
        s=replace(make_scenario('schema_defect',random.Random(1)),gs=())
        r=classify_details(s); self.assertIn('recovery',r['diagnostics']); self.assertEqual(r['transport'],'violated')
    def test_malformed_snapshot_independent(self):
        s=replace(make_scenario('target_collapse',random.Random(2)),rows=(None,))
        r=classify_details(s); self.assertIn('snapshot',r['diagnostics']); self.assertEqual(r['recovery'],'violated')
    def test_malformed_transport_independent(self):
        s=replace(make_scenario('target_collapse',random.Random(3)),transports=(None,))
        r=classify_details(s); self.assertIn('transport',r['diagnostics']); self.assertEqual(r['recovery'],'violated')
    def test_separate_deadlines(self):
        extra=Node('aux',5,5,('snapshot',),False,(('snapshot',5,True),))
        r=audit_report(BASE+(extra,),2,3,True,output='output',execution_deadline=6,delivered_at=3,completed_at=5,require_receipt=True)
        self.assertEqual(r['operational'],'pass')
        r=audit_report(BASE+(extra,),2,3,True,output='output',execution_deadline=4,delivered_at=3,completed_at=5,require_receipt=True)
        self.assertEqual(r['operational'],'violated')
    def test_late_receipt(self):
        r=audit_report(BASE,2,3,True,output='output',delivered_at=4,require_receipt=True); self.assertEqual(r['operational'],'violated')
    def test_missing_receipt(self):
        r=audit_report(BASE,2,3,True,output='output',require_receipt=True); self.assertEqual(r['operational'],'inconclusive')
    def test_missing_completion(self):
        r=audit_report(BASE,2,3,True,output='output',execution_deadline=4); self.assertEqual(r['operational'],'inconclusive')
    def test_impossible_receipt(self):
        r=audit_report(BASE,2,3,True,output='output',delivered_at=1); self.assertEqual(r['evidence'],'invalid')
    def test_bound_pipeline(self):
        for i in range(30):
            rows=snapshot(LOG,2)+(Event('new','D4',1,1,2,1,'realizado',i,'u'),)
            m=bound_run(str(i),rows,2,2,('D1','D2','D3','D4'),{'D1':(60,2)})
            self.assertTrue(verify_bound(m,m['sha256']))
    def test_bound_tamper(self):
        m=bound_run('id',snapshot(LOG,2),2,2); expected=m['sha256']; m['payload']['target']=999
        self.assertFalse(verify_bound(m,expected)); m['sha256']=digest(m['payload']); self.assertFalse(verify_bound(m,expected)); self.assertFalse(verify_bound(m,m['sha256']))
    def test_bound_cross_run(self):
        a=bound_run('a',snapshot(LOG,2),2,2); b=bound_run('b',snapshot(LOG,2),2,2)
        self.assertFalse(verify_bound(b,a['sha256']))

if __name__=='__main__':
    suite=unittest.TestSuite(unittest.defaultTestLoader.loadTestsFromTestCase(c) for c in (Tests,RevisionTests))
    result=unittest.TextTestRunner(verbosity=2).run(suite)
    print(json.dumps({'python':sys.version.split()[0],'tests':result.testsRun,
                      'failures':len(result.failures),'errors':len(result.errors),
                      'benchmark':benchmark(),'benchmark_axes':benchmark(detailed=True)},indent=2))
    sys.exit(not result.wasSuccessful())
