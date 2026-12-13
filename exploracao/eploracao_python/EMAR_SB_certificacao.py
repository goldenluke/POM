"""Certificados vinculados e extensão robusta: demonstrador finito, racional.
Não autentica captura real; referências confiáveis são hipótese externa.
"""
from EMAR_SB_validacao import F, Event, bound_run, verify_bound, canonical, digest, rational, recovery_inputs, emin_sorted, audit_report
from itertools import product
from dataclasses import replace
import unittest, json, random, sys


def robust_error(xs,gs,L,r):
    """Erro exato para bolas fechadas em R com distância absoluta."""
    xs,gs,L=recovery_inputs(xs,gs,L)
    if not rational(r) or r<0: raise ValueError('raio inválido')
    return max(abs(a-b)-L*max(0,abs(x-y)-2*r)
               for (x,a),(y,b) in product(zip(xs,gs),repeat=2))/2


def certify(manifests, expected, protocol, expected_protocol):
    """Replay obrigatório de todos os históricos de um domínio finito declarado.
    expected: mapa confiável id -> digest, incluindo exatamente as execuções.
    protocol: protocolo previamente fixado; digest de referência externo.
    Alvo: última medida válida do primeiro domínio; coordenada: valor normalizado.
    Política de ausência: inconclusivo (não se inventa alvo).
    """
    report={'binding':'inconclusive','recovery':'inconclusive','transport':'inconclusive',
            'operation':'inconclusive','evidence':'inconclusive','integrated':'inconclusive','scope':'finite declared cases; conditional on trusted references'}
    try:
        required={'domains','refs','t','cutoff','L','epsilon','radius','transport_id','transport_epsilon'}
        optional={'encoder_id','delivery_deadline','execution_deadline'}
        if type(protocol) is not dict or not required<=set(protocol)<=required|optional:
            raise ValueError('protocolo malformado')
        if digest(protocol)!=expected_protocol: raise ValueError('protocolo não vinculado')
        L,eps,r=(protocol[k] for k in ('L','epsilon','radius'))
        if not all(rational(v) and v>=0 for v in (L,eps,r,protocol['transport_epsilon'])): raise ValueError('orçamento inválido')
        if type(expected) is not dict or not expected: raise ValueError('referências ausentes')
        manifests=tuple(manifests); ids=[m['payload']['run_id'] for m in manifests]
        if len(set(ids))!=len(ids) or set(ids)!=set(expected): raise ValueError('conjunto incompleto ou duplicado')
        encoder_id=protocol.get('encoder_id','latest')
        delivery_deadline=protocol.get('delivery_deadline',protocol['cutoff'])
        execution_deadline=protocol.get('execution_deadline',protocol['cutoff'])
        if not all(rational(x) and x>=protocol['cutoff'] for x in (delivery_deadline,execution_deadline)): raise ValueError('prazo inválido')
        ps=[]
        for m in manifests:
            p=m['payload']
            if not verify_bound(m,expected[p['run_id']]): raise ValueError('replay ou digest divergente')
            if any(canonical(p[k])!=canonical(protocol[k]) for k in ('domains','refs','t','cutoff','transport_id')):
                raise ValueError('execução fora do protocolo')
            if p['encoder_id']!=encoder_id: raise ValueError('codificador fora do protocolo')
            ps.append(p)
        report['binding']='pass'
        # Avalia contratos independentes somente depois do replay.
        traces=[audit_report(p['trace'],p['cutoff'],delivery_deadline,p['coverage'],output=p['output'],execution_deadline=execution_deadline,delivered_at=p['delivery'],completed_at=p['completed'],require_receipt=True,require_activity_intervals=True) for p in ps]
        report['evidence']='invalid' if any(x['evidence']=='invalid' for x in traces) else 'incomplete' if any(x['evidence']=='incomplete' for x in traces) else 'valid'
        report['operation']='inconclusive' if report['evidence']=='invalid' else 'violated' if any(x['operational']=='violated' for x in traces) else 'inconclusive' if any(x['operational']=='inconclusive' for x in traces) else 'pass'
        defect=max(abs(a-b) for p in ps for u,v in zip(p['transport'],p['old']) for a,b in zip(u,v))
        report['transport_error']=str(defect)
        report['transport']='pass' if defect<=protocol['transport_epsilon'] else 'violated'
        available=[p for p in ps if p['target'] is not None and p['out'][0][0]==1]
        report.update(n=len(ps),n_evaluable=len(available),missing_targets=len(ps)-len(available))
        if available:
            xs=[p['out'][0][1] for p in available]; gs=[p['target'] for p in available]
            err=emin_sorted(xs,gs,L); robust=robust_error(xs,gs,L,r)
            report.update(error=str(err),robust_error=str(robust),error_scope='full' if len(available)==len(ps) else 'evaluable_subset_lower_bound',
                          recovery='violated' if robust>eps else 'pass' if len(available)==len(ps) else 'inconclusive')
        statuses=(report['recovery'],report['transport'],report['operation'])
        report['integrated']='inconclusive' if report['evidence']=='invalid' else 'violated' if 'violated' in statuses else 'pass' if all(x=='pass' for x in statuses) else 'inconclusive'
    except (ValueError,TypeError,KeyError,AttributeError,IndexError,OverflowError) as exc:
        report.update(binding='invalid',integrated='inconclusive',diagnostic=str(exc))
    return report


def fixture(vals=(60,80),L=F(2),epsilon=F(0),radius=F(0),transport_id='projection',transport_epsilon=F(0)):
    protocol=dict(domains=('D1','D4'),refs={'D1':(0,2)},t=2,cutoff=2,L=L,epsilon=epsilon,radius=radius,transport_id=transport_id,transport_epsilon=transport_epsilon)
    ms=[bound_run(str(i),(Event(str(i),'D1',1,1,1,1,'realizado',v,'bpm'),),2,2,protocol['domains'],protocol['refs'],transport_id=transport_id) for i,v in enumerate(vals)]
    return ms,{m['payload']['run_id']:m['sha256'] for m in ms},protocol,digest(protocol)

class CertificateTests(unittest.TestCase):
    def test_bound_pass(self): self.assertEqual(certify(*fixture())['integrated'],'pass')
    def test_error(self): self.assertEqual(certify(*fixture(L=F(1)))['error'],'5')
    def test_error_fail(self): self.assertEqual(certify(*fixture(L=F(1)))['integrated'],'violated')
    def test_robust(self): self.assertEqual(certify(*fixture(radius=F(1)))['robust_error'],'2')
    def test_robust_pass(self): self.assertEqual(certify(*fixture(radius=F(1),epsilon=F(2)))['integrated'],'pass')
    def test_missing(self):
        ms,e,p,h=fixture(); self.assertEqual(certify(ms[:1],e,p,h)['binding'],'invalid')
    def test_duplicate(self):
        ms,e,p,h=fixture(); self.assertEqual(certify(ms+ms,e,p,h)['binding'],'invalid')
    def test_transport_forged(self):
        ms,e,p,h=fixture(); ms[0]['payload']['transport']=ms[0]['payload']['old']=((1,F(999)),); ms[0]['sha256']=digest(ms[0]['payload']); self.assertEqual(certify(ms,e,p,h)['binding'],'invalid')
    def test_target_forged(self):
        ms,e,p,h=fixture(); ms[0]['payload']['target']=999; self.assertEqual(certify(ms,e,p,h)['binding'],'invalid')
    def test_protocol_changed(self):
        ms,e,p,h=fixture(); p['epsilon']=999; self.assertEqual(certify(ms,e,p,h)['binding'],'invalid')
    def test_protocol_mismatch(self):
        ms,e,p,h=fixture(); p['t']=3; self.assertEqual(certify(ms,e,p,digest(p))['binding'],'invalid')
    def test_type_tags(self):
        objs=[None,False,0,'0',F(0),(),{}, {'fraction':(0,1)},Event('a','D1',1,1,1,1,'realizado',1,'bpm')]
        self.assertEqual(len(set(map(digest,objs))),len(objs))
    def test_event_vs_dict(self):
        from dataclasses import asdict
        a=Event('a','D1',1,1,1,1,'realizado',1,'bpm'); self.assertNotEqual(digest(a),digest({'event':asdict(a)}))
    def test_missing_target(self):
        ms,e,p,h=fixture(); ms[0]=bound_run('0',(),2,2,p['domains'],p['refs']); e['0']=ms[0]['sha256']; self.assertEqual(certify(ms,e,p,h)['integrated'],'inconclusive')
    def test_robust_endpoints(self):
        rng=random.Random(78123)
        for _ in range(200):
            xs=[F(rng.randint(-20,20),3) for _ in range(5)]; gs=[F(rng.randint(-20,20),4) for _ in xs]; L=F(rng.randint(0,10),3); r=F(rng.randint(0,8),3)
            # Independent finite witness: interval endpoints plus each pair's shared point when intersecting.
            points=[(x-r,g) for x,g in zip(xs,gs)]+[(x+r,g) for x,g in zip(xs,gs)]
            for x,g in zip(xs,gs):
                for y,b in zip(xs,gs):
                    z=max(x-r,y-r)
                    if z<=min(x+r,y+r): points.extend(((z,g),(z,b)))
            a,b=zip(*points); self.assertEqual(robust_error(xs,gs,L,r),emin_sorted(a,b,L))

    def test_bound_bad_transport(self):
        r=certify(*fixture(transport_id='shift_first'))
        self.assertEqual((r['binding'],r['recovery'],r['transport'],r['integrated']),('pass','pass','violated','violated'))
        self.assertEqual(r['transport_error'],'1')
    def test_bound_approximate_transport(self):
        r=certify(*fixture(transport_id='shift_first',transport_epsilon=F(1)))
        self.assertEqual((r['binding'],r['transport'],r['integrated']),('pass','pass','pass'))
    def test_transport_protocol(self):
        ms,e,p,h=fixture(transport_id='shift_first'); p['transport_id']='projection'
        self.assertEqual(certify(ms,e,p,digest(p))['binding'],'invalid')
    def test_missing_target_bad_transport(self):
        ms,e,p,h=fixture(transport_id='shift_first'); ms[0]=bound_run('0',(),2,2,p['domains'],p['refs'],transport_id='shift_first'); e['0']=ms[0]['sha256']
        self.assertEqual(certify(ms,e,p,h)['integrated'],'violated')
    def test_activity_interval(self):
        from EMAR_SB_validacao import Node
        source=Node('s',0,0,source=True)
        n=Node('o',2,2,('s',),False,(('s',0,True),),started=1,finished=2)
        self.assertEqual(audit_report((source,n),2,2,True,output='o',require_activity_intervals=True)['evidence'],'invalid')
    def test_activity_missing(self):
        from EMAR_SB_validacao import Node
        source=Node('s',0,0,source=True); n=Node('o',2,2,('s',),False,(('s',1,True),))
        self.assertEqual(audit_report((source,n),2,2,True,output='o',require_activity_intervals=True)['operational'],'inconclusive')
    def test_global_before_activity_end(self):
        from EMAR_SB_validacao import Node
        source=Node('s',0,0,source=True); n=Node('o',2,2,('s',),False,(('s',1,True),),started=1,finished=4)
        self.assertEqual(audit_report((source,n),2,2,True,output='o',completed_at=3)['evidence'],'invalid')
    def test_canonical_history_permutation(self):
        from EMAR_SB_validacao import materialize
        a=Event('a','D1',1,1,1,1,'realizado',1,'bpm'); b=replace(a,value=F(1),tau=F(1))
        self.assertEqual(digest(materialize((a,b),2,2)),digest(materialize((b,a),2,2)))
        self.assertEqual(type(materialize((a,),2,2)[0].value),F)
    def test_true_version_conflict(self):
        from EMAR_SB_validacao import materialize
        a=Event('a','D1',1,1,1,1,'realizado',1,'bpm')
        with self.assertRaises(ValueError): materialize((a,replace(a,value=2)),2,2)
    def test_revision_out_of_order(self):
        from EMAR_SB_validacao import materialize
        a=Event('a','D1',1,1,5,1,'realizado',70,'bpm'); b=replace(a,version=2,available=2,value=80,status='corrigido')
        self.assertEqual(materialize((a,b),5,5)[0].version,2)
    def test_bad_interval_type(self):
        from EMAR_SB_validacao import Node
        n=Node('s',0,0,source=True,started=True,finished=0)
        self.assertEqual(audit_report((n,),0,0,True,output='s')['evidence'],'invalid')

if __name__=='__main__':
    result=unittest.TextTestRunner(verbosity=2).run(unittest.defaultTestLoader.loadTestsFromTestCase(CertificateTests))
    print(json.dumps({'tests':result.testsRun,'failures':len(result.failures),'errors':len(result.errors),'robust_instances':200,'scope':'synthetic, finite, replay-bound; no external capture'},indent=2))
    sys.exit(not result.wasSuccessful())
