"""Regressões dirigidas da revisão consolidada; não são validação externa."""
from EMAR_SB_validacao import *
from EMAR_SB_certificacao import certify,fixture
from EMAR_SB_restricoes import solve_joint
import unittest,json,sys
class NewTests(unittest.TestCase):
    def test_catalog_interval(self):
        ms,_,p,_=fixture(); tr=ms[0]['payload']['trace']
        n=Node('catalog',0,0,source=True,catalog_only=True,started=4,finished=2)
        self.assertEqual(audit_report(tr+(n,),2,2,True,output='output')['evidence'],'invalid')
    def test_catalog_partial_interval(self):
        self.assertEqual(audit_report((Node('c',0,0,source=True,catalog_only=True,started=0),),2,2,True,output='c')['evidence'],'invalid')
    def test_missing_witness(self):
        ms,e,p,h=fixture(L=F(1)); m=bound_run('missing',(),2,2,p['domains'],p['refs']); ms.append(m); e['missing']=m['sha256']
        r=certify(ms,e,p,h); self.assertEqual((r['recovery'],r['error'],r['missing_targets'],r['integrated']),('violated','5',1,'violated'))
    def test_missing_nonwitness(self):
        ms,e,p,h=fixture(); m=bound_run('missing',(),2,2,p['domains'],p['refs']); ms.append(m); e['missing']=m['sha256']
        r=certify(ms,e,p,h); self.assertEqual((r['recovery'],r['error'],r['error_scope']),('inconclusive','0','evaluable_subset_lower_bound'))
    def test_all_missing(self):
        _,_,p,h=fixture(); m=bound_run('missing',(),2,2,p['domains'],p['refs']); r=certify([m],{'missing':m['sha256']},p,h)
        self.assertEqual((r['recovery'],r['n_evaluable']),('inconclusive',0)); self.assertNotIn('error',r)
    def trace_fixture(self,kind):
        ms,e,p,h=fixture(); a=ms[0]['payload']; tr=a['trace']; receipt=2; completed=2; coverage=True
        if kind=='late': receipt=4
        if kind=='global_late': completed=4
        if kind=='missing': receipt=None
        if kind=='coverage': coverage=False
        if kind=='future': tr+=(Node('future',3,3,source=True),); completed=3
        if kind=='denial': tr=tr[:2]+(replace(tr[2],reads=(('snapshot',2,False),('config',2,True))),)
        if kind=='cycle': tr+=(Node('a',2,2,('b',),False,(('b',2,True),),started=2,finished=2),Node('b',2,2,('a',),False,(('a',2,True),),started=2,finished=2))
        p.update(delivery_deadline=3,execution_deadline=3)
        m=bound_run(a['run_id'],a['rows'],2,2,p['domains'],p['refs'],trace=tr,delivery=receipt,completed=completed,coverage=coverage)
        ms[0]=m;e['0']=m['sha256'];return ms,e,p,digest(p)
    def test_independent_trace(self):
        for kind,expected in [('clean','pass'),('late','violated'),('global_late','violated'),('missing','inconclusive'),('coverage','inconclusive'),('future','violated'),('denial','violated'),('cycle','inconclusive')]:
            r=certify(*self.trace_fixture(kind)); self.assertEqual((r['binding'],r['operation']),('pass',expected),kind)
            if kind=='cycle': self.assertEqual(r['evidence'],'invalid')
    def test_trace_tamper(self):
        ms,e,p,h=self.trace_fixture('clean'); ms[0]['payload']['delivery']=4; ms[0]['sha256']=digest(ms[0]['payload']); self.assertEqual(certify(ms,e,p,h)['binding'],'invalid')
    def test_protocol_deadline_tamper(self):
        ms,e,p,h=self.trace_fixture('late'); p['delivery_deadline']=5;self.assertEqual(certify(ms,e,p,h)['binding'],'invalid')
    def test_quantized_collision(self):
        _,_,p,_=fixture(L=F(100)); p['encoder_id']='quantized_first'; ms=[bound_run(str(i),(Event(str(i),'D1',1,1,1,1,'realizado',v,'bpm'),),2,2,p['domains'],p['refs'],encoder_id='quantized_first') for i,v in enumerate((60,61))]; e={m['payload']['run_id']:m['sha256'] for m in ms};r=certify(ms,e,p,digest(p)); self.assertEqual((r['binding'],r['recovery'],r['error'],r['transport']),('pass','violated','1/2','pass'))
        p.pop('encoder_id');self.assertEqual(certify(ms,e,p,digest(p))['binding'],'invalid')
    def test_joint_simplex(self):
        g=[[1,0,0],[0,1,0],[0,0,1]]; d=[[0]*3 for _ in g]; r=solve_joint(d,g,0,[1]*3,C_ub=[[-1,0,0],[0,-1,0],[0,0,-1]],b_ub=[0]*3,C_eq=[[1,1,1]],b_eq=[1]);self.assertAlmostEqual(r['error'],2/3);self.assertLessEqual(r['max_constraint_residual'],1e-7)
        self.assertAlmostEqual(solve_joint(d,g,0,[1]*3)['error'],.5)
    def test_joint_bad_target(self):
        with self.assertRaises(ValueError): solve_joint([[0]],[[2]],0,[1],C_ub=[[1]],b_ub=[1])
    def test_joint_matches_scalar(self):
        for L in (0,1,4,10):
            xs=[0,1,3];gs=[1,4,6];r=solve_joint([[abs(x-y) for y in xs] for x in xs],[[g] for g in gs],L,[1]);self.assertAlmostEqual(r['error'],float(emin_sorted(xs,gs,L)))
if __name__=='__main__':
    r=unittest.TextTestRunner(verbosity=2).run(unittest.defaultTestLoader.loadTestsFromTestCase(NewTests));print(json.dumps({'tests':r.testsRun,'errors':len(r.errors),'failures':len(r.failures),'scope':'directed synthetic regressions and finite numeric LP'},indent=2));sys.exit(not r.wasSuccessful())
