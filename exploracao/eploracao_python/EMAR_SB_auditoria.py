"""Regressões dirigidas: relógios, integridade e LP escalonado."""
from EMAR_SB_validacao import Node, audit_report, digest, replace
from EMAR_SB_restricoes import solve_joint
import unittest, json, sys

class AuditContractTests(unittest.TestCase):
    def trace(self, physical=None, r=1, available=2):
        s=Node('s',0,available,source=True,physical_available=physical)
        o=Node('o',1,2,('s',),False,(('s',r,True),),started=0,finished=1)
        return s,o
    def test_early_release(self):
        r=audit_report(self.trace(0),2,2,True,output='o')
        self.assertEqual((r['evidence'],r['operational']),('valid','violated'))
        self.assertIn('leitura antes da liberação legítima',r['violations'])
    def test_legacy_early_release(self):
        r=audit_report(self.trace(),2,2,False,output='o')
        self.assertEqual((r['evidence'],r['operational']),('incomplete','violated'))
    def test_physically_impossible(self):
        r=audit_report(self.trace(2),2,2,True,output='o')
        self.assertEqual((r['evidence'],r['operational']),('invalid','inconclusive'))
        self.assertIn('leitura fisicamente impossível',r['invalid'])
    def test_release_clock_bound(self):
        self.assertEqual(audit_report(self.trace(3),2,2,True,output='o')['evidence'],'invalid')
    def test_digest_physical_clock(self):
        a=self.trace()[0]
        self.assertNotEqual(digest(a),digest(replace(a,physical_available=0)))
        self.assertNotEqual(digest(replace(a,physical_available=0)),digest(replace(a,physical_available=1)))
    def test_early_delivery(self):
        s,o=self.trace(0,1,1)
        o=replace(o,physical_available=1)
        r=audit_report((s,o),2,2,True,output='o',delivered_at=1,require_receipt=True)
        self.assertEqual((r['evidence'],r['operational']),('valid','violated'))
        self.assertIn('entrega anterior à liberação legítima',r['violations'])
    def test_extreme_scales(self):
        for s in (1e-12,1e-10,1e-9,1e-8,1.,1e8,1e12):
            with self.subTest(scale=s):
                r=solve_joint([[0,0],[0,0]],[[0],[s]],0,[s])
                self.assertAlmostEqual(r['error'],.5)
                self.assertAlmostEqual(r['values'][0][0]/s,.5)
    def test_scaled_simplex(self):
        s=1e-10; g=[[s,0,0],[0,s,0],[0,0,s]]
        r=solve_joint([[0]*3 for _ in g],g,0,[s]*3,C_ub=[[-1,0,0],[0,-1,0],[0,0,-1]],b_ub=[0]*3,C_eq=[[1,1,1]],b_eq=[s])
        self.assertAlmostEqual(r['error'],2/3)
        for a in r['values']: self.assertAlmostEqual(sum(a)/s,1.)
    def test_heterogeneous_equality(self):
        # O solver pode obter uma solução viável ou rejeitar a instância mal condicionada.
        try:
            r=solve_joint([[0,0],[0,0]],[[0,1],[1,0]],0,[1e12,1],C_eq=[[1,1]],b_eq=[1])
        except RuntimeError as exc:
            self.assertIn('unidades originais',str(exc))
        else:
            self.assertAlmostEqual(r['error'],.5)
            for a in r['values']: self.assertLessEqual(abs(sum(a)-1),r['tolerance'])
    def test_heterogeneous_inequality(self):
        try:
            r=solve_joint([[0,0],[0,0]],[[0,1],[1,0]],0,[1e12,1],C_ub=[[1,1]],b_ub=[1])
        except RuntimeError as exc:
            self.assertIn('unidades originais',str(exc))
        else:
            for a in r['values']: self.assertLessEqual(sum(a)-1,r['tolerance'])
if __name__=='__main__':
    r=unittest.TextTestRunner(verbosity=2).run(unittest.defaultTestLoader.loadTestsFromTestCase(AuditContractTests))
    print(json.dumps({'tests':r.testsRun,'errors':len(r.errors),'failures':len(r.failures),'scope':'directed synthetic regressions'},indent=2))
    sys.exit(not r.wasSuccessful())
