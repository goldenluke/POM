"""Synthetic regression and mathematical checks of version 3."""
import unittest, random, json, sys
from fractions import Fraction as F
from itertools import combinations
from EMAR_SB_v3 import (weighted_error,minimum_lipschitz,hybrid_recovery,verify_hybrid,extremal_family,obstruction_profile,hybrid_exact,network_affine_dimension,bind_v3,certify_v3)
from EMAR_SB_v2 import network_recovery,stochastic_absolute
from EMAR_SB_validacao import Node,audit_report,Event,bound_run,digest

stats={'random_hybrid':0,'family_formula':0,'deterministic_reductions':0,'stochastic_reductions':0,'helly_random':0,'exact_hybrid_intervals':0,'max_gap':0.,'max_numeric_primal_dual_difference':0.}
class Tests(unittest.TestCase):
    def checked(self,K,g,s=None,edges=()):
        r=hybrid_recovery(K,g,s,edges)
        self.assertLess(float(r['gap']),1e-7)
        self.assertAlmostEqual(r['primal_numeric'],r['dual_numeric'],places=7)
        stats['max_gap']=max(stats['max_gap'],float(r['gap']))
        stats['max_numeric_primal_dual_difference']=max(stats['max_numeric_primal_dual_difference'],abs(r['primal_numeric']-r['dual_numeric']))
        stats['exact_hybrid_intervals']+=r['gap']==0
        return r
    def test_example_61(self):
        x=[0,F(1,10),1]; g=[0,4,5]; d=[[abs(a-b) for b in x] for a in x]
        self.assertEqual(minimum_lipschitz(d,g),40)
        self.assertEqual(minimum_lipschitz(d,g,F(1,2)),30)
        self.assertEqual(weighted_error(d,g,10),F(3,2))
        self.assertEqual(weighted_error(d,g,40),0)
        self.assertEqual(weighted_error(d,g,F(10,9)),F(35,18))
    def test_zero_distance(self):
        d=[[0,0],[0,0]]; self.assertIsNone(minimum_lipschitz(d,[0,1]))
        self.assertEqual(minimum_lipschitz(d,[0,1],F(1,2)),0)
        self.assertEqual(weighted_error(d,[0,9],99,[1,2]),3)
    def test_nonmetric_uncertainty(self):
        # U0={0}, U1={0,2}, U2={2}; distance not triangular.
        self.assertEqual(weighted_error([[0,0,2],[0,0,0],[2,0,0]],[0,1,2],1),F(1,2))
    def test_input(self):
        with self.assertRaises(ValueError): hybrid_recovery([[1,1]],[0])
        with self.assertRaises(ValueError): hybrid_recovery([[1]],[0],[0])
        with self.assertRaises(ValueError): weighted_error([[0,-1],[-1,0]],[0,1],1)
        with self.assertRaises(ValueError): minimum_lipschitz([[0,0,1],[0,0,0],[1,0,0]],[0,1,2])
    def test_processing_after_cutoff(self):
        nodes=(Node('s',0,0,source=True,physical_available=0),Node('a',2,2,('s',),False,(('s',2,True),),started=1,finished=2,physical_available=2),Node('o',3,3,('a',),False,(('a',2,True),),started=2,finished=3,physical_available=3))
        r=audit_report(nodes,1,3,True,output='o',execution_deadline=3,delivered_at=3,completed_at=3,require_receipt=True,require_activity_intervals=True)
        self.assertEqual((r['evidence'],r['operational']),('valid','pass'))
        from dataclasses import replace
        future=replace(nodes[0],created=2,available=2,physical_available=2)
        self.assertEqual(audit_report((future,)+nodes[1:],1,3,True,output='o')['operational'],'violated')
    def test_hybrid_example(self):
        K=[[F(1,2),F(1,2),0],[0,0,1]]; g=[0,1]; edges=[(1,2,0)]
        r=self.checked(K,g,edges=edges); self.assertEqual((r['lower'],r['upper']),(F(1,3),F(1,3)))
        self.assertFalse(hybrid_exact(K,g,edges)['exact']); self.assertTrue(hybrid_exact(K,g)['exact'])
        a=[0,F(2,3),F(2,3)]; p=[F(2,3),F(1,3)]; qv=[[0,-F(1,3),0],[0,0,F(1,3)]]
        self.assertEqual(verify_hybrid(K,g,[1,1],edges,a,p,qv,[F(1,3)])['gap'],0)
        with self.assertRaises(ValueError): verify_hybrid(K,g,[1,1],edges,[0,0,1],p,qv,[F(1,3)])
    def test_residual_bound(self):
        r=verify_hybrid([[1],[1]],[0,1],[1,1],[],[F(1,2)],[F(1,2),F(1,2)],[[0],[F(1,2)]],[])
        self.assertFalse(r['dual_feasible']); self.assertEqual(r['lower'],0); self.assertEqual(r['upper'],F(1,2))
    def test_family_uniform(self):
        for m in range(1,21):
            f=extremal_family([F(1,m)]*m)
            for k in range(1,m+2):
                J=list(range(k)); r=self.checked([f['K'][i] for i in J],[f['g'][i] for i in J]); expected=F(k-1,m+k-1)
                self.assertLessEqual(r['lower'],expected); self.assertGreaterEqual(r['upper'],expected); self.assertEqual(f['profile'][k-1],expected)
                stats['family_formula']+=1
    def test_nonuniform_profile(self):
        f=extremal_family([F(1,10),F(3,10),F(6,10)])
        r=obstruction_profile(f['K'],f['g']); self.assertEqual(r['kappa_interval'],(4,4))
        self.assertEqual([p['lower'] for p in r['profile']],f['profile']); self.assertEqual([p['upper'] for p in r['profile']],f['profile'])
        with self.assertRaises(ValueError): obstruction_profile(f['K'],f['g'],max_subsets=1)
    def test_random_hybrid(self):
        rng=random.Random(33001)
        for _ in range(100):
            n=rng.randint(2,6); m=rng.randint(1,5); K=[]
            for i in range(n):
                row=[rng.randrange(0,8) for _ in range(m)]; row[0]+=1; K.append([F(x,sum(row)) for x in row])
            g=[rng.randint(-7,7) for _ in range(n)]; s=[F(rng.randint(1,5),2) for _ in g]
            edges=[(i,j,F(rng.randrange(4),2)) for i in range(m) for j in range(m) if i!=j and rng.random()<.35]
            self.checked(K,g,s,edges); stats['random_hybrid']+=1
    def test_reductions(self):
        rng=random.Random(33002)
        for _ in range(30):
            n=5;m=4; vs=[rng.randrange(m) for _ in range(n)]; g=[rng.randint(-4,4) for _ in vs]; s=[rng.randint(1,3) for _ in vs]
            K=[[int(v==j) for j in range(m)] for v in vs]; edges=[(0,1,0),(1,2,1),(3,0,2)]
            r=self.checked(K,g,s,edges); e=network_recovery(m,edges,list(zip(vs,g,s)))['error']; self.assertLessEqual(r['lower'],e); self.assertGreaterEqual(r['upper'],e); stats['deterministic_reductions']+=1
            K=[]
            for i in range(n):
                z=[rng.randint(1,5) for _ in range(m)];K.append([F(x,sum(z)) for x in z])
            r=self.checked(K,g); legacy=stochastic_absolute(K,g); self.assertLessEqual(r['lower'],legacy['upper']); self.assertLessEqual(legacy['lower'],r['upper']); stats['stochastic_reductions']+=1
    def test_helly(self):
        rng=random.Random(33003)
        for _ in range(10):
            K=[]; m=2; n=5
            for i in range(n):
                x=F(rng.randint(0,10),10); K.append([x,1-x])
            g=[rng.randint(-3,3) for _ in range(n)]; r=obstruction_profile(K,g); exact=self.checked(K,g)
            self.assertLessEqual(r['kappa_interval'][1],3)
            self.assertLessEqual(r['profile'][2]['lower'],exact['upper']); self.assertLessEqual(exact['lower'],r['profile'][2]['upper']); stats['helly_random']+=1
    def test_network_dimension(self):
        edges=[(0,1,0),(1,0,0),(1,2,1)]
        self.assertEqual(network_affine_dimension(3,edges),2)
        self.assertEqual(network_affine_dimension(3,[(0,1,0),(1,2,0),(2,0,0)]),1)
        self.assertEqual(network_affine_dimension(3,[(0,1,0),(1,2,0)]),3)
        f=extremal_family([F(1,3)]*3)
        r=obstruction_profile(f['K'],f['g'],edges=edges)
        self.assertLessEqual(r['kappa_interval'][1],3)
        self.assertEqual(r['profile'][-1]['lower'],F(1,2))
    def test_full_projection(self):
        p=dict(domains=('D1','D4'),refs={},t=2,cutoff=2,L=1,epsilon=0,radius=0,transport_id='projection',transport_epsilon=0,encoder_id='quantized_first',recovery_projection='full')
        ms=[]
        for i,(g,b) in enumerate([(61,0),(69,8)]):
            rows=(Event('a'+str(i),'D1',1,1,1,1,'realizado',g,'bpm'),Event('b'+str(i),'D4',1,1,1,1,'realizado',b,'u'))
            ms.append(bind_v3(bound_run(str(i),rows,2,2,p['domains'],p['refs'],encoder_id='quantized_first')))
        refs={str(i):v['sha256'] for i,v in enumerate(ms)}
        full=certify_v3(ms,refs,p,digest(p)); self.assertEqual((full['binding'],full['error'],full['recovery']),('pass','0','pass'))
        p['recovery_projection']='first_numeric'; scalar=certify_v3(ms,refs,p,digest(p)); self.assertEqual((scalar['error'],scalar['recovery']),('4','violated'))
        self.assertEqual(certify_v3(ms,refs,p,'wrong')['binding'],'invalid')
        self.assertEqual(certify_v3(ms[:1],refs,p,digest(p))['binding'],'invalid')
if __name__=='__main__':
    r=unittest.TextTestRunner(verbosity=2).run(unittest.defaultTestLoader.loadTestsFromTestCase(Tests))
    print(json.dumps(dict(tests=r.testsRun,failures=len(r.failures),errors=len(r.errors),**stats,scope='synthetic rational certificates; numerical LP proposals'),indent=2)); sys.exit(not r.wasSuccessful())
