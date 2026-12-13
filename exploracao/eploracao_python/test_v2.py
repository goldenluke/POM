import unittest,random,json,sys
from fractions import Fraction as F
from copy import deepcopy
from EMAR_SB_v2 import network_recovery,bind_v2,certify_v2,stochastic_absolute
from EMAR_SB_certificacao import fixture
from EMAR_SB_lp_certificado import solve_joint_certified
from EMAR_SB_validacao import digest,Node
from scipy.optimize import linprog
import numpy as np

class Tests(unittest.TestCase):
    def test_chain(self):
        r=network_recovery(3,[(0,1,1),(1,2,1)],[(0,0,1),(2,10,1)])
        self.assertEqual(r['error'],4); self.assertEqual(r['witness_path'],[0,1,2])
    def test_disconnected(self): self.assertEqual(network_recovery(3,[],[(0,0,1),(2,10,1)])['error'],0)
    def test_collision_weights(self): self.assertEqual(network_recovery(1,[],[(0,0,1),(0,9,2)])['error'],3)
    def test_reverse(self): self.assertEqual(network_recovery(2,[(1,0,1)],[(0,0,1),(1,10,1)])['error'],0)
    def test_invalid(self):
        with self.assertRaises(ValueError): network_recovery(1,[(0,0,-1)],[(0,0,1)])
    def test_lp_200(self):
        rng=random.Random(83041)
        for _ in range(200):
            n=rng.randint(2,8); edges=[(i,j,F(rng.randrange(8),3)) for i in range(n) for j in range(n) if i!=j and rng.random()<.3]
            obs=[(rng.randrange(n),F(rng.randrange(-20,20),3),F(rng.randrange(1,6),2)) for _ in range(rng.randint(1,10))]
            A=[]; b=[]
            for i,j,c in edges:
                row=np.zeros(n+1); row[j]=1;row[i]=-1; A.append(row);b.append(float(c))
            for i,g,s in obs:
                for sign in (-1,1):
                    row=np.zeros(n+1);row[i]=sign;row[-1]=-float(s);A.append(row);b.append(float(sign*g))
            r=linprog([0]*n+[1],A_ub=A,b_ub=b,bounds=[(None,None)]*n+[(0,None)],method='highs')
            self.assertTrue(r.success);self.assertAlmostEqual(float(network_recovery(n,edges,obs)['error']),r.fun,places=7)
    def pack(self,ms):
        v=[bind_v2(m) for m in ms]; return v,{x['body']['legacy']['payload']['run_id']:x['sha256'] for x in v}
    def test_synthetic(self):
        ms,_,p,h=fixture();v,e=self.pack(ms);r=certify_v2(v,e,p,h);self.assertEqual((r['integrated'],r['execution_assurance']),('pass','synthetic_only'))
    def test_unrelated_graph_rebound(self):
        ms,_,p,h=fixture();x=ms[0]['payload'];x['trace']=(Node('unrelated',0,0,source=True),Node('output',2,2,('unrelated',),False,(('unrelated',1,True),),started=0,finished=2));x['synthetic_trace']=False;ms[0]['sha256']=digest(x)
        v,e=self.pack(ms);r=certify_v2(v,e,p,h);self.assertEqual((r['binding'],r['artifact_correspondence'],r['integrated']),('pass','inconclusive','inconclusive'))
    def test_fake_synthetic(self):
        ms,_,p,h=fixture();x=ms[0]['payload'];x['trace']=(Node('output',2,2,source=True),);ms[0]['sha256']=digest(x)
        v,e=self.pack(ms);self.assertNotEqual(certify_v2(v,e,p,h)['integrated'],'pass')
    def test_ledger_rebound(self):
        ms,_,p,h=fixture();v,e=self.pack(ms);v[0]['body']['ledger']['target']['artifact']='bogus';v[0]['sha256']=digest(v[0]['body']);e['0']=v[0]['sha256'];self.assertEqual(certify_v2(v,e,p,h)['binding'],'invalid')
    def test_stochastic_identical(self):
        r=stochastic_absolute([[F(1)],[F(1)]],[0,10]);self.assertEqual((r['lower'],r['upper']),(5,5))
    def test_stochastic_disjoint(self):
        r=stochastic_absolute([[1,0],[0,1]],[0,10]);self.assertEqual(r['upper'],0)
    def test_multiway_obstruction(self):
        K=[[0,1],[F(1,4),F(3,4)],[F(3,4),F(1,4)]]; g=[0,1,2]
        a=[F(23,13),F(7,13)]; p=[F(5,13),F(6,13),F(2,13)]
        self.assertEqual(max(sum(K[i][j]*abs(a[j]-g[i]) for j in range(2)) for i in range(3)),F(7,13))
        self.assertEqual(sum(min(sum(p[i]*K[i][j]*abs(b-g[i]) for i in range(3)) for b in g) for j in range(2)),F(7,13))
        for (i,k),dec,cap in [((0,1),[1,F(3,7)],F(3,7)),((0,2),[2,F(2,5)],F(2,5)),((1,2),[2,1],F(1,4))]:
            self.assertLessEqual(max(sum(K[t][j]*abs(dec[j]-g[t]) for j in range(2)) for t in (i,k)),cap)
    def test_joint_simplex_certificate(self):
        r=solve_joint_certified([[0]*3 for _ in range(3)],[[1,0,0],[0,1,0],[0,0,1]],0,[1,1,1],C_ub=[[-1,0,0],[0,-1,0],[0,0,-1]],b_ub=[0,0,0],C_eq=[[1,1,1]],b_eq=[1])
        self.assertEqual((r['lower'],r['upper']),(F(2,3),F(2,3)))
    def test_joint_scaled_certificate(self):
        r=solve_joint_certified([[0,0],[0,0]],[[0,0],[2,100]],0,[1,100])
        self.assertEqual((r['lower'],r['upper']),(1,1))
    def test_stochastic_random(self):
        rng=random.Random(484)
        for _ in range(80):
            K=[]
            for i in range(4):
                z=[rng.randint(1,10) for _ in range(3)];K.append([F(x,sum(z)) for x in z])
            r=stochastic_absolute(K,[0,2,3,9]);self.assertLess(float(r['gap']),1e-7)
if __name__=='__main__':
    r=unittest.TextTestRunner(verbosity=2).run(unittest.defaultTestLoader.loadTestsFromTestCase(Tests))
    print(json.dumps(dict(tests=r.testsRun,failures=len(r.failures),errors=len(r.errors),network_lp_instances=200,stochastic_random_instances=80,scope='synthetic internal verification'),indent=2));sys.exit(not r.wasSuccessful())
