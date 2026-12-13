import unittest, random, json, sys, copy
from fractions import Fraction as F
from itertools import combinations
import EMAR_SB_v4 as v
import EMAR_SB_v3 as old
from captura_v4 import Recorder,verify_capture,Ed25519PrivateKey

stats={'random_pair':0,'random_hybrid':0,'exact_hybrid':0,'profiles':0,'stress':0,'max_gap':'0'}
class Tests(unittest.TestCase):
    def assert_cert(self,K,g,s,e,r):
        cert=old.verify_hybrid(K,g,s,e,r['decoder'],r['prior'],r['signed'],r['flow'])
        self.assertEqual((cert['lower'],cert['upper']),(r['lower'],r['upper']))
    def test_extreme(self):
        for M in (10**12,10**20,10**100,10**400):
            r=v.hybrid_recovery([[1],[1]],[0,M]);self.assertEqual((r['lower'],r['upper']),(F(M,2),F(M,2)));stats['stress']+=1
        for p in (F(1,10**9),F(1,10**12),F(1,10**15),F(1,10**100)):
            r=v.hybrid_recovery([[p,1-p],[1,0]],[0,1]);self.assertEqual((r['lower'],r['upper']),(p/(1+p),p/(1+p)));stats['stress']+=1
        K=[[1,0],[0,1],[0,1]]; g=[0,10**100,10**100]; e=[(0,1,0)]
        r=v.hybrid_recovery(K,g,edges=e);self.assertEqual(r['lower'],F(10**100,2));self.assertTrue(r['optimal']);stats['stress']+=1
    def test_pair_random(self):
        rng=random.Random(44001)
        for _ in range(100):
            m=rng.randint(1,7); K=[]
            for i in range(2):
                a=[rng.randrange(8) for _ in range(m)]; a[0]+=1; K.append([F(x,sum(a)) for x in a])
            g=[rng.randrange(-10,11) for _ in range(2)]; s=[F(rng.randrange(1,8),3) for _ in g]
            r=v.pair_recovery(K,g,s); t=old.hybrid_recovery(K,g,s); self.assertTrue(r['optimal']);self.assert_cert(K,g,s,[],r); self.assertLessEqual(t['lower'],r['lower']);self.assertLessEqual(r['upper'],t['upper']);stats['random_pair']+=1
    def test_hybrid_random(self):
        rng=random.Random(44002)
        for _ in range(60):
            m=rng.randint(1,5);n=rng.randint(3,7);K=[]
            for i in range(n):
                a=[rng.randrange(8) for _ in range(m)];a[0]+=1;K.append([F(x,sum(a)) for x in a])
            g=[rng.randrange(-10,11) for _ in range(n)];s=[F(rng.randrange(1,8),3) for _ in g];e=[(u,w,F(rng.randrange(3))) for u in range(m) for w in range(m) if u!=w and rng.random()<.3]
            r=v.hybrid_recovery(K,g,s,e);t=old.hybrid_recovery(K,g,s,e);self.assert_cert(K,g,s,e,r);self.assertLessEqual(r['lower'],t['upper']);self.assertLessEqual(t['lower'],r['upper']);self.assertLess(float(r['gap']),1e-7);stats['random_hybrid']+=1;stats['exact_hybrid']+=r['optimal'];stats['max_gap']=str(max(F(stats['max_gap']),r['gap']))
    def test_profile(self):
        for m in range(1,6):
            f=v.extremal_family([F(1,m)]*m);r=v.obstruction_profile(f['K'],f['g']);self.assertEqual(r['kappa_interval'],(m+1,m+1));self.assertEqual([x['lower'] for x in r['profile']],f['profile']); self.assertEqual([x['upper'] for x in r['profile']],f['profile']);stats['profiles']+=1
            w=v.sparse_witness(f['K'],f['g']);self.assertTrue(w['proven']);self.assertEqual(len(w['witness']),m+1)
        with self.assertRaises(ValueError):v.obstruction_profile(f['K'],f['g'],max_subsets=1)
    def test_dimension(self):
        e=[(i,i+1,0) for i in range(9999)]+[(9999,0,0)];self.assertEqual(v.network_affine_dimension(10000,e),1)
        self.assertEqual(v.network_affine_dimension(3,[(0,1,0),(1,0,0),(1,2,1)]),2)
    def test_robust_vector_tv(self):
        K=[[1,0],[0,1]];K2=[[0,1],[1,0]];g=[0,1]
        self.assertEqual(v.robust_kernel_recovery([K,K2],g)['lower'],F(1,2));self.assertEqual(v.kernel_tv_bound(K,K2,g),1)
        r=v.vector_coordinate_recovery([[1],[1]],[[0,0],[1,3]]);self.assertEqual((r['lower'],r['upper']),(F(3,2),F(3,2)))
    def test_pair_bound(self):
        rng=random.Random(44003)
        for _ in range(20):
            K=[];m=3;n=5
            for i in range(n):
                a=[rng.randrange(1,8) for _ in range(m)];K.append([F(x,sum(a)) for x in a])
            g=[rng.randrange(5) for _ in range(n)];r=v.hybrid_recovery(K,g);b=max(v.pair_recovery([K[i],K[j]],[g[i],g[j]])['lower'] for i,j in combinations(range(n),2));self.assertLessEqual(r['upper'],m*b)
    def test_signed_capture(self):
        key=Ed25519PrivateKey.generate();pub=key.public_key();r=Recorder(key,'run','challenge');r.append({'kind':'read','artifact':'x'});r.append({'kind':'write','artifact':'y'});bundle=r.close(); self.assertEqual(verify_capture(bundle,pub,'run','challenge',2)['integrity'],'pass');self.assertEqual(verify_capture(bundle,pub,'run','challenge')['execution_assurance'],'not_attested')
        for mod in ('tamper','truncate','reorder','replay','wrong_key','count'):
            b=copy.deepcopy(bundle);p=pub;nonce='challenge';count=2
            if mod=='tamper':b['entries'][0]['body']['event']['artifact']='z'
            elif mod=='truncate':b['entries'].pop()
            elif mod=='reorder':b['entries'].reverse()
            elif mod=='replay':nonce='another'
            elif mod=='wrong_key':p=Ed25519PrivateKey.generate().public_key()
            else:count=3
            self.assertEqual(verify_capture(b,p,'run',nonce,count)['integrity'],'invalid')
    def test_input(self):
        with self.assertRaises(ValueError):v.hybrid_recovery([[2]],[0])
        with self.assertRaises(ValueError):v.hybrid_recovery([[1]],[0],[0])
        with self.assertRaises(ValueError):v.network_affine_dimension(1,[(0,0,-1)])
    def test_active_repair_respects_directed_network(self):
        edges=[(0,1,F(1,3)),(2,0,F(2))]
        self.assertTrue(v._network_feasible([F(0),F(1,3),F(-1)],edges))
        self.assertFalse(v._network_feasible([F(0),F(1,2),F(-1)],edges))
if __name__=='__main__':
    r=unittest.TextTestRunner(verbosity=2).run(unittest.defaultTestLoader.loadTestsFromTestCase(Tests));print(json.dumps(dict(tests=r.testsRun,errors=len(r.errors),failures=len(r.failures),**stats,scope='synthetic only'),indent=2));sys.exit(not r.wasSuccessful())
