"""Additional synthetic holdout: separate generator, not external or blinded validation."""
from EMAR_SB_validacao import (Event, Node, Scenario, bound_run, verify_bound,
                               audit_report, classify_details, digest, F, replace)
import random, json
from collections import Counter

def run():
    rng=random.Random(580317); n=40; totals={}
    kinds=('clean_bound','tampered_bound','cross_run','cycle_read','receipt_missing',
           'receipt_late','aux_after_delivery','global_late','mixed_invalid')
    for kind in kinds:
        counts=Counter()
        for j in range(n):
            t=rng.randint(10,100); val=F(rng.randint(-90,90),3)
            row=Event('a','D1',t-2,t-1,t,1,'realizado',val,'bpm')
            extra=Event('b','D4',t-3,t-2,t-1,1,'realizado',rng.randrange(200),'u')
            m=bound_run(f'{kind}-{j}',(row,extra),t,t,('D1','D4'),{'D1':(F(2),F(3))})
            if kind=='clean_bound': observed='pass' if verify_bound(m,m['sha256']) else 'violated'; expected='pass'
            elif kind=='tampered_bound':
                expected_hash=m['sha256']; m['payload']['out']=((1,F(999)),(1,F(0))); m['sha256']=digest(m['payload'])
                observed='pass' if verify_bound(m,expected_hash) else 'violated'; expected='violated'
            elif kind=='cross_run':
                other=bound_run('other',(row,extra),t,t,('D1','D4'),{'D1':(F(2),F(3))})
                observed='pass' if verify_bound(other,m['sha256']) else 'violated'; expected='violated'
            elif kind=='mixed_invalid':
                s=Scenario((row,),m['payload']['trace'],True,(0,),(0,1),(((0,),(1,)),),t,t+2)
                r=classify_details(s); observed='pass' if r['recovery']=='violated' and 'recovery' in r['diagnostics'] and r['transport']=='violated' else 'violated'; expected='pass'
            else:
                trace=m['payload']['trace']; delivered=t+1; completed=t+2; deadline=t+3
                if kind=='cycle_read':
                    trace += (Node('u',t,t,(),False,(('v',t,True),)),Node('v',t,t,('u',),False,(('u',t,True),)))
                    expected='invalid'
                elif kind=='receipt_missing': delivered=None; expected='inconclusive'
                elif kind=='receipt_late': delivered=t+4; expected='violated'
                elif kind=='aux_after_delivery':
                    trace += (Node('aux',t+2,t+2,('snapshot',),False,(('snapshot',t+2,True),)),); expected='pass'
                elif kind=='global_late': completed=t+4; expected='violated'
                r=audit_report(trace,t,t+1,True,output='output',execution_deadline=deadline,delivered_at=delivered,completed_at=completed,require_receipt=True)
                observed=r['evidence'] if kind=='cycle_read' else r['operational']
            counts[observed]+=1
            if observed!=expected: raise AssertionError((kind,j,observed,expected))
        totals[kind]={'expected':expected,'observed':dict(counts),'matched':n}
    return {'seed':580317,'instances':n*len(kinds),'matched':sum(x['matched'] for x in totals.values()),'classes':totals,'scope':'synthetic targeted checks; not blinded or external'}
if __name__=='__main__': print(json.dumps(run(),indent=2))
