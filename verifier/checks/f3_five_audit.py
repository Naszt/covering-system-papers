from f3_five_transfers import *

def audit():
    cols=columns()
    assert check(low0+[dict(enumerate(E))]+[x for g in targets for x in g])
    orders=[[1,5,7],[4],[5,0,1,7],[1,0,2,5],[1,6,0,2,5,3,7],[1],[2,5,3,1,0,7],[1,5,3]]
    for i,pool in enumerate(cols):
        known=set()
        def prove(f,order,extra=()):
            if {} in f:return
            key=frozenset(frozenset(r.items())for r in f)
            if key in known:return
            ids={p-6 for r in f for p in r if 6<=p<14}
            assert ids<=set(order)
            if not ids:
                proof=[]
                for row in f:
                    if max(row,default=0)<MARK:proof.append(row)
                    else:
                        assert len(row)==1
                        idx=max(row)-MARK
                        proof.append(G if idx>=2 else h23partial(idx+1)[1])
                if not fits(i,proof):
                    assert fits(i,proof+list(extra)),(i,num,proof)
                    return
                known.add(key)
                return
            j=next(k for k in reversed(order)if k in ids)
            rest=order[:order.index(j)]
            groups=[[]for _ in range(26)]
            for row in f:
                if 6+j not in row:
                    for bucket in groups:bucket.append(row)
                else:
                    part=row[6+j]
                    assert not part.word and part.exit!=None
                    groups[part.exit].append({p:v for p,v in row.items()if p!=6+j})
            for d,bucket in enumerate(groups):
                donor=bs[j][d+1] if d+1<len(bs[j]) else []
                assert all(max(r,default=0)<6 for r in donor)
                prove(bucket,rest,tuple(donor)+extra)
            if not extra:known.add(key)
        for num,f in enumerate(pool[1:],1):
            prove(f,orders[i])
        print('checked',i,len(known),flush=True)

if __name__=='__main__':audit()
