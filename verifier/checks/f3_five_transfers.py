"""Five-cubic experiment. T transfers with explicit deferred R,U targets."""
from f3_mixed_partial import *
import f3_native_receive as nr
import f3_freeaxes_quintics as uq
from collections import Counter
from functools import lru_cache

def mainbanks():
 bs=banks()
 f=bs[0]
 for r,p in ((8,1),(10,2)):
    f[r]=[{p:Part(S[p].word,0)},{p:Part(S[p].word,1),3-p:S[3-p]}]
    f[r+1]=[row|{0:S[0]} for row in f[r]]
 bs[1]=nr.d2_hit(bs[1])
 # Restore the missing X=1 strips on E_A E_B C1 after the D1 change.
 more=hmore(1)
 for k in (17,18):
    for r in more:
        row={}
        for p,node in r.items():
            if k==18 and p in (0,1):
                w=list(node.word)
                for j,d in enumerate(w):
                    if d!=2:
                        w[j]=1-d
                        break
                row[1-p]=Part(tuple(w),node.exit)
            else:row[p]=node
        bs[2][k].append(row|{3:Part((),1)})
 for d,(a,b,c) in enumerate(product((ROOT,Part((2,))), (ROOT,Part((2,))), (ROOT,S[2]))):
    bs[2][21].append({p:w for p,w in enumerate((a,b,c)) if w!=ROOT}|
                     {3:Part((),1),4:Part((),d),5:Part((),6)})
 return bs
bs=mainbanks()
rs,leaves=uq.targets()
guards=m.guards(rs+leaves)
rawbase=uq.rewire(base)
low0=[r for r in rawbase+guards if max(r)<6]+rs+leaves
targets=goals5()
G=targets[4][1]
def fits(i,rows):
    if {} in rows:return True
    try:
        for x in targets[i]:
            check(low0+complement(x)+rows)
    except AssertionError:return False
    return True

def ensure(i,f):
    assert fits(i,f),i

def tag(j,k):
    return {6+j:Part((),k-1)}

# Debt markers are not included in the modulus family. Their local words
# are expanded separately using a dedicated higher-degree column.
MARK=100
def debt(p):return [{MARK+p:ROOT}]

def cond(i,bs,j,full,sp):
    src=iter(full)
    rows=[]
    for k in range(1,27):
        if k in sp:
            terms=sp[k]
            extra=[]
            if i==4 and any(max(r,default=0)>=MARK or 7 in r for r in terms) or i==4 and j==2:
                extra=[G]
            assert fits(i,bs[j][k]+[r for r in terms if max(r,default=0)<6]+extra),(i,j,k)
        else:terms=next(src)
        assert all(6+j not in r for r in terms)
        rows.extend(r|tag(j,k) for r in terms)
    assert next(src,None) is None
    return rows

def regular(i,j,pool,omits=()):
    need=26-len(pool)
    assert need>=0 and len(omits)==need,(i,j,len(pool))
    return cond(i,bs,j,pool,{k:[] for k in omits})

def rescue():
    # An extra T1 label. The low Q3 digit 1 always hits on G.
    pool=[[{}]]
    for i in (2,0,1):
        node=G[i]
        pool=old.grow(pool,i,[Part(node.word[:k])for k in range(1+len(node.word))]+
                      ([node] if node.exit is not None else []),
                     ([Part(node.word,d)for d in range(2)] if node.exit is None else []))
    pool+= [combine(5,SEVEN,pool[k:])for k in (0,7,14)]
    assert len(pool)>=26
    for f in pool[:26]:
        if {} not in f:check(low0+complement(G)+f)
    return t.arrow(7,(),range(26),pool[:26])

def special_u():
    table=[]
    a={0:Part((2,))}
    ax={0:Part((2,0))}
    b={1:S[1]}
    c={2:S[2]}
    z={2:Part((2,),0)}
    # First use V. Four common projections, two hitting A20, one hitting G.
    u=uspecial()
    terms={2:[],6:[],8:[],12:[],4:u[11],3:u[13],10:u[21]}
    table.append(cond(4,bs,6,[f for j,f in enumerate(u)if j not in (11,13,21)],terms))
    # Five SSS projections hit C1; only B0 of these is unconditional.
    # Remove two C1 binary rows in input 13, yielding two G inputs.
    u=mi.triangular21u()
    extra=[u[13][2:],[z],[a|z]]
    # The freed exponent B^1 must be kept on the two new rows.
    extra[1]=[b|z]
    extra[2]=[a|b|z]
    terms={4:[],2:extra[0],6:extra[1],8:extra[2],10:rescue()}
    table.append(cond(4,bs,0,[f for j,f in enumerate(u)if j!=13]+table,terms))
    # At LES the whole G branch is assigned to the last R.
    u=mi.triangular21u()
    u[4]=u[4][:2]
    u[8]=u[8][:1]
    u[9]=u[9][:1]
    u[12]=u[12][:3]
    u[13]=u[13][:2]
    new1=[ax|{2:Part((1,),0)},ax|b|{2:Part((1,),1)}]
    new2=[{0:Part((2,0,0))},{0:Part((2,0,1))}|b,{0:Part((2,0,2))}|b|c]
    terms={1:new1,2:[],3:new2}
    table.append(cond(4,bs,2,u+table,terms)+debt(3))
    # D3. Reassign A21 C1 from a full input to A20 C1.
    u=mi.triangular21u()
    short=u[10][:1]
    terms={1:rescue(),4:short,5:[ax|c]+debt(2)}
    table.append(cond(4,bs,5,[f for j,f in enumerate(u) if j!=10]+table,terms))
    table.append(regular(4,3,bs[4]+table,(1,)))
    table.append(regular(4,7,bs[4]+table))
    return table

def cross_v():
    table=[e.crossing(bs[6],[(8,tuple(range(26))),(11,tuple(range(26)))])[-1]]
    for j in (3,1):
        table.append(nr.receive_v(j,bs[j],table,check=lambda f:ensure(6,f)))
    table.append(regular(6,0,bs[6]+table,(4,)))
    table.append(regular(6,7,bs[6]+table))
    return table

def mixed(i):
    order=(5,0,1,7)if i==2 else (1,0,2,5)
    pool=bs[i][:-1]+[bs[i][-1]+debt(i-2)]
    pool.append(regular(i,order[0],pool,(1,4,5)))
    # SSS gives one always and one when the middle letter is shallow.
    # The complementary deep part uses the untouched fourth-depth branches.
    extra=hmore(i-1)
    # Swap the two deep coordinates and the corresponding signs.
    p=i-1
    w=(p+2)%3
    def flip(row):
        new={}
        for k,a in row.items():
            if k not in (p,w):new[k]=a;continue
            z=w if k==p else p
            v=list(a.word)
            for j,d in enumerate(v):
                if d!=2:
                    assert d==t.H[k]
                    v[j]=t.H[z]
                    break
            new[z]=Part(tuple(v),a.exit)
        return new
    second=[flip(r)for r in extra]
    alt=pool[:22]+pool[23:]
    pool.append(cond(i,bs,0,alt,{2:[],1:extra,3:second} if i==2 else {1:[],4:extra,5:second}))
    pool.append(regular(i,order[2],pool,(4,)if i==2 else (1,)))
    pool.append(regular(i,order[3],pool))
    return pool

def columns():
    out=[None]*8
    for i,order in ((0,((1,(1,4)),(5,(1,)),(7,()))),
                    (1,((4,()),)),(5,((1,()),)),
                    (7,((1,(2,4)),(5,(2,)),(3,())))):
        pool=bs[i].copy()
        for j,skip in order:pool.append(regular(i,j,pool,skip))
        out[i]=pool
    out[6]=bs[6]+cross_v()
    out[2]=mixed(2)
    out[3]=mixed(3)
    out[4]=bs[4]+special_u()
    return out

def assemble():
    cols=columns()
    rows=list(rawbase)
    debts=[[]for _ in range(4)]
    for i,pool in enumerate(cols):
        assert len(pool)==27
        for k,f in enumerate(pool[1:],1):
            for r in f:
                if max(r,default=0)<MARK:
                    rows.append(r|tag(i,k))
                else:
                    j=max(r)
                    debts[j-MARK].append({p:w for p,w in (r|tag(i,k)).items()if p!=j})
    return rows,debts
if __name__=='__main__':
    rows,debts=assemble()
    print([len(x)for x in debts],flush=True)
    print(t.inspect(rows+guards,DEG,cap),flush=True)

