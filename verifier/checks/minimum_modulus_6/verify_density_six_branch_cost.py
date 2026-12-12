"""Construct disjoint covers by allocating requested copies separately at each depth."""
from fractions import Fraction as F
from functools import lru_cache
from math import prod

from verify_density_six_weighted_arrows import Axis, ROOT, cost, projection
from verify_density_six_five_patches import (
    PATCHES, check_source_cuts, check_partition, check_depths,
)

CORE = (2, 3, 5, 7)
LIMIT = 60
PRIORITY = (17, 23, 13, 19, 11)


def construct(target, helpers, count, *, core=CORE):
    # Every path uses an axis at most once. This common denominator makes
    # each averaging step on a still unused axis an exact integer division.
    scale = prod(p-1 for p in core + helpers)
    @lru_cache(None)
    def base(axes):
        if not axes:
            return [(0, None), (scale, None)]
        result = [(float("inf"), None)] * (LIMIT+1)
        for p in axes:
            t = target.get(p, ROOT)
            other = tuple(i for i in axes if i != p)
            old = base(other)
            # (number of inputs per copy, relative weight per input, axis)
            bands = [(1, int(Axis(t.word[:d]).mass(p)/t.mass(p)), Axis(t.word[:d]))
                     for d in range(len(t.word), -1, -1)]
            bands.append((1, 1, t) if t.exit is not None else (p-1, 1, None))
            best = [(0, ())]
            for stride, weight, axis in bands:
                stop = min(LIMIT, len(best)-1 + (len(old)-1)//stride)
                best = [min((best[k-j][0] + weight*old[stride*j][0]//stride, best[k-j][1]+(j,))
                            for j in range(max(0,k+1-len(best)), min(k,(len(old)-1)//stride)+1))
                        for k in range(stop+1)]
            for k,(value,numbers) in enumerate(best):
                if value < result[k][0]:
                    result[k] = value, (p, tuple((axis,n) for (_,_,axis),n in zip(bands,numbers) if n))
        return [entry for entry in result if entry[1] is not None]

    @lru_cache(None)
    def free(axes,k):
        basic = base(core)
        best = (basic[k][0] if k<len(basic) else float("inf"), None)
        for p in axes:
            other = tuple(i for i in axes if i != p)
            for j in range(1, min(k,LIMIT//(p-1))+1):
                deeper = free(other,(p-1)*j)[0]
                if deeper == float("inf"):
                    continue
                assert deeper % (p-1) == 0
                value = free(other,k-j)[0] + deeper//(p-1)
                if value < best[0]:
                    best = value, (p,j)
        return best

    def attach(family,p,axis):
        return [leaf | {p:axis} for leaf in family]

    def groups(inputs,p,word):
        width = p-1
        assert len(inputs)%width == 0
        return [[leaf for j in range(width) for leaf in attach(inputs[i+j],p,Axis(word,j))]
                for i in range(0,len(inputs),width)]

    def emit_base(axes,k):
        if not k:
            return []
        if not axes:
            assert k == 1
            return [[{}]]
        p,allocation = base(axes)[k][1]
        other = tuple(i for i in axes if i != p)
        out = []
        for axis,n in allocation:
            if axis is None:
                children = emit_base(other,(p-1)*n)
                out.extend(groups(children,p,target.get(p,ROOT).word))
            else:
                out.extend(attach(v,p,axis) for v in emit_base(other,n))
        return out

    def emit_free(axes,k):
        choice = free(axes,k)[1]
        if choice is None:
            return emit_base(core,k)
        p,j = choice
        other = tuple(i for i in axes if i != p)
        return emit_free(other,k-j) + groups(emit_free(other,(p-1)*j),p,())

    assert free(helpers,count)[0] < float("inf")
    out = emit_free(helpers,count)
    assert len(out) == count
    target_mass = prod(a.mass(p) for p,a in target.items())
    assert sum(cost(rows) for rows in out)/target_mass == F(free(helpers,count)[0],scale)
    free.cache_clear()
    base.cache_clear()
    return out


def main():
    check_source_cuts()
    total = F(83,80)
    for i,(q,target,_,mass,_) in enumerate(PATCHES):
        assert q == PRIORITY[i]
        helpers = tuple(sorted(PRIORITY[i+1:] + (29,31,37,41,43)))
        inputs = construct(target,helpers,q-1)
        family = [leaf | {q: Axis((),j)} for j,rows in enumerate(inputs) for leaf in rows]
        axes = CORE + helpers + (q,)
        assert all(set(r)<=set(axes) and r[q].depths()==(1,None) for r in family)
        check_depths(family,axes)
        check_partition([projection(row,target) for row in family])
        assert mass == prod(a.mass(p) for p,a in target.items())
        relative = cost(family)/mass
        total -= (4-relative)*mass
        print(q, len(family), relative, flush=True)
    print("sum", total, float(total))
    assert total == F(1956074383641663377,1892707762176000000)
    assert total < F(103348,100000)


if __name__ == "__main__":
    main()
