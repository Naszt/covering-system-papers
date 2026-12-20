"""Reproduce numerical sublemmas of section 6. Not a proof assistant.

Run without -O. The local branch programs use prescribed hypotheses;
the manuscript supplies the mathematical reductions to those hypotheses.
Each subprocess starts fresh so module settings cannot leak across branches.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import lcm
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
B=F('1.030933078776')

# Do not use the superseded d3_need32, d3_split48, absolute_3033 or flex
# entry points. Some modules also supply shared functions for corrected tests.
STAGES={
    'tails': 'tail p_tail88 joint88_tail joint88_support_tail joint88_prefix_tail joint14_tail extend19 nine_tail',
    'prefix': 'prefix trits mod30_v3 sharp packing balance without20 p_rigidity p_crt p_733 p_projection88',
    'positions': 'with20_prune d3_iia_trits d3_with56 d3_no32_repair need36 28_and_30',
    'odd24': 'd3_exact_depth d3_split_close d3_normal d3_normal224 d3_normal126 d3_normal216 d3_force64 d3_force112 d3_force45 d3_force105 d3_force75 d3_normal32rows d3_odd24_close',
    'no42': 'miss42_odd30 odd30_split36 odd30_need75 odd30_need84 odd30_need72 odd30_twenty odd30_even72 odd30_twenty_two odd30_rigid84 odd30_thirty_two odd30_five odd30_close',
    'even30': 'even30_first even30_without28 even30_nine even30_with28 even30_even84 even30_close even30_72B',
    'odd30': 'case30_start case30_45C case30_72B case30_need54 case30_core case30_need84 case30_odd84 case30_odd84_close case30_even84',
    'end': 'compare6',
}
STAGES={k:v.split() for k,v in STAGES.items()}

def partition():
    # Conditional on the forced moduli and the deletion bounds of section 6.
    # Equality modulo 6 is the full CRT intersection criterion for each pair.
    from math import gcd
    from itertools import combinations
    delta={18:F('.005421'),24:F(1,24)/F('9.95'),30:F(2,597)}
    assert F('.1116294108')*(1-F('.71018'))-F('.001418979')>B-1
    assert F('8.95')*F('.1116294108')<1
    assert (F(20287,28800)+F(1,18)-F('.71018'))/F('9.95')<delta[18]
    for a,b in combinations((18,24,30,42),2):
        assert gcd(a,b)==6 and F(1,lcm(a,b))>=delta[a]
    counts=Counter()
    for x,y,z in product(range(6),range(6),[None,*range(6)]):
        rows=[0,x,y]+([] if z is None else [z])
        if len(set(rows))<len(rows):
            counts['CRT']+=1
            continue
        # Disjoint tests in this order. Parity 0 is the parity of modulus 18.
        if x%2:
            case='odd24'
        elif z is not None and z%2:
            case='odd42'
        elif y%2 and z is None:
            case='no42'
        elif not y%2:
            assert z is None and {0,x%3,y%3}=={0,1,2}
            case='even30'
        else:
            assert z is not None and {0,x%3,z%3}=={0,1,2}
            case='odd30'
        counts[case]+=1
    assert sum(counts.values())==252
    assert counts==Counter(CRT=172,odd24=48,odd42=18,no42=6,even30=2,odd30=6)
    # 36 and 72 may coincide mod 9 but be disjoint mod 4.
    assert gcd(36,72)==36 and 18%9==0 and 18%4!=0
    print('Residue assignments modulo 6:',dict(counts),flush=True)

def bridge():
    # Check the threshold transfer without using binary floating point.
    T=F('.001734949')
    removed=F('.00090926')
    added=F('.000315')
    beta=F(22,25)
    gain=B-F('1.03026')
    assert T-removed+added==F('.001140689')
    assert removed-added>beta*gain
    for lam,v,bound in [('7.46','.72909','.73334'),('7.81','.72553','.72964'),
                        ('7.48','.72891','.73360'),('7.37','.73233','.73725'),
                        ('7.33','.73522','.74007')]:
        assert F(v)+F(lam)*gain>F(bound)
    assert F('1.030933078775084')+F(8,10**13)<B
    print('Threshold transfer OK',flush=True)

def path(name):
    return HERE/('reciprocal_min18_'+name+'.py')

def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('stages',nargs='*',help='all, audit, or one or more of: '+', '.join(STAGES))
    parser.add_argument('--verbose',action='store_true')
    args=parser.parse_args()
    selected=args.stages or ['all']
    if any(k not in ['all','audit',*STAGES] for k in selected):
        parser.error('Unknown stage')
    if len(selected)>1 and ('all' in selected or 'audit' in selected):
        parser.error('Use all or audit alone')
    names=[name for names in STAGES.values() for name in names]
    assert len(names)==len(set(names))
    for name in names:
        source=path(name).read_bytes()
        compile(source,str(path(name)),'exec')
        assert b'__main__' in source
    partition()
    bridge()
    if selected==['audit']:
        print('Audit only. No numerical sublemmas replayed.')
        return
    if selected==['all']:selected=list(STAGES)
    jobs=[(stage,n) for stage in selected for n in STAGES[stage]]
    for i,(stage,n) in enumerate(jobs,1):
        print(f'[{i}/{len(jobs)}] {stage}/{n}',flush=True)
        cmd=[sys.executable,'-B','-X','utf8',str(path(n))]
        if n=='joint14_tail':
            # Verify the amount removed from the old upper bound as well.
            cmd=[sys.executable,'-B','-X','utf8','-c',
                 'from reciprocal_min18_joint14_tail import main; main(check_prefix=True)']
        result=subprocess.run(cmd,cwd=HERE,stdout=None if args.verbose else subprocess.PIPE,
                              stderr=subprocess.STDOUT,encoding='utf8',errors='replace')
        if result.returncode:
            if result.stdout:print(result.stdout)
            raise SystemExit(f'Failed: {stage}/{n} (exit {result.returncode})')
    print(f'Completed {len(jobs)} numerical checks: {", ".join(selected)}')

if __name__=='__main__':
    main()
