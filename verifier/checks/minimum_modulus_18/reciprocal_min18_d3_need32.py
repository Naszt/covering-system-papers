"""Exact integer/Fraction verification proving 32 is mandatory in D3 Case IIb.

Derived from reciprocal_min18_with20_prune.py without modifying any original files.
Reuses certified beta=22/25 tail bound (M + E_over + E_inf < 0.002108) from
reciprocal_min18_p_tail88.py.

Under S <= B = 1.030933078776, if 24 is not in parity 0, then by
reciprocal_min18_with20_prune.py the only remaining subcase is D3 Case IIb:
  18, 30, 42 in parity 0 (distinct mod 3); 20, 40 in h=1; 24 in h=3;
  36 in parity 0; 48 not in parity 0; 56 absent.

This script proves that 32 MUST appear (hence in 3_b, i.e., h=3 and mod 8 != 24)
by ruling out (32 absent) completely across the 6 leaves formed by branching on
{64, 112, 128, 224} in 3_b:
  - L1a: 64, 112, 224 present  (all combinations S > 1.030941 > B)
  - L1b: 64, 112 present, 224 absent (S > 1.031179 > B)
  - L2 : 64 present, 112 absent (S > 1.031095 > B)
  - L3 : 64 absent, 112, 128 present (S > 1.031373 > B)
  - L4 : 64, 128 absent, 112 present (S > 1.031146 > B)
  - L5 : 64, 112 absent, 128 present (S > 1.031450 > B)
  - L6 : 64, 112, 128 all absent (S > 1.031176 > B)
"""
from fractions import Fraction as F
from reciprocal_min18_p_projection88 import beta, plans, prices
from reciprocal_min18_with20_prune import B_EXCESS, TAIL_ERR, check_front, eval_fee


def worst_round2_bound(price, v733, extra_3b_rows, m2_extra, ov_extra, round_stage=2):
    """Minimum (S_lb - 1) over all allowed combinations of (96, 72, 144, 60, 84).
    round_stage=1: uses {45, 72, 80, 84, 90, 96, 100} (no 75, 126, 144, 162).
    round_stage=2: full set including {75, 126, 144, 162}.
    """
    base_9 = [
        (18, 0, 0), (30, 0, 1), (42, 0, 2), (36, 0, 6), (54, 0, 3),
        (20, 1, 0), (40, 1, 0), (24, 3, 1), (48, 3, 2),
    ]
    worst = F(1)
    p144_opts = ('even_h2', '3a') if round_stage == 2 else ('none',)
    for a96 in (0, 2):
        for p72 in ('even_h2', '3a'):
            for p144 in p144_opts:
                for p60 in ('h1', 'even'):
                    for p84 in ('even', '3a'):
                        rows = list(base_9) + list(extra_3b_rows) + [
                            (80, 1, 0), (100, 1, 0), (96, 3, a96), (45, 0, 2),
                        ]
                        m2 = {40: 4, 80: 4, 96: 8, **m2_extra}
                        m3 = {}
                        ov = [(45, 42, 630), (45, 48, 720)] + [
                            p for p in ov_extra if (round_stage == 2 or p[0] != 75)
                        ]
                        if round_stage == 2:
                            rows += [(75, 0, 2), (90, 0, 1), (126, 0, 2), (162, 0, 3)]
                            m3[90] = 3
                            m3[126] = 3
                            m3[162] = 9
                            ov += [(45, 126, 630), (75, 42, 1050), (75, 48, 1200), (75, 126, 3150)]
                        if a96 == 2:
                            ov.append((45, 96, 1440))
                            if round_stage == 2:
                                ov.append((75, 96, 2400))
                        if p72 == 'even_h2':
                            rows.append((72, 2, 6)); m2[72] = 4; m3[72] = 9
                        else:
                            rows.append((72, 3, 0)); m2[72] = 8; m3[72] = 3
                        if p144 == 'even_h2':
                            rows.append((144, 2, 6)); m2[144] = 4; m3[144] = 9
                        elif p144 == '3a':
                            rows.append((144, 3, 0)); m2[144] = 8; m3[144] = 3
                        if p60 == 'h1':
                            rows.append((60, 1, 0)); m3[60] = 1
                        else:
                            rows.append((60, 0, 1)); m2[60] = 2; m3[60] = 3
                        if p84 == 'even':
                            rows.append((84, 0, 2)); m2[84] = 2; m3[84] = 3
                            ov.append((45, 84, 1260))
                            if round_stage == 2:
                                ov.append((75, 84, 2100))
                        else:
                            rows.append((84, 3, 0)); m2[84] = 4; m3[84] = 3
                        fee = eval_fee(price, rows, overlap_pairs=ov, max_2pow=m2, max_3pow=m3)
                        bound = ((1 - beta) * (1 - v733) - fee - TAIL_ERR) / beta
                        if bound < worst:
                            worst = bound
    return worst


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    assert sum(t for t, _, _ in plans) == 10**8 and beta == F(22, 25)
    assert beta > (1 - beta) * F('7.33')
    price = prices()
    lim0 = F(7059, 10000)

    # Common setup for D3 Case IIb with 32 absent:
    fx_base = [(20, 2, 1), (24, 1, 3), (56, 4, -1), (40, 2, 1), (32, 0, -1)]

    # Step 1: Common Round 0 rigidity (cap=995) valid for ALL subcases of (32 absent):
    # 48, 54, 60 are mandatory; 48 in 3_a (not h=1, not even); 54 in parity 0.
    check_front(995, 'D3', lim0, fix_extra=fx_base, omit=48, reserve_48_odd=True)
    check_front(995, 'D3', lim0, fix_extra=fx_base + [(48, 1, 1)], reserve_48_odd=True)
    fx_48 = fx_base + [(48, 1, 3)]
    check_front(995, 'D3', lim0, fix_extra=fx_48, omit=54)
    check_front(995, 'D3', lim0, fix_extra=fx_48, force_odd_b=(1, 54))
    check_front(995, 'D3', lim0, fix_extra=fx_48, omit=60)
    print("[1/4] Common Round 0 rigidity verified (48 in 3_a, 54 even, 60 present).")

    # Helper to verify bootstrap chain on a leaf:
    # Given Round 0 fee -> v_lb0 -> verify Round 1 omits & forced positions at lim1 < v_lb0 ->
    # then if needed Round 1 fee (without 144,162) -> v_lb1 -> verify 144,162 at lim2 < v_lb1.
    base_9 = [
        (18, 0, 0), (30, 0, 1), (42, 0, 2), (36, 0, 6), (54, 0, 3),
        (20, 1, 0), (40, 1, 0), (24, 3, 1), (48, 3, 2),
    ]

    def verify_leaf_bootstrap(tag, fx_leaf, v733_exact, r0_3b, m2_r0, r1_3b, m2_r1, ov_r1):
        check_front(833, 'D3', v733_exact, fix_extra=fx_leaf)
        # Round 0 lower bound on V_733:
        fee0 = eval_fee(price, base_9 + r0_3b, max_2pow={36: 2, 40: 4, **m2_r0})
        v_lb0 = 1 - (beta * B_EXCESS + fee0 + TAIL_ERR) / (1 - beta)
        lim1 = F(int(v_lb0 * 10000), 10000)
        assert v_lb0 > lim1
        # Round 1: lock (45, 72, 80, 84, 96, 100) at lim1 < v_lb0:
        for m in (45, 72, 80, 84, 96, 100):
            check_front(833, 'D3', lim1, fix_extra=fx_leaf, omit=m)
        check_front(833, 'D3', lim1, fix_extra=fx_leaf + [(60, 3, 3)])
        check_front(833, 'D3', lim1, fix_extra=fx_leaf + [(72, 1, 1)])
        check_front(833, 'D3', lim1, fix_extra=fx_leaf + [(84, 5, 1)])

        # Check if Round 1 already kills the leaf or gives Round 2 bound:
        b1 = worst_round2_bound(price, v733_exact, r1_3b, m2_r1, ov_r1, round_stage=1)
        if b1 > B_EXCESS:
            print(f"  [{tag}] KILLED in Round 1: worst S > {float(1 + b1):.6f} > B")
            return
        v_lb1 = v733_exact - (B_EXCESS - b1) * beta / (1 - beta)
        lim2 = F(int(v_lb1 * 10000), 10000)
        assert v_lb1 > lim2
        for m in (75, 90, 126, 144, 162):
            check_front(833, 'D3', lim2, fix_extra=fx_leaf, omit=m)
        check_front(833, 'D3', lim2, fix_extra=fx_leaf + [(144, 1, 1)])
        check_front(833, 'D3', lim2, fix_extra=fx_leaf, force_odd_b=(3, 90))
        check_front(833, 'D3', lim2, fix_extra=fx_leaf, force_odd_b=(5, 126))
        check_front(833, 'D3', lim2, fix_extra=fx_leaf, force_odd_b=(1, 162))
        b2 = worst_round2_bound(price, v733_exact, r1_3b, m2_r1, ov_r1, round_stage=2)
        assert b2 > B_EXCESS, f"{tag}: b2={float(1 + b2):.6f} <= B"
        print(f"  [{tag}] KILLED in Round 2: worst S > {float(1 + b2):.6f} > B")

    # Step 2: 64 present leaves (L1a_7m16, L1a_15m16, L1b, L2)
    print("[2/4] Verifying 64-present leaves (L1a, L1b, L2)...")
    ov64 = [(45, 64, 2880), (75, 64, 4800)]
    ov112 = [(45, 112, 5040), (75, 112, 8400)]
    ov224 = [(45, 224, 10080), (75, 224, 16800)]

    # L1a: 64, 112, 224 present. In 3_b, 64 (7 mod 16) and 112 (15 mod 16) are disjoint mod 16.
    # If 224 is 7 mod 16, it must be disjoint from 64 mod 32 => 64=(7,0) mod 32, 224=(23,0) mod 32!
    # If 224 is 15 mod 16, it is disjoint from 112 mod 7 => 224=(15,0) mod 16.
    verify_leaf_bootstrap(
        "L1a (224=7m16, 64/224 split mod 32)",
        fx_48, F(11725841, 16128000),
        [(64, 7, 0), (112, 15, 0)], {64: 16, 112: 16},
        [(64, 7, 0), (112, 15, 0), (224, 23, 0)], {64: 32, 112: 16, 224: 32},
        ov64 + ov112 + ov224,
    )
    verify_leaf_bootstrap(
        "L1a (224=15m16)",
        fx_48, F(11725841, 16128000),
        [(64, 7, 0), (112, 15, 0)], {64: 16, 112: 16},
        [(64, 7, 0), (112, 15, 0), (224, 15, 0)], {64: 16, 112: 16, 224: 16},
        ov64 + ov112 + ov224,
    )
    verify_leaf_bootstrap(
        "L1b (64,112 in, 224 out)",
        fx_48 + [(224, 4, -1)], F(11688827, 16128000),
        [(64, 7, 0), (112, 15, 0)], {64: 16, 112: 16},
        [(64, 7, 0), (112, 15, 0)], {64: 16, 112: 16},
        ov64 + ov112,
    )
    verify_leaf_bootstrap(
        "L2  (64 in, 112 out)",
        fx_48 + [(112, 4, -1)], F(11651813, 16128000),
        [(64, 7, 0)], {64: 8},
        [(64, 7, 0)], {64: 8},
        ov64,
    )

    # Step 3: 64 absent, 112 present leaves (L3, L4)
    print("[3/4] Verifying 64-absent, 112-present leaves (L3, L4)...")
    ov128 = [(45, 128, 5760), (75, 128, 9600)]
    fx_no64 = fx_48 + [(64, 0, -1)]
    verify_leaf_bootstrap(
        "L3  (64 out, 112,128 in)",
        fx_no64, F(23280049, 32256000),
        [(112, 15, 0), (128, 7, 0)], {112: 16, 128: 16},
        [(112, 15, 0), (128, 7, 0)], {112: 16, 128: 16},
        ov112 + ov128,
    )
    verify_leaf_bootstrap(
        "L4  (64,128 out, 112 in)",
        fx_no64 + [(128, 0, -1)], F(9277693, 12902400),
        [(112, 7, 0)], {112: 8},
        [(112, 7, 0)], {112: 8},
        ov112,
    )

    # Step 4: 64, 112 absent leaves (L5, L6)
    print("[4/4] Verifying 64,112-absent leaves (L5, L6)...")
    fx_no64_112 = fx_no64 + [(112, 4, -1)]
    verify_leaf_bootstrap(
        "L5  (64,112 out, 128 in)",
        fx_no64_112, F(23131993, 32256000),
        [(128, 7, 0)], {128: 8},
        [(128, 7, 0)], {128: 8},
        ov128,
    )
    verify_leaf_bootstrap(
        "L6  (64,112,128 all out)",
        fx_no64_112 + [(128, 0, -1)], F(46092353, 64512000),
        [], {},
        [], {},
        [],
    )
    print("ALL ASSERTIONS PASSED.")


if __name__ == '__main__':
    main()
