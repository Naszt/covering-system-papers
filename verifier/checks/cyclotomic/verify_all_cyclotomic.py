"""Complete certificate: n > 1000, n not a power of two => no distinct cover.

Integer-only upward arithmetic is used throughout. Rebuilds and runs the
finite C++ checker, then verifies every residual case and all analytic
constants. Run with Python 3 and a C++17 compiler (g++).
"""

import json
import os
import shutil
import subprocess
from math import gcd
from pathlib import Path
from tempfile import TemporaryDirectory

from upper_arithmetic import (
    SCALE, add_norm_block, ceil_div, decimal_u, exp_u, multiply_u,
    prime_divisors, rational_u,
)
from verify_general_cyclotomic import multiplicative_order, phi

FOLDER = Path(__file__).resolve().parent


def all_wheel_constants():
    K = 2100
    rows = []
    step_cache = {}
    for r in range(210):
        d = gcd(r, 210)
        numerator, denominator = phi(d), d
        period = 210 // d
        count = 48 // phi(d)
        assert sum(gcd(r*k+1, 210) == 1 for k in range(1, period+1)) == count
        assert 35 * 4 * numerator * count == 32 * denominator * period
        if d not in step_cache:
            step_cache[d] = [0] + [
                exp_u(rational_u(4*numerator, denominator*k))
                for k in range(1, K+1)
            ]
        product, partial = SCALE, 0
        for k in range(1, K+1):
            if gcd(r*k+1, 210) == 1:
                product = multiply_u(product, step_cache[d][k])
                partial += ceil_div(product*numerator, denominator*k*k)
        tail = multiply_u(product, exp_u(rational_u(4*numerator*count, denominator*K)))
        tail = multiply_u(tail, rational_u(35*count, 3*period*K) + rational_u(count, K*K))
        tail = multiply_u(tail, rational_u(numerator, denominator))
        upper = partial + tail
        assert upper < 19*SCALE
        rows.append({"r": r, "weighted_C_upper": decimal_u(upper)})
    # Select the largest decimal numerically, without binary floating point.
    worst = max(rows, key=lambda row: int(row["weighted_C_upper"].replace('.', '')))
    return {"residue_classes_checked": 210, "worst": worst, "rows": rows}


def analytic_constants():
    assert 210**3 < 10_000_000
    assert 3162**2 < 10_000_000
    assert exp_u(rational_u(2)) < rational_u(15, 2)
    assert exp_u(rational_u(22, 3)) < 1531*SCALE
    # q=3 gives 1/3 exactly; q=4 and q=5 are the remaining small norms.
    for q, g in ((4, 1), (5, 2)):
        cost, _ = add_norm_block(0, SCALE, q, g)
        assert cost < rational_u(1, 3)
    # q>=7: (exp(2)-1)/(3*q-1) < (15/2-1)/20 =13/40 <1/3.
    assert rational_u(13, 40) < rational_u(1, 3)
    upper = rational_u(1, 3) + multiply_u(
        rational_u(4*1531, 3),
        rational_u(1, 3162) + rational_u(58, 3*10_000_000),
    )
    assert upper < rational_u(983, 1000)
    return {
        "threshold": 10_000_000,
        "exp_22_over_3_upper": decimal_u(exp_u(rational_u(22, 3))),
        "all_n_at_least_threshold_upper": decimal_u(upper),
    }


def pow_capped(base, exponent, cap):
    result = 1
    while exponent:
        if exponent & 1:
            result = min(cap, result * base)
        exponent //= 2
        if exponent:
            base = min(cap, base * base)
    return result


def exact_exception_certificate(n):
    cap = 10**20
    blocks = []
    for p in sorted(set(prime_divisors(n)) | {2, 3, 5, 7}):
        m = n
        while m % p == 0:
            m //= p
        f = multiplicative_order(p, m)
        assert phi(m) % f == 0
        norm_lower = pow_capped(p, f, cap)
        blocks.append((norm_lower, phi(m)//f))
    cost, product = 0, SCALE
    for q, g in sorted(blocks):
        # Replacing a norm by a smaller number increases both block quantities.
        cost, product = add_norm_block(cost, product, q, g)
    ordinary = multiply_u(product, rational_u(76, 3*n))
    upper = cost + ordinary
    assert upper < SCALE, (n, decimal_u(upper))
    return upper, {
        "n": n, "exception_cost_upper": decimal_u(cost),
        "ordinary_cost_upper": decimal_u(ordinary),
        "total_upper": decimal_u(upper),
    }


def run_finite_check(workdir):
    # Table entry j is an upper bound for exp(j/256), scaled by 10^12.
    table = [ceil_div(exp_u(rational_u(j, 256)), 10**18) for j in range(4097)]
    table_path = workdir / "exponential_upper_table.txt"
    table_path.write_text("\n".join(map(str, table)) + "\n", encoding="ascii")
    compiler = shutil.which("g++")
    if compiler is None:
        raise RuntimeError("A C++17 compiler named g++ is required")
    executable = "verify_large_finite.exe" if os.name == "nt" else "verify_large_finite"
    command = [compiler, "-std=c++17", "-O3"]
    if os.name == "nt":
        command.append("-static")
    command += [str(FOLDER / "verify_large_finite.cpp"), "-o", executable]
    subprocess.run(command, cwd=workdir, check=True)
    subprocess.run(
        [str(workdir/executable), "exponential_upper_table.txt",
         "residual_conductors.txt", "large_finite_summary.json"],
        cwd=workdir, check=True,
    )
    summary = json.loads((workdir/"large_finite_summary.json").read_text())
    residual = list(map(int, (workdir/"residual_conductors.txt").read_text().split()))
    assert residual == sorted(set(residual))
    assert len(residual) == summary["residual_cases"]
    assert (summary["coarse_passes"] + summary["residual_cases"]
            + summary["even_conductor_reductions"] + summary["excluded_powers_of_two"]
            == 10_000_000 - 501)
    assert summary["largest_accepted_upper_integer"] < 10**12
    worst = (0, 0)
    for n in residual:
        assert 501 <= n < 10_000_000 and n % 4 != 2 and n & (n-1)
        upper, _ = exact_exception_certificate(n)
        worst = max(worst, (upper, n))
    return {
        "coarse_check": summary,
        "residuals_checked": len(residual),
        "worst_residual_n": worst[1],
        "worst_residual_upper": decimal_u(worst[0]),
    }


def main():
    wheel = all_wheel_constants()
    large = analytic_constants()
    with TemporaryDirectory(prefix="cyclotomic-") as workdir:
        finite = run_finite_check(Path(workdir))
    print("PASS: every n>1000 except powers of two.")
    print("General wheel upper:", wheel["worst"])
    print("All n>=10^7 upper:", large["all_n_at_least_threshold_upper"])
    print("Residual cases checked:", finite["residuals_checked"])
    print("Worst residual:", finite["worst_residual_n"], finite["worst_residual_upper"])


if __name__ == "__main__":
    main()
