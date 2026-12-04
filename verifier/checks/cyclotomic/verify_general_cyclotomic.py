"""Certify the full cyclotomic range n <= 1000 using upward arithmetic."""

from fractions import Fraction
from math import gcd, isqrt

from upper_arithmetic import (
    SCALE, add_norm_block, ceil_div, decimal_u, exp_u, multiply_u,
    prime_divisors, primes_up_to, rational_u,
)


def phi(n):
    result = n
    for p in prime_divisors(n):
        result = result // p * (p - 1)
    return result


def multiplicative_order(q, m):
    if m == 1:
        return 1
    assert gcd(q, m) == 1
    order = phi(m)
    for r in prime_divisors(order):
        while order % r == 0 and pow(q, order // r, m) == 1:
            order //= r
    assert pow(q, order, m) == 1
    assert all(pow(q, order // r, m) != 1 for r in prime_divisors(order))
    return order


def blocks_for(n, cutoff, primes):
    assert n <= cutoff
    exceptions = set(prime_divisors(n)) | {2, 3, 5, 7}
    small, late = [], []
    for q in primes:
        if q > cutoff:
            break
        m = n
        while m % q == 0:
            m //= q
        if m == 1:
            f = 1
        elif q % m == 1:
            f = 1
        elif q * q > cutoff and q not in exceptions:
            continue
        else:
            f = multiplicative_order(q, m)
        norm = q**f
        g = phi(m) // f
        assert g * f == phi(m)
        if norm <= cutoff:
            small.append((norm, g))
        elif q in exceptions:
            late.append((norm, g))
    return sorted(small), sorted(late)


def normalized_tail(n, cutoff):
    degree = phi(n)
    K = (cutoff - 1) // n
    period = 210 // gcd(n, 210)
    count = sum(gcd(n * k + 1, 210) == 1 for k in range(1, period + 1))
    denominator = n * period - 4 * degree * count
    assert K > 0 and denominator > 0
    assert 35 * 4 * degree * count <= 32 * n * period
    result = rational_u(4 * degree, 3 * n * n)
    result = multiply_u(result, exp_u(rational_u(4 * degree * count, n * K)))
    return multiply_u(
        result,
        rational_u(count * n, denominator * K) + rational_u(count, K * K),
    )


def constant_certificate(n, cutoff, primes):
    small, late = blocks_for(n, cutoff, primes)
    cost, product = 0, SCALE
    for norm, g in small + late:
        cost, product = add_norm_block(cost, product, norm, g)
    tail = multiply_u(product, normalized_tail(n, cutoff))
    return cost + tail, {
        "n": n, "method": "delta=1/4", "cutoff": cutoff,
        "processed_upper": decimal_u(cost), "tail_upper": decimal_u(tail),
        "total_upper": decimal_u(cost + tail),
    }


def sqrt_u(x):
    root = isqrt(x * SCALE)
    return root if root * root == x * SCALE else root + 1


def optimized_step(q, future):
    radical = sqrt_u(SCALE + 4 * (3 * q - 1) * future)
    return future + ceil_div((SCALE + radical) ** 2, 4 * (q - 1) ** 2 * SCALE)


def two_pure_uniform_certificate(n, cutoff, primes):
    small, late = blocks_for(n, cutoff, primes)
    assert n == 12 and small[:2] == [(4, 1), (9, 1)]
    # Condition each of the first two coordinates off its pure-power classes.
    # Remaining classes supported there have both exponents positive: mass <=1/14.
    # The second-moment prefix factor is (17/6)*(41/28)=697/168.
    cost, product = rational_u(1, 14), rational_u(697, 168)
    for norm, g in small[2:] + late:
        cost, product = add_norm_block(cost, product, norm, g)
    tail = multiply_u(product, normalized_tail(n, cutoff))
    upper = cost + tail
    assert upper < rational_u(996025, 1000000)

    # The unconditioned all-quarter formula cannot work for n=12: an exact
    # finite partial sum already exceeds 1, irrespective of its infinite tail.
    raw_cost, raw_product = Fraction(0), Fraction(1)
    for norm, g in small:
        if norm > 877:
            break
        v = 1 + Fraction(4*(3*norm-1), 3*(norm-1)**2)
        raw_cost += raw_product*(v**g-1)/(3*norm-1)
        raw_product *= v**g
    assert raw_cost > Fraction(10001, 10000)
    return upper, {
        "n": n, "method": "two pure-power conditions + delta=1/4 thereafter",
        "conditioned_norms": [4, 9], "cutoff": cutoff,
        "low_block_cost_upper": "1/14", "prefix_factor": "697/168",
        "processed_upper": decimal_u(cost), "tail_upper": decimal_u(tail),
        "total_upper": decimal_u(upper),
        "raw_quarter_partial_sum_through_norm_877": "strictly greater than 10001/10000",
    }


def odd_wheel_certificate():
    K = 2100
    rows = []
    for r in range(1, 210, 2):
        d = gcd(r, 210)
        numerator, denominator = phi(d), d
        period = 210 // d
        count = 48 // phi(d)
        assert sum(gcd(r * k + 1, 210) == 1 for k in range(1, period + 1)) == count
        # gamma0=phi(d)/d; 4*gamma0*theta=32/35.
        assert 35 * 4 * numerator * count == 32 * denominator * period
        product, partial = SCALE, 0
        for k in range(1, K + 1):
            if gcd(r * k + 1, 210) == 1:
                product = multiply_u(product, exp_u(rational_u(4 * numerator, denominator * k)))
                partial += ceil_div(product * numerator, denominator * k * k)
        tail = multiply_u(product, exp_u(rational_u(4 * numerator * count, denominator * K)))
        tail = multiply_u(tail, rational_u(35 * count, 3 * period * K) + rational_u(count, K*K))
        tail = multiply_u(tail, rational_u(numerator, denominator))
        upper = partial + tail
        assert upper < 10 * SCALE
        rows.append((upper, r))
    assert len(rows) == 105
    assert 1000**4 > 210**5  # log(210)/log(n+1)<4/5 for n>=2100.
    assert exp_u(rational_u(16, 5)) < 25 * SCALE
    large_upper = rational_u(1, 3) + rational_u(12100, 9 * 2100)
    assert large_upper < rational_u(974, 1000)
    worst, residue = max(rows)
    return {
        "odd_residues_checked": 105, "worst_residue": residue,
        "weighted_C_upper": decimal_u(worst),
        "odd_prime_powers_at_least_2100_upper": decimal_u(large_upper),
    }


def main():
    primes = primes_up_to(1_000_000)
    odd_wheel = odd_wheel_certificate()
    canonical = {n // 2 if n % 4 == 2 else n for n in range(1, 1001)}
    targets = {n for n in canonical if n & (n - 1) and n != 3}
    extra_prime_powers = set()
    for p in primes:
        if p == 2:
            continue
        if p * p >= 2100:
            break
        n = p * p
        while n < 2100:
            extra_prime_powers.add(n)
            n *= p
    targets |= extra_prime_powers
    rows = []
    for n in sorted(targets):
        if n == 12:
            upper, row = two_pure_uniform_certificate(n, 1_000_000, primes)
        else:
            upper, row = constant_certificate(n, 100_000, primes)
            if upper >= SCALE:
                upper, row = constant_certificate(n, 1_000_000, primes)
        assert upper < SCALE, (n, row)
        rows.append(row)
    worst = max(
        (row for row in rows if 13 <= row["n"] <= 1000),
        key=lambda row: Fraction(row["total_upper"]),
    )
    assert Fraction(worst["total_upper"]) < Fraction("0.645847")
    print("PASS. Finite conductors checked:", len(rows))
    print("Worst canonical conductor from 13 to 1000:",
          worst["n"], worst["total_upper"])
    print("Odd-wheel certificate:", odd_wheel)
    for row in rows:
        if row['n'] in (9, 12, 15, 20, 21, 24, 27, 36, 1000):
            print(row)


if __name__ == "__main__":
    main()
