"""Upward integer arithmetic and prime tables for the cyclotomic checks."""

from math import isqrt

SCALE = 10**30


def ceil_div(a, b):
    assert a >= 0 and b > 0
    return (a + b - 1) // b


def rational_u(a, b=1):
    return ceil_div(a * SCALE, b)


def multiply_u(a, b):
    return ceil_div(a * b, SCALE)


def power_u(a, exponent):
    result = SCALE
    while exponent:
        if exponent & 1:
            result = multiply_u(result, a)
        exponent //= 2
        if exponent:
            a = multiply_u(a, a)
    return result


def exp_u(x):
    """Upper-bound exp(x/SCALE), solely by integer inequalities.

    Reduce to 0 <= y <= 1/2, rounding y upward. Sum through degree 80.
    The omitted Taylor tail is <= the degree-80 term, since successive
    tail-term ratios are <= 1/2 and the first is <= (1/162) times it.
    All term recurrences and squarings round upward.
    """
    assert x >= 0
    squarings = 0
    while x > SCALE // 2:
        x = ceil_div(x, 2)
        squarings += 1
    term = total = SCALE
    for n in range(1, 81):
        term = ceil_div(term * x, SCALE * n)
        total += term
    total += term
    for _ in range(squarings):
        total = multiply_u(total, total)
    return total


def decimal_u(value, places=15):
    """Display an upper bound, again rounding upward."""
    assert 0 <= places <= 30
    rounded = ceil_div(value, 10 ** (30 - places))
    unit = 10**places
    return f"{rounded // unit}.{rounded % unit:0{places}d}"


def primes_up_to(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for q in range(2, isqrt(limit) + 1):
        if sieve[q]:
            start = q * q
            sieve[start : limit + 1 : q] = b"\x00" * (
                (limit - start) // q + 1
            )
    return [q for q in range(2, limit + 1) if sieve[q]]


def prime_divisors(n):
    factors = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            factors.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        factors.append(n)
    return factors


def add_norm_block(cost, product, norm, multiplicity):
    """Exact formula: cost += product*(v(norm)**g-1)/(3*norm-1)."""
    v = SCALE + rational_u(4 * (3 * norm - 1), 3 * (norm - 1) ** 2)
    block = power_u(v, multiplicity)
    cost += ceil_div(product * (block - SCALE), SCALE * (3 * norm - 1))
    product = multiply_u(product, block)
    return cost, product
