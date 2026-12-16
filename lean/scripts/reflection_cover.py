"""Regenerate the reflection certificates in RefRowCert.lean.

This is a search tool only. Lean checks the proposed witnesses independently.
Run from the project root with Python 3.10 or later.
"""
import re
from bisect import bisect_left
from functools import cache
from math import factorial, isqrt
from pathlib import Path

ROOT = Path("LiebMasterReductionLean")
DATA = (ROOT / "CosetCertData.lean").read_text()
U = 10**12
R, F = zip(*[tuple(map(int, p)) for p in re.findall(
    r"\.leaf (\d+) (\d+)\)", DATA.split("def rTableTree")[0])])
TILT = [tuple(map(int, p)) for p in re.findall(
    r"\.leaf (\d+) (\d+) (\d+)\)", DATA.split("def tiltRefTree")[1])]
assert len(R) == 1351 and len(TILT) == 81


def ceil_div(a, b):
    return -(-a // b)


def up(a, b):
    return ceil_div(a * b, U)


def dn(a, b):
    return a * b // U


@cache
def log_bound(a, high):
    b = U
    e = a.bit_length() - b.bit_length()
    a <<= max(0, -e)
    b <<= max(0, e)
    if 7 * a < 5 * b:
        a, e = 2 * a, e - 1
    elif 7 * a > 10 * b:
        b, e = 2 * b, e + 1
    offset = e * (693147180800 if high == (e >= 0) else 693147180400)
    upper = high == (a >= b)
    div = ceil_div if upper else int.__floordiv__
    t = div(abs(a - b) * U, a + b)
    t2 = div(t * t, U)
    total, power = 0, t
    for n in range(1, 12, 2):
        total += 2 * div(power, n)
        power = div(power * t2, U)
    if upper:
        total += ceil_div(25 * power, 156)
    return offset + (total if a >= b else -total)


def neg_exp(z, high=False):
    t = z // 16 if high else ceil_div(z, 16)
    lo = hi = total = U
    for n in range(1, 11 if high else 10):
        lo, hi = dn(lo, t), up(hi, t)
        sign = (-1)**n
        v = sign * (hi if high == (sign == 1) else lo)
        total += ceil_div(v, factorial(n)) if high else v // factorial(n)
    total = max(0, total)
    for _ in range(4):
        total = (up if high else dn)(total, total)
    return total


@cache
def power_hi(a, n, d):
    z = ceil_div(n * log_bound(a, n >= 0), d)
    return neg_exp(-z, True) if z <= 0 else ceil_div(U * U, neg_exp(z))


def fits(q, x, y, z, bound):
    if q == 4:
        return 5 * (x*x + y*y) + 6*z*z <= 5 * bound*bound
    return (x*x*(1+isqrt(x)) + y*y*(1+isqrt(y)) +
            2*z*z*(1+isqrt(z))) <= bound*bound*isqrt(bound)


def both(q, x, y, z, h, k, bound):
    return (fits(q, x+h, y+ceil_div(h, 2), z+ceil_div(k, 2), bound)
            and fits(q, x+ceil_div(h, 2), y+h, z+k, bound))


def segments(s, t, p, h, top):
    mu = U + s // 2
    tri = isqrt(8*s**3 // (27*U))
    v = min(U, ceil_div(U**2, s),
            ceil_div(min(6*U-s, 4*(top-p))*U**2, s*s),
            ceil_div((4*(top-p)+tri)*t*t*U**2, (t*t+3*tri*U)*s*s))
    arg = ceil_div(v * (log_bound(mu, True) - U + ceil_div(U**2, mu)), U)
    b = max(isqrt((U+s)*U), dn(mu, neg_exp(arg))) - U
    y = isqrt(s*U//6)
    d = ceil_div((U+3*y)*(U-y)**3, U**3)
    f = min(U, ceil_div((p+d)*U, 2*p))
    a, l = power_hi(h, 6, 5), power_hi(h, 1, 5)
    o = min(U//2, ceil_div((6*U+t)*t, 6*p))
    X = ceil_div(a*f*f, U**2)
    Y = ceil_div(a*o*o, U**2)
    Z = min(Y, l)
    base = power_hi(5*U, -8, 25)
    B = up(up(base, l), power_hi(f, 61, 125))
    J = up(base, power_hi(p, -11, 250))
    if max(B, J) >= 12*U//10 or max(X, Y, Z) >= 50*U:
        return None
    if all(both(q, X, Y, Z, 0, 0, U) and
           both(q, 0, 0, 0, B, J, 82*U//100) for q in (4, 5)):
        return ".easy"

    @cache
    def tilted(n):
        e, z, w = TILT[n]
        return up(X, e), up(Y, e), up(Z, z), up(Z, w), neg_exp(ceil_div(n*f, 10))

    def attempt(i, j):
        diff = R[j] - b
        H, K = ceil_div(B*diff**2, U**2), ceil_div(J*diff**2, U**2)
        ks = []
        for q in (4, 5):
            for n in range(1 if f == U else 81):
                x, y, z, w, mul = tilted(n)
                if both(q, x, y, w if q == 4 else z, H, K, dn(F[i], mul)):
                    ks.append(n)
                    break
            else:
                return None
        return (i, j, *ks)

    start = bisect_left(R, b)
    for tenth in (7, 12, 24, 4, 30, 18):
        i = bisect_left(R, b + U*tenth//10)
        if i < len(R) and attempt(i, i) is None:
            return None
    ws = []
    i = start
    while i < len(R):
        witness = attempt(i, i)
        if witness is None:
            return None
        lo, hi = i, len(R)
        while lo + 1 < hi:
            mid = (lo + hi)//2
            test = attempt(i, mid)
            if test is None:
                hi = mid
            else:
                witness, lo = test, mid
        ws.append(witness)
        i = lo + 1
    return f".segs {start} {ws}"


@cache
def tree(s, t, lower, upper):
    tri = isqrt(ceil_div(8*t**3, 27*U)) + 1
    top = ceil_div((2*U+t)**2, 4*U) + tri
    p = max(lower, U+s//3, s, U+s-tri-ceil_div(t*t, 4*U))
    h = min(upper, top)
    if p > h:
        return ".empty"
    result = segments(s, t, p, h, top)
    if result:
        return result
    if max(t-s, upper-lower) <= 1:
        raise ValueError((s, t, lower, upper))
    if t-s >= upper-lower:
        m = (s+t)//2
        return f".splitS {m} ({tree(s,m,lower,upper)}) ({tree(m,t,lower,upper)})"
    m = (lower+upper)//2
    return f".splitP {m} ({tree(s,t,lower,m)}) ({tree(s,t,m,upper)})"



def emit(name, box, lines):
    """Check smaller subtrees separately, then prove each parent by composition."""
    s, t, lower, upper = box
    value = tree(*box)
    proof = "by decide +kernel"
    if len(value) > 5500 and value.startswith(".split"):
        if t-s >= upper-lower:
            m = (s+t)//2
            split, left, right = "splitS", (s,m,lower,upper), (m,t,lower,upper)
        else:
            m = (lower+upper)//2
            split, left, right = "splitP", (s,t,lower,m), (s,t,m,upper)
        emit(name+"L", left, lines)
        emit(name+"R", right, lines)
        value = f".{split} {m} {name}L {name}R"
        proof = (f"by\n  rw [{name}, checkRefTree, {name}L_cert, {name}R_cert]\n"
                 "  decide +kernel")
    lines.append(f"def {name} : RefTree := {value}\n"
                 f"theorem {name}_cert : checkRefTree {s} {t} {lower} {upper} {name} = true := {proof}")


if __name__ == "__main__":
    path = ROOT / "RefRowCert.lean"
    src = path.read_text()
    boxes = re.findall(r"checkRefTree (\d+) (\d+) (\d+) (\d+) refTree_(\d+) = true", src)
    assert len(boxes) == 15
    lines = []
    for *args, idx in boxes:
        emit(f"refTree_{idx}", tuple(map(int, args)), lines)
    start, end = src.index("def refTree_"), src.index("theorem r13_box_cover")
    path.write_text(src[:start] + "\n\n".join(lines) + "\n\n" + src[end:])
