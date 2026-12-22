"""Verify two inequalities for the integral-slope cubic of OEIS A066023.

Only Python 3.10+ and its standard library are needed. All calculations
use integers or exact fractions. See CubicBounds.md for the proof.
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from math import isqrt

CUTOFF = 10**8


def check(condition):
    if not condition:
        raise ArithmeticError("Certificate check failed")


def cubic(x, t):
    n = x - 1
    return 7*t*(t-1)*(t+x-2) - 6*((n**7 + 1)//x)


def finite_check():
    """Bit j represents X=7(j+1). Discard only impossible residues."""
    length = CUTOFF // 7
    bits = (1 << length) - 1
    for p in range(5, 220):
        if p == 7 or any(p % q == 0 for q in range(2, isqrt(p)+1)):
            continue
        # Use the polynomial form of F even if X vanishes modulo p.
        period = 0
        for j in range(p):
            x = (7*(j+1)) % p
            rhs = 6*sum((1-x)**i for i in range(7)) % p
            if any(7*t*(t-1)*(t+x-2) % p == rhs for t in range(p)):
                period |= 1 << j
        # p bytes encode eight complete periods of p bits.
        block = sum(period << (p*k) for k in range(8)).to_bytes(p, "little")
        bits &= int.from_bytes(block*((length+8*p-1)//(8*p)), "little")
        if bits.bit_count() < 100:
            break
    left = bits.bit_count()
    while bits:
        flag = bits & -bits
        bits ^= flag
        x = 7*flag.bit_length()
        n = x-1
        lo, hi = 2, n*n-n
        while lo <= hi:
            t = (lo+hi)//2
            val = cubic(x,t)
            check(val != 0)
            if val > 0:
                hi = t-1
            else:
                lo = t+1
    print(f"X <= {CUTOFF} checked, {length} multiples of 7, "
          f"{left} binary searches, no admissible solution")


# Terms (i,j): coefficient of X**i * T**j in
# G = 7 T(T-1)(T+X-2) - 6 sum((1-X)**i for i in range(7)).
G = {(0,3):7, (0,2):-21, (0,1):14, (0,0):-42, (1,2):7, (1,1):-7,
     (1,0):126, (2,0):-210, (3,0):210, (4,0):-126, (5,0):42, (6,0):-6}


def check_cubic():
    check(all(0 <= i <= 6 and 0 <= j <= 3 for i,j in G))
    # Seven by four distinct inputs suffice for bidegree (6,3).
    for x in range(1,8):
        for t in range(4):
            check(sum(z*x**i*t**j for (i,j),z in G.items()) == cubic(x,t))


@cache
def in_basis(s, power):
    """Express T**power as a sum of D**j T**r, 0 <= r < s."""
    if power < s:
        return {(0, power): 1}
    # T = D+3 for s=1, and T**2 = D-2 for s=2.
    terms = defaultdict(int)
    for (j, r), z in in_basis(s, power-s).items():
        terms[j+1, r] += z
        terms[j, r] += (3 if s == 1 else -2)*z
    return dict(terms)


def expand(s, k, poly, multiplier):
    """Multiply poly by X**a D**b T**c and discard (X,D)**k."""
    a,b,c = multiplier
    col = defaultdict(int)
    for (i,e), z in poly.items():
        for (j,r), coeff in in_basis(s, e+c).items():
            if a+i+b+j < k:
                col[a+i,b+j,r] += z*coeff
    return {p:v for p,v in col.items() if v}


def sub_scaled(row, factor, pivot):
    for i, x in pivot.items():
        val = row.get(i, 0) - factor*x
        if val:
            row[i] = val
        else:
            row.pop(i, None)



def verify_identity(s,k,h):
    """Reconstruct B with integer coefficients and check H-BG in (X,D)^k."""
    residual = expand(s,k,h,(0,0,0))
    for i in range(k-1):
        for j in range(1,k-i):
            a = residual.get((i,j,0),0)
            if s == 1:
                # G(0,T)/D = 7(T**2+2), which is 77 modulo D = T-3.
                nums, den = (a,), 77
            else:
                # G(0,T)/D = 7(T-3). Invert multiplication by this
                # expression in the basis (1,T) modulo T**2+2.
                b = residual.get((i,j,1),0)
                nums, den = (-21*a+14*b, -7*a-21*b), 539
            for r,num in enumerate(nums):
                check(num % den == 0)
                sub_scaled(residual,num//den,expand(s,k,G,(i,j-1,r)))
    check(not residual)


def verify_rectangle(h,d,k,bound):
    """Bound H/X**d term by term on the real interval proved in the note."""
    a = Q(949914251592996,10**15)
    b = a + Q(1,10**15)
    check(a**3 < Q(6,7) < b**3)
    v0, v1 = a - Q(4,CUTOFF), b
    check(0 < v0 < v1 < 1)
    lo = hi = Q(0)
    for (i,r), z in h.items():
        e = d-i-2*r
        check(e >= 0)
        left = 0 if e else z*v0**r
        right = z*v1**r / (CUTOFF**e)
        lo += min(left,right)
        hi += max(left,right)
    check(lo > 0 or hi < 0)
    check(max(abs(lo),abs(hi)) < bound**(k-d))


def verify(s,d,k,bound,rows):
    check(len(rows) == 3)
    check(all(len(row) == d-2*r+1 for r,row in enumerate(rows)))
    h = {(i,r):z for r,row in enumerate(rows) for i,z in enumerate(row)}
    verify_identity(s,k,h)
    verify_rectangle(h,d,k,bound)
    name = "A" if s == 1 else "C"
    other = "C" if s == 1 else "A"
    print(f"{name}^{k} divides H, 0 < |H| < {bound}^{k-d} X^{d}")
    print(f"X < {bound} {other}^{k//(k-d)}")


# H = sum rows[r][i] * X**i * T**r. Coefficients are in ascending order.

LINEAR = [
    [
        -20301988576003484648893065240,
        150411696216237411350600528799,
        1112921961341268718564631733957,
        -3469849102140326766062318783184,
        5398546694240852469855091200360,
        -3510347653131116155518776643930,
        -168220548682110799803472915812,
        1925891958202039374793957627098,
        -1313677090089006692248509592464,
        401061465132280442035428185604,
        -42695227266954469766803453104,
        226863245316806984626026468,
    ],
    [
        177242091355012608554209693421,
        -323614148756208587935302997464,
        -322440301674671222726552493275,
        1712026134827993327367825628660,
        -3139177483928365251127288016890,
        1832455630107338476437225491120,
        -197580265345998268546981435862,
        -434016119771922020487680766282,
        220938954300519803444440538880,
        -52772888116471504266540819228,
    ],
    [
        -56824920609892704557081779447,
        51472321972444697233228782841,
        30712483925916164597096553878,
        -275927835175963281660738026568,
        495556439979715123848168249486,
        -113326702227616353372687223174,
        -37493311734328872553782386638,
        55304011838225005908540836670,
    ],
]

QUADRATIC = [
    [
        7878032478683792849506517931765033794414,
        -19295870543528759855784530885265316487588,
        24757047297253711533269802942895600212576,
        728709763821217690589463063562811955028,
        -31484928837898387656839613441661446090520,
        23133870408366282563959682686829152296778,
        46284754400967256783307489175306021061192,
        -108034832673035745282785695938066883065566,
        83363695534424827243424493288914166905000,
        23337586028515534705161309359260055313544,
        -120941814405509640821588628771035027691596,
        139660253610717386666975441273700982061316,
        -93601568170785398829184497220547180025114,
        39556743287380593431389510765956561079260,
        -9902505671860516731648578107948495790928,
        1132078538565923787927172936138728569100,
        -512179634599361844803364834103097340,
    ],
    [
        0,
        -4655201010131332138344760596042974514881,
        5243508180627260080137491835657140311345,
        83875202099210413340036043348453000902,
        -11237430657966998176358469091187585697780,
        6220641316797376085328426253416464797672,
        13217603461240759254504324667809498548917,
        -25475356394032509817573850341546158722513,
        11446515206554541322846363367242072789934,
        14464843289212444349985196581538745879370,
        -26126753907171442514425536745661576482804,
        19016895574268637726335086886097716736594,
        -7213815576988455331121457520782962255550,
        1195167705489903907364713483281528037488,
        332376040438876976972724769104282912,
    ],
    [
        3939016239341896424753258965882516897207,
        -695625636896433507998495065626938022869,
        -912952542723704349401231737807351570216,
        8114905050704889768618001726043082016890,
        2193204416794665075437422932915768638794,
        -9221008632362184113844696482035891081745,
        11966917882428180675930154834351991793625,
        1154589028581246826229307888818682498700,
        -10693795120784685971941847030322766437084,
        11530055272829503906725746729468530022210,
        -5537624020786064976435873831355597669656,
        1258717787478708615573981454752943091094,
        217620526849146491267829100260410640,
    ],
]


if __name__ == "__main__":
    check_cubic()
    finite_check()
    verify(1,11,22,100,LINEAR)
    verify(2,16,20,10**8,QUADRATIC)

