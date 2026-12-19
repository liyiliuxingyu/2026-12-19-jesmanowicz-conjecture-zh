# Verification programs

Use Python 3.10 or newer and a C++17 compiler. The full check also uses GMP and python-flint (tested with 0.9.0). Set `CXX` to choose a compiler. From this directory run

```sh
python verify.py --full
python reverse.py
python audit/independent.py
python audit/reciprocal.py
python audit/last.py
python export_lean.py --direct
```

The last command reconstructs [Data.lean](../JesAudit/Data.lean) in memory and compares it to the checked-in file. Its optional `--direct` flag repeats the GMP scan to compare the two lists entry by entry. Neither the analytic estimate nor completeness of the search follows from the Lean checks on the exported data.

## The 140 polynomials

Each line of `certificates.jsonl` has fields $[x,y,z,m_0,\text{terms}]$. A term $[a,m,b,e]$ stands for $aA^e B^b C^{m-b-e}$. The order of the four fields matters. The code in `check.py` evaluates the Laurent coefficients by Lagrange inversion with rational arithmetic. The code in `newton.py` solves the implicit equation by Newton iteration.

For the first nonzero index $s$, the exporter records the signed fraction $p_s q^s$ exactly and rounds the error at $q$ up to the nearest multiple of $2^{-128}$. The numerator of $q$ uses denominator $2^{22}$. Lean checks both strict inequalities with the rounded error. The separate hypothesis `SeriesInput` asserts the normalized approximation estimate for positive real coordinates.

## Two enumerations

The direct search in `direct.cpp` uses integer roots. There are 373,054,387 strict tests of $B$, with 54 square hits.

In `finite.cpp`, floating-point approximations to roots are corrected by integer comparisons. For $B\le2^{16}$ the program tries the floor plus one. For larger $B$, write $p=y/z$ and $f(t)=t^p$. Divide the range into blocks $[L,R]$ of length at most $2^{\lfloor 8(2-p)\rfloor}$ with $L\ge2^{16}$. The chord lies above the graph and its error is at most

$$
\frac18(R-L)^2\max_{[L,R]} f''(t)
\le \frac14\,2^{16(2-p)} L^{p-2}\le\frac14 .
$$

Let $g$ join the two endpoint floors. Then $g-1<f<g+1$. The three integers beginning at $\lfloor g(B)\rfloor$ include the required floor plus one. The enlarged search has 86 square hits. Keeping only those with $(C-1)^z<B^y<C^z$ leaves 54. Both scans support the compile-time flag `-DPRINT_HITS`.

The chord program uses unsigned 64-bit arithmetic for square differences below $2^{64}$ and a congruence filter modulo $2^{64}$ for the final equality. A residue match triggers an exact comparison with sixteen 32-bit limbs. All bases are below $2^{32}$ and exponents are at most 15. The sum is below $2^{481}$.

## The case $z<x<y$

`reverse.py` counts and tests the 224 candidates for $z\le8$. It also checks the cubic estimate and the logarithmic bounds of Section 4.4 with rational arithmetic. Lean proves these results separately. The numerical checks do not prove the global comparison.

## Local calculations

The standalone program `audit/independent.py` integrates minima of affine functions with exact rational breakpoints and 192-bit Arb arithmetic. Its [transcript](audit/independent.txt) includes the order-30 short flag at two and the shifted short flag at three. The two-slot calculation at two is used throughout.

The [reciprocal-frequency check](audit/reciprocal.py) uses the Python standard library. It changes variables to $t=1/u$, solves the linear inequalities determining each contributing interval and encloses the integrals by rational arithmetic. Its [output](audit/reciprocal.txt) includes the sign of the global constant, two-adic surpluses and the final cutoff margin.

The [integer check](audit/last.py) generates primitive triples from Euclid's parameters. It also looks for a power in each forbidden interval by binary search on a sorted list. Its [output](audit/last.txt) counts positive bases, including those discarded by the upper bound. These two checks supplement the [main verification run](audit/verification-run.txt). The global height theorem and its local hypotheses still require mathematical justification.

The original bounds $c<2^{11}$ and $c<2^{23}$ are retained in `remaining.py`, `cross.py` and `roots.cpp` as larger independent checks. The Lean argument for $z\ge9$ uses the smaller bounds proved in [Narrow](../JesAudit/Narrow.lean) and [Unit](../JesAudit/Unit.lean), with no external enumeration for this range.
