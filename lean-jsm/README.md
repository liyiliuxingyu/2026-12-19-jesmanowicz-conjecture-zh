# Jeśmanowicz’s conjecture for Pythagorean triples

Letian Cheng · 16 December 2026

For positive integers $A,B,C,x,y,z$, consider the two equations

$$ A^2+B^2=C^2,\qquad A^x+B^y=C^z. $$

[JesAudit.jesmanowicz](JesAudit.lean) proves $x=y=z=2$ **under three explicit hypotheses**. The theorem covers arbitrary common divisors and all positive exponents. The formalization is partial. See the [clean compilation log](check.log) for its type and axiom report.

## What remains external

| Argument | Mathematical content |
| --- | --- |
| [DihedralInput](JesAudit/Comparison.lean) | A comparison between a sum of local gains and a global height with an archimedean cubic constraint. This includes the local field estimates, admissibility of the weights and the passage from the adelic comparison to the stated lower profiles. The exact sums are in [Height](JesAudit/Height.lean) and [Sum](JesAudit/Sum.lean). |
| [SeriesInput](JesAudit/Series.lean) | A real approximation bound for each of the 140 specified polynomials on the branch at infinity. The analytic expansion and the proof that the stored coefficients and errors are valid remain external. |
| [RootCoverage](JesAudit/Coverage.lean) | Every square hit in the bounded small-exponent search belongs to the stored list of 54 tuples. The statement has no variable $x$. The two implementations are described in the [verification guide](verification/README.md). |

All three are theorem parameters. The axiom report on the final theorem lists only `propext`, `Classical.choice` and `Quot.sound`. It does not discharge theorem parameters. The project contains no proof placeholders or custom axioms. The finite proofs use `decide +kernel`.

The large-exponent argument uses the [dihedral comparison (4.6)](https://github.com/openai/math/blob/d8a83e95f278/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex#L1276-L1309) and the local tests in Sections 3–4 of [Beal’s conjecture and primes of order three](https://github.com/openai/math/blob/d8a83e95f278/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/paper.pdf). Appendices A and B give the local derivations, adapting Sections 5–6 of that paper and the zero-weight argument in [Goel, Appendix C](https://hexagonmath.org/pdf/2612.02411v1). Neither main theorem of the Beal paper is invoked. The upstream [DegreeSix.bound](https://github.com/openai/math/blob/d8a83e95f278/lean/OAI/NumberTheory/Beal/Cyclic/DegreeSix.lean#L25-L30) requires a 3-full third term. This project does not import that development.

Compared with the [earlier version](https://github.com/CCCLTRAY/jesmanowicz-lean/tree/7f2f03a978dfbe7df80637e0e9fa8bd5c8136848), the theorem drops the Beal hypothesis. The comparison now covers both exponent orders. It applies to coprime sums $u^x+n^h b^{z+h}=c^z$ with $2u^x\le c^z$ and the local restrictions in [Comparison](JesAudit/Comparison.lean). In particular it no longer assumes $x<z$ or a Pythagorean identity. The count of parameters alone does not compare the strength of the two formal statements.

## What Lean checks

[Triple](JesAudit/Triple.lean) removes the common divisor. [Lifting](JesAudit/Lifting.lean), [Equal](JesAudit/Equal.lean) and [Order](JesAudit/Order.lean) reduce the problem to $z<x<y<2z$ with primitive bases or $x<z<y<2z$ after exchanging the legs.

**For $z\ge9$**, [jesmanowicz_large](JesAudit.lean) takes only `DihedralInput`. [ReverseLarge](JesAudit/ReverseLarge.lean) puts the smaller leg power in the zero-weight position when $z<x<y$. It bounds the same quantity strictly above $0.414$ and strictly below $0.329$. This leaves $x<z<y$. The [local gains](JesAudit/Local.lean) are defined using real interval integrals. [Integrals](JesAudit/Integrals.lean) evaluates the isolated profile, the paired tests of orders four and thirty at two, and the zero-weight tests at two and three. [Slots](JesAudit/Slots.lean) proves the pointwise increment inequality for all frequency ratios at least one, including pairs at two and three. [Local](JesAudit/Local.lean) proves the paired gain at prime three and order three is $4/39$. Lean then verifies the normalization, prime-by-prime arithmetic, logarithmic bounds and both finite exclusions.

- For $x\ge2$, [Narrow](JesAudit/Narrow.lean) shows that $c<64$ suffices, where $c$ is the primitive hypotenuse. The [divisibility test](JesAudit/Sieve.lean) eliminates the common multiplier and $y$.
- For $x=1$, the common multiplier is one. At $z=9$, reduction modulo 32 gives $8\mid b$. The order at two is at least 30, so the local saving increases to $0.393$ and $c<4096$. For $z=10,11$ one has $c<64$. [Unit](JesAudit/Unit.lean) and [Gap](JesAudit/Gap.lean) close these cases with integer inequalities.

**For $2\le z\le8$**, [jesmanowicz_small](JesAudit.lean) takes only `SeriesInput` and `RootCoverage`. For $z<x<y$, [ReverseSmall](JesAudit/ReverseSmall.lean) proves $c^2<2^{z+1}$ and checks the resulting cases without either input. For $x<z<y$, Lean checks coverage of the exponent triples, the radius inequalities and strict numerical margins of all [140 records](JesAudit/Data.lean). It proves the integer contradiction from the stated analytic bounds. Below the cutoffs it derives the root interval and checks every allowable $x$ on the 54 listed hits.

## Reproduction

The project pins Lean 4.35.0-rc2 and mathlib commit `065356127b1dc0016f66b7283ce0ce2c4055aa55`. With elan and a POSIX shell, run

```sh
lake update
lake exe cache get
lake build
bash recheck.sh
```

The log in this repository comes from `bash recheck.sh --prebuilt` with the pinned mathlib and dependencies already on `LEAN_PATH`. This compiles the sources in a fresh temporary directory. The [verification guide](verification/README.md) gives separate instructions for the numerical work.
