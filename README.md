# Reducing Lieb's permanental dominance conjecture to signed block permanents of orders two, three and four

**Peiwei Wu** and **Qian Peng**  
v1.2.0 · December 17, 2026  

> **Quadruple-Kernel Lean 4 Formalization Verified (4/4 Replay):** `Lean 4.37.0 --wfail (9,921 jobs, 0 warn) + leanchecker + leanchecker-paranoid + Stock Rust nanoda_bin (95,781 decls, 0 err) · 0 sorry · 3,843/3,843 axioms [propext, Classical.choice, Quot.sound]` — Unconditionally proves Theorems 1.2, 1.3, 1.4, and 4.1 for all positive packet counts, plus necessity and the unconditional equivalence of Theorem 1.1 with `PrimeComparisons` (residual character inequalities in degrees $n \ge 6$ remain outside the formalization; see [lean/PASS_4K_READY.md](lean/PASS_4K_READY.md)).
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Read the manuscript](main.pdf) · [TeX source](main.tex) · [References](references.bib) · [Arithmetic verifier](verify_all.py)

## Which block inequality would settle Lieb's conjecture?

For complex Hermitian positive semidefinite matrices, Theorem 1.1 reduces permanental dominance for every permutation subgroup and every irreducible character to the following family.

$$
\operatorname{per}\bigl[\operatorname{per}(A_{ij})\bigr]_{i,j=1}^b
\le \operatorname{per}(A),
\qquad a\in\{2,3,4\},\quad b\ge 8.
$$

Each block has order $a$. The outer permanent retains the complex phases of the inner permanents. Necessity follows by taking the trivial character of the full block stabilizer. Sufficiency uses the premises below. This remaining family, called P3, is open in general.

## What the reduction adds

[Transitive reduction, subdirect permanental dominance, and the local-degree boundary](https://doi.org/10.5281/zenodo.25149975) (December 13, Theorem 1.2 and Corollaries 1.7 and 7.8) had already reached P3 plus the signed coset tests P4b in local degrees three and four under the stated additional hypotheses. Proposition 7.7 there already covered all 885 distinct nonscalar transpose pairs in degrees 13 through 19. Proposition 6.5 here gives a direct argument for a general symmetric nonnegative matrix under three local inequalities.

[Imprimitive permanental dominance in small block degrees](https://doi.org/10.5281/zenodo.25153053) (December 13, Theorem 4) gives determinant modulus dominance in every order at least two and the power mean bound for $L_{3/2}$ in order five. Two-point Fourier interpolation gives $N_5\le L_{5/4}\le L_{3/2}$, enough for the bare fifth-norm comparison. Theorems 5.7 and 5.8 there impose a diagonal slope of $18/25$ for two pairs and, for the alternating case, a slope of $4/5$, rank at most two or membership in a specified neighborhood of the tetrahedron.

- Theorem 1.1 eliminates **all** remaining P4b tests. A joint estimate treats the reflections that interchange the two alternating lines. For linked actions, an inverse character on the lifts lets the representation descend to fewer letters while preserving the phases.
- Theorem 1.2 permits $T(C)=\max(|\operatorname{per} C|,|\det C|)$ off the diagonal and any nonnegative diagonal up to $\max\{P_i^{3/5}q_i^{2/5},5P_i/8\}$ for the upper bound. Here $P_i$ is the packet permanent and $q_i$ its diagonal product. On the all-ones matrix of order five, $T=120$ exceeds $L_{3/2}=120/2^{2/3}$.
- Theorems 1.3 and 1.4 prove the alternating and unsigned two-pair comparisons for every number of packets and every Gram rank. The restrictions on slope, rank and proximity to the tetrahedron all disappear.

This revision separates the earlier results from those improvements, makes the scaled rounding argument explicit, and derives the matching, moment and tail estimates including their degenerate cases. It groups the scalar certificates in the appendices.

## How to read the proof

Read Sections 1 and 6 for the group reduction. Sections 2–5 give the local inequalities independently of the group catalogues. Section 2 compares a tilted Gaussian moment with an entropy estimate for a random permutation. Matrix scaling makes the row sums in those bounds agree. Sections 3, 4 and 5 treat parity, the two alternating characters and the stabilizer of a pairing, respectively.

| Appendix | Contents |
| --- | --- |
| A | Exact hypotheses and locators for the external results |
| B | Directed rounding, quintic polynomial bounds and examples |
| C | Alternating quartic, including the scaled schedules and the spectral comparison |
| D | Two-pair interval bounds |
| E | Proof of the large-frame comparison |
| F | Scalar estimates for the group reduction |
| G | Arithmetic results and the scope of verification |

## External premises

The following public preprint deposits fix the theorem numbering. The December 11 records in the last column identify the earlier inputs to the December 12 packet paper. The two December 13 papers discussed above establish the prior scope. The direct proof does not require their reductions.

| Subject and concept record | Record used here | Role and earlier record where relevant |
| --- | --- | --- |
| [Nongiant tops](https://doi.org/10.5281/zenodo.25080256) | [Dec 11](https://doi.org/10.5281/zenodo.25080257) | Theorems 1 and 4, Lemmas 2.1 and 3.1. Corollary 2 requires kernel dominance on block-diagonal inputs. |
| [Packets](https://doi.org/10.5281/zenodo.25112483) | [Dec 12](https://doi.org/10.5281/zenodo.25112484) | Signed through seven packets by Theorems 1.1(i), 13.1 and 28.1 with Appendix A. Modulus from order five by 8.1 and 12.1. Maximum from six by 26.1 and 28.5 with Appendix M. |
| [Solvable groups](https://doi.org/10.5281/zenodo.25071888) | [Dec 13](https://doi.org/10.5281/zenodo.25150400) | Theorem 1 retains the completeness premise below degree 512. Theorem 2 alone suffices for the four-letter operator bound. [Dec 11](https://doi.org/10.5281/zenodo.25080811) |
| [Natural actions](https://doi.org/10.5281/zenodo.25087062) | [Dec 13](https://doi.org/10.5281/zenodo.25150859) | Theorems 1.1 and 1.2 concern symmetric and alternating groups. Remark 1.3 specifies the Kunisky input. [Dec 11](https://doi.org/10.5281/zenodo.25087063) |
| [Nongiant primitive groups](https://doi.org/10.5281/zenodo.25079105) | [Dec 13](https://doi.org/10.5281/zenodo.25154940) | Tables 1–3 and Sections 4.6 and 6 identify the exceptions and the degree-six and degree-sixteen bounds. [Dec 11](https://doi.org/10.5281/zenodo.25082742) |

Section 1.2 distinguishes classification theorems from finite catalogue assumptions. It identifies the [solvable catalogue](https://github.com/gap-packages/primgrp/tree/af1283e6d9d733061db10e2045b79b59f3183c50), the PrimGrp 5.0.0 primitive census and the PrimGrp 3.4.4 top catalogue. The natural-action input uses [Kunisky's December 6 source](https://github.com/tkunisky/lieb-permanental-dominance/commit/3717a708dddf6828cbdcc9cf9fc6acaca133de05) and external rational archives. None of these premises includes P3 in the open range.

## Reproducing the checks

Run the following commands in this directory with Python 3.9 or later and Tectonic. The verifier uses only the Python standard library.

```sh
python3 -I -W error -B verify_all.py
python3 -O -I -W error -B verify_all.py
tectonic main.tex
```

Both verifier runs returned PASS with empty standard error and identical 1,119-byte standard output. Its SHA-256 is `1bc5cf21ca5ef33c05e249a004e600b663374bb50e2509ab8d83678494cd3868`.

| Routine | Finite calculation | Negative controls |
| --- | --- | ---: |
| `verify_master_assembly` | Radius and row bounds, cosets, partition frames, 14 large-frame curves in 241 intervals | 12 |
| `verify_quintic_fifth_norm` | Six degree-seven panels, scalar bounds and sample lists | 19 |
| `verify_alternating_quartic` | Polynomial, spectral and nested-cut bounds with 368,950 weak and 258,735 strong scaled comparisons | 12 |
| `verify_dihedral_two_pair` | Two-pair bounds with 48,434 terminal boxes | 10 |

The 53 negative controls must be rejected in both modes. The reported value 432720609789 is the minimum certified lower bound for the common-signal derivative in units of $10^{-12}$. The tail derivative at four is checked separately. The finite covers certify the scalar and combinatorial claims specified in Appendices B–G. The verifier also checks the matching coefficients, simplex moment expansions and the two endpoint gains in Appendix E. Sample orientations and spherical tails check conventions. The continuous estimates and group induction are mathematical arguments. The program does not verify the cited papers, catalogue completeness or external archives.

## Author contributions and use of AI

Peiwei Wu and Qian Peng conceived the research program, shaped the mathematical framework and proof strategy, and take responsibility for the content of the paper. An AI assistant (Antigravity) contributed to proof exploration, Lean 4 formalization, verification scripting, and manuscript drafting.
