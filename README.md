# Reducing Lieb's permanental dominance conjecture to signed block permanents of orders two, three and four

**Peiwei Wu** and **Qian Peng**  
December 15, 2026  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

## Result

For all finite permutation groups, all irreducible characters and all complex Hermitian positive semidefinite matrices, Lieb's permanental dominance conjecture is equivalent to

$$
\operatorname{per}\bigl[\operatorname{per}(A_{ij})\bigr]_{i,j=1}^b
\le \operatorname{per}(A),
\qquad a\in\{2,3,4\},\quad b\ge 8,
$$

where each block has order $a$. The outer permanent uses the complex block permanents with their phases. Necessity follows by taking the trivial character of the full block stabilizer. The manuscript proves sufficiency. The displayed family remains to be proved.

The three packet theorems apply to every packet count and every rank. They treat the two parity sums on five letters, both nontrivial lines of $A_4/V_4$, and the eight unsigned monomials preserving two pairs. The reduction also proves Chollet's square inequality, the modulus comparison for block determinants of every order at least two, and a large-frame packet comparison closing all nonscalar transpose pairs in degrees 13 through 19.

## Reading the proof

| Section | Content |
| --- | --- |
| 1 | Main theorems, exact published inputs and their roles |
| 2 | Polynomial norms, reciprocal metrics, covariance and entropy |
| 3 | Quintic fifth norm and the diagonal envelope |
| 4 | Alternating quartets, nested principal submatrices and the operator norm bound $7/10$ |
| 5 | Two-pair comparison, including the exact deficit and the rational enclosures |
| 6 | Coset bounds, quotient actions, supported kernels and signed reduction |
| 7 | Arithmetic results and verification scope |

The standing inputs are [solvable subgroups](https://doi.org/10.5281/zenodo.25071888), [nongiant primitive groups](https://doi.org/10.5281/zenodo.25079105), [symmetric and alternating groups](https://doi.org/10.5281/zenodo.25087062), [nongiant primitive tops](https://doi.org/10.5281/zenodo.25080256) and [packet inequalities and subgroup reductions](https://doi.org/10.5281/zenodo.25112483). The last paper supplies the signed comparison through seven packets, the modulus comparison from order five and the scalar maximum from order six.

## Source and verification

The manuscript is in [main.tex](main.tex) with [references.bib](references.bib). A Tectonic build uses the command `tectonic main.tex`.

The standalone [arithmetic verifier](verify_all.py) uses Python 3.9 or later and the standard library. To reproduce the two recorded runs, use

```sh
OMP_NUM_THREADS=1 python3 -W error -I -B verify_all.py
OMP_NUM_THREADS=1 python3 -O -W error -I -B verify_all.py
```

Both recorded runs exited successfully with 1,039 identical standard-output bytes, no standard error and a final `PASS`. The SHA-256 of that output is `e7a55badfa1b0c0e5cec24cc8d6b6b09434c1fc160146df3c594b5349c0496d2`.

| Routine | Scope |
| --- | --- |
| `verify_master_assembly` | Radius and dual bounds, edge and row calculations, coset words, codes, corrected partition frames and 14 large-frame curves (241 intervals) |
| `verify_quintic_fifth_norm` | Six degree-seven intervals, scalar constants and model lists |
| `verify_alternating_quartic` | Diagonal and shape polynomials, spectral estimates and the nested-cut sums |
| `verify_dihedral_two_pair` | Polynomial and analytic bounds, finite examples and 48,434 terminal boxes |

All interval and box subdivisions in `verify_all.py` (including `check_edges` on the $4096$-grid and the $2^{36}$-scaled large-frame cover) use outward-rounded integer arithmetic and closed child covers. The script certifies the specified finite proof obligations (scalar inequalities, polynomial bounds, interval and box covers, coset frames, partition frames and large-frame covers) along with exact regression/convention checks (53 negative controls in total); the general Hilbert-space estimates, all-degree group inductions and cited companion results are analytic proofs in the manuscript and references.

## Author contributions and use of AI

Peiwei Wu and Qian Peng conceived the research program, shaped the mathematical framework and proof strategy, and take responsibility for the content of the paper. An AI assistant (Antigravity) contributed to proof exploration, verification scripting, and manuscript drafting.
