# Lieb Master Reduction verification status

**Incomplete.** Four of the five propositions in [SpecGate.lean](LiebMasterReductionLean/SpecGate.lean) have unconditional proofs. The converse `SignedBlocks → Dominance` of Theorem 1.1 remains open in this library. The verification results below apply to the declarations that have been proved.

| Target | Lean result | Status |
| --- | --- | --- |
| `EqualBlockReduction` | `Lieb.necessity` | Forward implication only |
| `QuinticFifthNorm` | `Lieb.quintic_fifth_norm` | Proved |
| `AlternatingQuartic` | `Lieb.alternating_quartic` | Proved |
| `UnsignedTwoPair` | `Lieb.unsigned_two_pair` | Proved |
| `NestedCuts` | `Lieb.nested_cuts` | Proved |

The original specification is byte-for-byte unchanged. Its SHA-256 digest is `ac02b03b04e376789b2ed50fa6a23c1fa97250656a7a7603209494c4249638cc`. The declaration `Lieb.master_spec` is a definitional equality.

## The remaining mathematical obligation

[MasterCases.lean](LiebMasterReductionLean/MasterCases.lean#L52) proves `Lieb.Reduction.equalBlockReduction_iff_cases`. A proof of `Lieb.Reduction.RemainingCases` would close the original gate by applying the reverse implication of this equivalence. No proof of that premise has been supplied.

Assume signed blocks and the upper bound at smaller degrees and for proper subgroups. On `Fin n` with `4 ≤ n`, the outstanding goal is `Upper H` in the following two cases.

* The group is nonabelian and acts transitively.
* The group acts intransitively on at least eight letters. All orbit images are nonabelian, each orbit has at least four letters, and a maximal-order orbit image is nonsimple. Disjoint orbits have distinct kernels and a proper orbit cannot act independently of its complement.

The [manuscript](https://github.com/zxcipo753/lieb-permanental-dominance-master-reduction) uses results from other papers and catalogue completeness premises in Section 6 and Appendix A. Following that route requires proofs covering the remaining primitive and solvable images, their linked quotients, and the imprimitive kernel and packet comparisons. These inputs have not been added as axioms.

## Additions and repairs

* [CosetAll.lean](LiebMasterReductionLean/CosetAll.lean) joins the origin estimates with the certified boxes for `r11_cubic`, `r11_quartic` and `r13`. These scalar inequalities retain the stated diagonal hypotheses.
* [RefRowCommon.lean](LiebMasterReductionLean/RefRowCommon.lean#L401) restores a missing factor of the fixed-point scale in the variance bound. [reflection_cover.py](scripts/reflection_cover.py) generates witnesses. Lean checks the leaves with `decide +kernel` and composes the subdivisions in [RefRowCert.lean](LiebMasterReductionLean/RefRowCert.lean).
* [OrbitSupport.lean](LiebMasterReductionLean/OrbitSupport.lean), [SplitOrbit.lean](LiebMasterReductionLean/SplitOrbit.lean) and [OrbitDichotomy.lean](LiebMasterReductionLean/OrbitDichotomy.lean) prove the restrictions on orbit images, including the independent action argument by Schur averaging.
* [AbelianOrbit.lean](LiebMasterReductionLean/AbelianOrbit.lean) uses Fourier inversion to eliminate proper abelian images. [RegularOrbit.lean](LiebMasterReductionLean/RegularOrbit.lean) reduces a hypothetical abelian least failure to degrees five and seven. [PathGain.lean](LiebMasterReductionLean/PathGain.lean) and [CyclicPath.lean](LiebMasterReductionLean/CyclicPath.lean#L139) exclude both degrees.

## Verification

Lean 4.37.0, run on 2026-12-16. The root imports all 723 library source modules.

| Check | Result |
| --- | --- |
| `lake --wfail build` | Passed, 9,563 jobs and zero warnings |
| Source scan | No `sorry`, `admit`, custom `axiom`, `native_decide`, `sorryAx` or `trustCompiler` |
| [Audit.lean](Audit.lean) | 3,549 reports checked. Only `propext`, `Classical.choice` and `Quot.sound` appear |
| `leanchecker` | Passed, 724 distinct modules |
| `leanchecker-paranoid` | Passed, 724 distinct modules |
| `nanoda_bin` | Passed, 88,290 declarations with no errors. The three printed axioms match the audit |

Both module replays started during the repairs. Each first pass checked 706 modules. Each supplemental pass checked 22 new or updated modules, including four overlaps. The union of the two logs for each checker matched all 724 expected module names. The root module contains only imports.

Nanoda started from 11,907 safe project declarations and checked their dependency closure. The export SHA-256 digest was `90220b59c5a806551a7c413fc788799109b8031333d4b6c5b07041d942e582f3`.

The saved evidence includes the [build](.checks/build.log), [axiom reports](.checks/audit.log), [standard replay coverage](.checks/leanchecker.modules), [paranoid replay coverage](.checks/leanchecker-paranoid.modules), [export count](.checks/export-full.log), [Nanoda output](.checks/nanoda-full.log) and [source checksums](.checks/sources.sha256).

Run [scripts/verify_library.sh](scripts/verify_library.sh) from this checkout with the three checker executables installed in the Lean toolchain. The script rebuilds, checks the axiom reports, compares both module replay lists against the import list, and runs Nanoda with the three-axiom allowlist in [scripts/nanoda.json](scripts/nanoda.json). [ExportProject.lean](scripts/ExportProject.lean) selects safe declarations by defining module and exports their transitive dependencies. It skips compiler-generated unsafe and partial implementations as export roots. Nanoda rejects partial implementations such as `_unsafe_rec`.
