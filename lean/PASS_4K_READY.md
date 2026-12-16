# LiebMasterReductionLean | 4/4 replay passed

Lean 4.37.0 · Mathlib `cbec901b2bf1156bb0dda5565e84fc4c71c18fb7`

Theorems 1.2, 1.3, 1.4 and 4.1 have unconditional Lean proofs under their stated hypotheses. For Theorem 1.1 the library proves necessity and an unconditional reduction to `PrimeComparisons`. **The sufficiency direction of Theorem 1.1 remains open in Lean.**

## Proved statements

All names in the table belong to the `Lieb` namespace. Each proof has the indicated proposition as its entire type.

| Theorem | Frozen proposition | Proof | Scope |
| --- | --- | --- | --- |
| 1.2 | `QuinticFifthNorm` | `quintic_fifth_norm` | Both fifth-norm chains and the upper bound throughout the allowed diagonal interval |
| 1.3 | `AlternatingQuartic` | `alternating_quartic` | The full permanent chain for either nontrivial character inflated from A₄/V₄ |
| 1.4 | `UnsignedTwoPair` | `unsigned_two_pair` | The D₈ comparison with `pairAbs` taking the eight absolute values before summation |
| 4.1 | `NestedCuts` | `nested_cuts` | The row and threshold conditions or the alternative operator-norm bound of 7/10 |

The first three statements allow every positive packet count and singular positive semidefinite inputs. The second alternative in Theorem 4.1 permits zero diagonal entries and requires no row-product bound.

## Theorem 1.1

`Lieb.EqualBlockReduction` means `Lieb.Dominance ↔ Lieb.SignedBlocks`. The proof `Lieb.necessity` gives `Dominance → SignedBlocks`. In the `Lieb.Reduction` namespace the following equivalences are proved without additional assumptions.

```lean
master_iff_joint : EqualBlockReduction ↔ JointComparisons
joint_iff_prime  : JointComparisons ↔ PrimeComparisons
master_iff_prime : EqualBlockReduction ↔ PrimeComparisons
```

The last proof composes the first two. Proving `PrimeComparisons` would supply the missing implication `SignedBlocks → Dominance`. Its residual tests for degrees starting at six include primitive actions and also allow certain imprimitive and coupled actions. The paper's sufficiency argument invokes O’Nan–Scott, CFSG-based results of Liebeck–Saxl and Maróti, and catalogue completeness and identification premises involving GAP’s `PrimGrp`. These inputs remain outside this replay. None was added as an axiom.

## Specification and axiom checks

The following seven `rfl` theorems in `SpecGate.lean` occur in both the audit and the export. They check definitional equalities only. They are `master_spec`, `term_spec`, `fifth_spec`, `pair_spec`, `line_spec`, `immanant_spec` and `allowance_spec`.

The source scan covered all 894 library modules, the import root and `Audit.lean`. It found zero occurrences of `sorry`, `admit`, custom axiom declarations, `native_decide`, `sorryAx` or `trustCompiler`. Every one of the 3,843 distinct `#print axioms` reports uses a subset of `[propext, Classical.choice, Quot.sound]`. The four headline proofs, necessity, the three equivalences and all seven definitional checks each report exactly that list.

## Replay evidence

The four checks apply to one source snapshot. The three export replays read the same uncompressed NDJSON. The 4/4 count refers to verification runs. The build and standard replay share Lean’s kernel. The two checker binaries have distinct SHA-256 digests recorded in `tools.sha256` and emit the same acceptance message.

| Check | Result | Evidence in `audit_4k_pass/` |
| --- | --- | --- |
| `lake --wfail build LiebMasterReductionLean Audit` | 9,921 jobs, zero warnings. Standalone audit output matched the build. | `build.log`, `axioms_report.txt` |
| `leanchecker --from-export` | Accepted, exit 0 | `leanchecker_report.txt` |
| `leanchecker-paranoid --from-export` | Accepted, exit 0 | `leanchecker_paranoid_report.txt` |
| Stock Rust `nanoda_bin` 0.4.31 | 95,781 declarations checked, zero errors, 16 MiB stack, exit 0 | `nanoda_report.txt`, `nanoda.json` |

`lake env lean --run scripts/ExportProject.lean --list` selected safe declarations from the 894 modules and their root, excluding unsafe and partial compiler implementations as roots. `leanexport` 3.1.0 exported their dependency closure. All 18,174 distinct selected names and all 3,843 audit targets were found in the export. The only exported axioms are the three listed above. The gzip archive was decompressed and compared byte for byte with the replay input.

## SHA-256

| File | Digest |
| --- | --- |
| `LiebMasterReductionLean/SpecGate.lean` | `ac02b03b04e376789b2ed50fa6a23c1fa97250656a7a7603209494c4249638cc` |
| `LiebMasterReductionLean/MasterCases.lean` | `2039f4a1bf70d0bd58606e6ce0edec2e09662217c431daf00b6985991a5f3adf` |
| `audit_4k_pass/sources.sha256` | `639dc9e77d331f57beafe66c581baa6b3a3dbe78dba5e9bedea0ea2e4d645fde` |
| `audit_4k_pass/lieb_master_reduction_export.ndjson` | `8114f34fe2be4d6455661099f2b1731a2c5c63872ee3b281f04ed38b4e3eabc1` |
| `audit_4k_pass/lieb_master_reduction_export.ndjson.gz` | `2a151c3070f09a429a77e70c8058cd7fe21ae47df5bc53d4c212cb083c8f3fc4` |

Run `sha256sum -c audit_4k_pass/sources.sha256` from the project directory and `sha256sum -c SHA256SUMS` inside `audit_4k_pass/` to verify the sources and evidence.
