# C799: the actual Section 6 approximation remainder

Status: source review, production dependency build and all actual-path strict checks passed; final verification pending.
Base: verified/pushed C798 `4c5b5d1d2a1b6b423c50e63dfe26fc1270e586d0`.

## Paper correspondence and necessary target correction

Authority: locked 2408.07818v3 PDF, SHA256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
Equation (3.16), printed pp. 33–35, defines fA using a signed T sum and
the separate formula error fAError. Proposition 6.1 (6.1)–(6.2), p. 61,
estimates fA minus the Boltzmann solution. Section 14, pp. 169–170,
separates leading comparison, subleading terms and the formula error.
Using the same field for both errors incorrectly required the signed T
sum to equal the solution exactly. This was an encoding defect, not a
counterexample to the paper. Both equation-(3.16) modules and the original
data field are unchanged. Original dimensions, carriers, times, norm,
real epsilon powers, weights and solution parameters are retained.

`MainEstimateContext.proposition61Remainder` and
`MainEstimateCommonContext.proposition61Remainder` define the canonical
difference. `commonProposition61At_iff_exists_remainder` proves that this
choice is equivalent to the paper's existence of a remainder satisfying
the same identity and bound. It is not an extra restriction or estimate.

## Actual declarations and downstream calls

All names below are in `Boltzmann.Estimates`.

| Declaration | Actual proof effect | Consumer and remaining premises |
|---|---|---|
| `section14_proposition61Remainder_eq_signedSum_sub_solution_add_formulaError` | Exact h316 gives the actual decomposition, not an assumed decomposition. | Quantitative bridge below; h316 still needs its actual P3.25 producer. |
| `section14FormulaError_bolNorm_le_majorant` | Converts h316's pointwise formula-error bound to the same lattice Bol norm of its concrete TError majorant. | Quantitative bridge; the majorant's analytic estimate is not assumed proved. |
| `section14_proposition61Remainder_bolNorm_le_of_formula316` | Proves the signed norm triangle inequality and combines the two concrete terms. | `section14_commonProposition61At_of_formula316`; signed T-minus-solution and log-times-TError bounds remain. |
| `section14_commonProposition61At_of_formula316` | Produces the corrected single-layer P6.1 predicate from the actual h316 decomposition and the two term bounds. | Future Section-14 induction must prove both molecular bounds and their numeric budget at every positive layer. |
| `commonProposition61_initialLayer_of_actual_initial_data` | Existing common-family initial-law matching, actual h316.1 and the interval Cauchy condition imply the canonical zero remainder and P6.1 at layer zero. | No new zero-remainder or matching oracle; does not construct the family, h316, solution or positive-layer estimates. |

The seven existing Estimates-module edits migrate both common/legacy P6.1
targets and the real page-62 L1 consumers. Their representation transports
remain definitionally equal. The public L1 theorem is accurately renamed
`lintegral_abs_proposition61Remainder_le`; its old name is removed from both
registries. The exact difference/L1 equivalence is now definitional and
retains its positional parameter only for existing callers.

## Closure boundary and verification

This repairs a spurious internal equality and supplies the real zero-layer
producer; it does not prove positive-layer P6.1, P6.2, P6.3 or Theorem 1.
All internal molecular estimates and actual data realization remain internal,
regardless of worker ownership. Only the agreed Alexander/BFK certificates
are external. Section 8's same-input native composition work is preserved
in ignored drafts and is not included in this change.

Ten actual Lean sources are frozen in
`CANONICAL_SECTION6_REMAINDER_C799_SHA256.txt`; eight public declarations
are added, one old public name is replaced, and one helper stays private.
One existing canonical-layer-zero context transport also receives seven
proof-only definitional transport repairs: four direct change/exact proofs
and three explicit unfolds; its declarations and data are unchanged.
The first build exited 1 after completing other dependencies: the new zero
module needed NNReal notation scope and an implicit zero_le argument, and
this existing transport needed the new remainder made explicit. The first
incremental retry fixed the zero module and three L1 transports; four norm
transports then used direct definitional equality. Successful caches and both
failed build logs are retained; neither failure is counted as a pass.
The static pre-addition reverse-import closure has 131 entries; this is
dependency reach, not 131 edited sources or 131 independently closed nodes.
One combined build rebuilt affected dependents; every changed source and the
umbrella/global audit passed strict trust0, warnings-as-errors and no autoImplicit.

Production c799-canonical-remainder-strict-retry2: actual completed exit zero, build 75.036s,
all twelve actual-path strict checks 152.21s (ten sources,
umbrella and global audit). ROOT receipt QA passed; source/index tree
1043b9c9ee7222f7ef67f0fde8d5512eed6241ac; exact strict-results SHA256
29e900d9b0d45418ccbf8a0a5a44be01372785b81b85515f54a562620e9dab93.
Final unchanged stable-index verification and safe push are pending at this snapshot.
Failed attempts, if any, remain in ignored logs and are not counted as passes.
