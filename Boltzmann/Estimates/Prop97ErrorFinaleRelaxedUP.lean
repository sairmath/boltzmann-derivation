module

public import Boltzmann.Estimates.Prop97ErrorFinaleUP
public import Boltzmann.Estimates.Prop97ErrorFinaleTarget

/-!
# The `F^err` finale, part (a), on normalized candidates

Locked source: arXiv:2408.07818v3, end of Section 13.5, "The finale: the
case when `M ∈ F^err_{Λ_ℓ}`" (printed page 169):

> First, note that we can cut `M` using UP which leads to `#good ≥ 0` and
> `#bad ≤ |H|` (see Part 1 of the proof of Proposition 12.3). In view of the
> extra term `C*|H|` on the right hand side of (9.51), we see that (9.51) is
> true if `ρ ≲ C*|H|`.

Part (a) (`Prop97ErrorFinaleUP`) is stated on the raw `.error` chart. Here it
is restated on GAIN's normalized-error interface: the candidate keeps its
genuine bounded `F^err` membership (read for `#bad ≤ |H|` and
`NoTwoOvSegments`) and its input reads the relaxed link factors of its
actual links (`input.toQualifiedSourceInput`, the `.regular` chart). The UP
word, its legality, the leaf budget, the classification and the once-gain
ledger are generic in the chart and are reused unchanged; so is the
arithmetic `errorFinale_nineFiftyOne_of_count`. The candidate's link
qualification is not used.

Nonclaims: the range is `ρ ≤ C*·C13·|H|` only; no small-root output and no
Proposition 9.7 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97ErrorFinale

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.HardSphere.Proposition97Qualified
open Boltzmann.HardSphere.Proposition97LargeRoot

noncomputable section

/-- `|log ε| ≥ 1` on an actual parameter record (`A_L ≥ 1` and
`A_L ≤ |log ε|`). -/
theorem one_le_abs_log_epsilon (parameters : Proposition325Parameters) :
    1 ≤ |Real.log parameters.epsilon| := by
  have hA : (1 : ℝ) ≤ (parameters.A parameters.L : ℝ) := by
    exact_mod_cast parameters.A_positive parameters.L le_rfl
  exact le_trans hA parameters.A_terminal_cast_le_log

/-- **Part (a) on a normalized `F^err` candidate.** UP after the near/far
split gives the complete normalized-error output whenever
`ρ ≤ C*·C13·|H|`, for arbitrary class parameters, under `caseBase ≥ 2` and
`|log ε| ≥ 1`. -/
theorem errorFinale_normalizedOutput (constants : Constants) (hbase : 2 ≤ constants.caseBase)
    {parameters : MoleculeData.Definition320Parameters} {source : InitialGainMolecule}
    (member : Proposition97NormalizedError.Member parameters source)
    (hsmall : (source.definition71Rho : ℝ) ≤
      constants.cStar * constants.cThirteen * (rootCard source : ℝ))
    {d : ℕ} {epsilon : ℝ} (hlog : 1 ≤ |Real.log epsilon|)
    (input : Proposition97NormalizedError.SourceInput source d epsilon) :
    Nonempty (Proposition97NormalizedError.Output constants input) := by
  obtain ⟨⟨bounded, qual⟩, _links⟩ := member
  obtain ⟨P⟩ := source.molecule.data.largeRootPlan_nonempty source.molecule.wellFormed input.full
    qual.noTwoOvSegments
  have hE : source.ExactIsFErrorRepresentative parameters := bounded.1
  have hd : 1 ≤ d := le_trans (by norm_num) input.dimension
  exact ⟨{
    word := largeRootWord (d := d) input.full epsilon P
    legal := fun leaf => largeRootWord_legal input.full P leaf
    leafCount := qualified_leafCount constants hbase hlog input.toQualifiedSourceInput P
    classified := fun leaf =>
      qualified_classified input.toQualifiedSourceInput qual.noTwoOvSegments P leaf
    paidOnce := fun leaf => qualified_gainPaidOnce input.toQualifiedSourceInput P leaf
    estimate := fun leaf =>
      errorFinale_nineFiftyOne_of_count hd constants.cThirteen_pos hsmall
        (qualified_error_count source hE input.toQualifiedSourceInput P leaf) }⟩

/-- **Part (a) on actual normalized candidates**, in the quantifier shape of
`ActualNormalizedErrorProducer`, on the range `ρ ≤ C*·C13·|H|`. `|log ε| ≥ 1`
is read from the record, so every `ε₀` works. -/
theorem errorFinale_actualNormalizedProducer (d L Gamma : ℕ) (constants : Constants)
    (hbase : 2 ≤ constants.caseBase) (epsilonZero : ℝ) :
    ∀ parameters : Proposition325Parameters,
      parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
      parameters.epsilon < epsilonZero →
      ∀ ell : PositiveCumulantLayerIndex parameters.L, ∀ source : InitialGainMolecule,
        Proposition97NormalizedError.Member (parameters.fParameters ell) source →
        (source.definition71Rho : ℝ) ≤
          constants.cStar * constants.cThirteen * (rootCard source : ℝ) →
        ∀ input : Proposition97NormalizedError.SourceInput source d parameters.epsilon,
          ActualInputAligned parameters input.toQualifiedSourceInput →
          Nonempty (Proposition97NormalizedError.Output constants input) := by
  intro parameters _ _ _ _ ell source member hsmall input _
  exact errorFinale_normalizedOutput constants hbase member hsmall
    (one_le_abs_log_epsilon parameters) input

end

end Boltzmann.HardSphere.Proposition97ErrorFinale
