module

public import Boltzmann.Estimates.Prop97C12ReductionOneExport

/-!
# Proposition 9.7 with the lower no-weak export for both families (cc)

Locked arXiv:2408.07818v3, Proposition 9.3(2) with the lower gaps (9.23)
(printed pp. 78-82), Proposition 9.7 (printed pp. 84-85) and the end of
Section 13.5, "The finale: the case when `M ∈ F^err_{Λ_ℓ}`" (printed p. 169).

`LowerNoWeakExport` is stated for the qualified `Output`.  A normalized
`F^err` Output (`Proposition97NormalizedError.Output`) has a word, leaves and
the goodness restriction of its candidate's own `.regular` chart
(`input.toQualifiedSourceInput`); `NormalizedErrorLowerNoWeakExport` is the
same condition for it.  The `F^err` finale has two branches:
* part (a), `ρ ≤ C*·C13·|H|`: the UP word of the large root, whose pieces are
  `{2}`, `{3}`, `{4}` or `{33A}`, so no piece is `{33B}`
  (`errorFinale_normalizedOutput_export`);
* otherwise `|H| < C12⁻¹ρ`, and the small-root Output with the export on the
  same chart, weakened by the error loss (`normalizedOutput_of_output`), keeps
  its word and hence the export (`normalizedOutput_of_output_export`).

Hence `c12_prop97_export`: Proposition 9.7 at the standard caps, for one
constant tuple and one threshold, for the regular family and for the
normalized `F^err` candidates, every Output with the lower no-weak export.

Nonclaims: nothing about the Section 9.2 rate is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.HardSphere.Proposition97ErrorFinale Boltzmann.HardSphere.Proposition97LargeRoot

noncomputable section

section Export

variable {constants : Constants} {source : InitialGainMolecule} {d : ℕ} {epsilon : ℝ}
  {input : Proposition97NormalizedError.SourceInput source d epsilon}

/-- **The lower no-weak export of a normalized `F^err` Output**: the condition
of `LowerNoWeakExport` on its word and on the goodness restriction of the
candidate's own `.regular` chart. -/
def NormalizedErrorLowerNoWeakExport
    (output : Proposition97NormalizedError.Output constants input) : Prop :=
  ∀ leaf : Leaf output.word, ∀ X ∈ outputMolecule output.word leaf, X.IsThirtyThreeB →
    ∀ state ∈ (goodnessContext input.toQualifiedSourceInput output.word leaf).restriction,
      ∃ L : Finset (output.word.target leaf.1).incidence.Atom, X.atoms ⊆ L ∧
        ∃ D : (output.word.target leaf.1).incidence.SplittingData d,
          D.eps = epsilon ∧ (∀ e, D.v e = (state.1 e).2) ∧ D.t = state.2 ∧
            (output.word.target leaf.1).incidence.definition1216WeakDegeneracyCount D L = 0

/-- The weakening by the error loss keeps the word, so it keeps the export. -/
theorem normalizedOutput_of_output_export (out : Output constants input.toQualifiedSourceInput)
    (exported : Boltzmann.Molecule.MixedFixedRootComposition.Blocks.LowerNoWeakExport out) :
    NormalizedErrorLowerNoWeakExport (normalizedOutput_of_output input out) :=
  exported

/-- A normalized `F^err` Output without `{33B}` components carries the export. -/
theorem normalizedErrorLowerNoWeakExport_of_noThirtyThreeB
    (output : Proposition97NormalizedError.Output constants input)
    (none : ∀ leaf : Leaf output.word, ∀ X ∈ outputMolecule output.word leaf,
      ¬ X.IsThirtyThreeB) :
    NormalizedErrorLowerNoWeakExport output := by
  intro leaf X member thirtyThreeB
  exact absurd thirtyThreeB (none leaf X member)

end Export

/-- **Part (a) on a normalized `F^err` candidate, with the export**: the UP
word of the large root has no `{33B}` component. -/
theorem errorFinale_normalizedOutput_export (constants : Constants)
    (hbase : 2 ≤ constants.caseBase) {parameters : MoleculeData.Definition320Parameters}
    {source : InitialGainMolecule} (member : Proposition97NormalizedError.Member parameters source)
    (hsmall : (source.definition71Rho : ℝ) ≤
      constants.cStar * constants.cThirteen * (rootCard source : ℝ))
    {d : ℕ} {epsilon : ℝ} (hlog : 1 ≤ |Real.log epsilon|)
    (input : Proposition97NormalizedError.SourceInput source d epsilon) :
    ∃ output : Proposition97NormalizedError.Output constants input,
      NormalizedErrorLowerNoWeakExport output := by
  obtain ⟨⟨bounded, qual⟩, _links⟩ := member
  obtain ⟨P⟩ := source.molecule.data.largeRootPlan_nonempty source.molecule.wellFormed input.full
    qual.noTwoOvSegments
  have hE : source.ExactIsFErrorRepresentative parameters := bounded.1
  have hd : 1 ≤ d := le_trans (by norm_num) input.dimension
  have noB : ∀ leaf : Leaf (largeRootWord (d := d) input.full epsilon P),
      ∀ X ∈ outputMolecule (largeRootWord (d := d) input.full epsilon P) leaf,
        ¬ X.IsThirtyThreeB := by
    intro leaf X piece
    rw [qualified_outputMolecule input.full P leaf] at piece
    exact c12_not_thirtyThreeB_of_shape
      (source.molecule.data.incidence.largeRoot_upRunPieces_shape
        source.molecule.wellFormed.linePathWellFormed source.molecule.wellFormed.parentAcyclic
        (source.molecule.data.incidence.isRegular_of_isFull input.full)
        source.molecule.wellFormed.atomsHaveTwoTopPorts
        source.molecule.wellFormed.atomsHaveTwoBottomPorts qual.noTwoOvSegments
        (source.molecule.data.incidence.largeRoot_noCTopFixedEnd_of_isFull input.full)
        P.run.run X piece)
  let output : Proposition97NormalizedError.Output constants input :=
    { word := largeRootWord (d := d) input.full epsilon P
      legal := fun leaf => largeRootWord_legal input.full P leaf
      leafCount := qualified_leafCount constants hbase hlog input.toQualifiedSourceInput P
      classified := fun leaf =>
        qualified_classified input.toQualifiedSourceInput qual.noTwoOvSegments P leaf
      paidOnce := fun leaf => qualified_gainPaidOnce input.toQualifiedSourceInput P leaf
      estimate := fun leaf =>
        errorFinale_nineFiftyOne_of_count hd constants.cThirteen_pos hsmall
          (qualified_error_count source hE input.toQualifiedSourceInput P leaf) }
  exact ⟨output, normalizedErrorLowerNoWeakExport_of_noThirtyThreeB output noB⟩

/-- **Proposition 9.7 at the standard caps with the lower no-weak export**, for
one constant tuple and one threshold: the regular family and the normalized
`F^err` candidates. -/
theorem c12_prop97_export (d L Gamma : ℕ) (dimension : 2 ≤ d) (positiveLayers : 0 < L) :
    ∃ constants : CombinationConstants,
      constants.caseBase = (68719476736 : ℝ) ∧
      ∃ epsilonZero : ℝ, 0 < epsilonZero ∧ epsilonZero ≤ 1 ∧
        (∀ parameters : Proposition325Parameters,
          parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
          parameters.epsilon < epsilonZero →
          ∀ (ell : PositiveCumulantLayerIndex parameters.L) (source : InitialGainMolecule),
            QualifiedMember (parameters.fParameters ell) .regular source →
            ∀ input : QualifiedSourceInput source .regular d parameters.epsilon,
              ActualInputAligned parameters input →
              ∃ output : Output constants.toConstants input,
                Boltzmann.Molecule.MixedFixedRootComposition.Blocks.LowerNoWeakExport output) ∧
        (∀ parameters : Proposition325Parameters,
          parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
          parameters.epsilon < epsilonZero →
          ∀ (ell : PositiveCumulantLayerIndex parameters.L) (source : InitialGainMolecule),
            Proposition97NormalizedError.Member (parameters.fParameters ell) source →
            ∀ input : Proposition97NormalizedError.SourceInput source d parameters.epsilon,
              ActualInputAligned parameters input.toQualifiedSourceInput →
              ∃ output : Proposition97NormalizedError.Output constants.toConstants input,
                NormalizedErrorLowerNoWeakExport output) := by
  obtain ⟨constants, caseBase, thirteen, relation, largeRootGain, epsilonZero, positive, small,
    complementary⟩ := c12_reduction_one_complementary_export d L Gamma dimension positiveLayers
  have hbase : 2 ≤ constants.caseBase := by
    rw [caseBase]
    norm_num
  obtain ⟨epsilonOne, onePositive, oneLe, smallRoot⟩ := c12_small_root_export d L Gamma dimension
    constants thirteen epsilonZero positive complementary
  refine ⟨constants, caseBase, epsilonOne, onePositive, oneLe.trans small, ?_, ?_⟩
  · intro parameters compatible sameL sameGamma epsilonSmall ell source member input aligned
    by_cases range : (rootCard source : ℝ) < constants.cTwelve⁻¹ * (source.definition71Rho : ℝ)
    · exact smallRoot parameters compatible sameL sameGamma epsilonSmall ell source
        (SmallRootClauses.of_regular member) range input aligned
    · exact c12_largeRoot_output_export constants hbase largeRootGain member (le_of_not_gt range)
        (one_le_abs_log_epsilon parameters) input
  · intro parameters compatible sameL sameGamma epsilonSmall ell source member input aligned
    by_cases range : (source.definition71Rho : ℝ) ≤
        constants.cStar * constants.cThirteen * (rootCard source : ℝ)
    · exact errorFinale_normalizedOutput_export constants.toConstants hbase member range
        (one_le_abs_log_epsilon parameters) input
    · have smallRootRange : (rootCard source : ℝ) <
          constants.cTwelve⁻¹ * (source.definition71Rho : ℝ) :=
        smallRoot_of_errorRange constants.cTwelve_pos relation (Nat.cast_nonneg _)
          (lt_of_not_ge range)
      obtain ⟨out, exported⟩ := smallRoot parameters compatible sameL sameGamma epsilonSmall ell
        source (SmallRootClauses.of_normalizedError member) smallRootRange
        input.toQualifiedSourceInput aligned
      exact ⟨normalizedOutput_of_output input out, normalizedOutput_of_output_export out exported⟩

end

end Boltzmann.HardSphere.Proposition97Qualified
