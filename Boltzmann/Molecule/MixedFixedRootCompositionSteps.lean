module

public import Boltzmann.Molecule.MixedFixedRootCompositionStatement

/-!
# Normalized one-step laws of the existing co-singleton leaf kinds

Locked arXiv:2408.07818v3, Proposition 8.14 and its normalization: the
powers `|E∗| - 2|M|` of the two outputs of a cut add up to that of the
parent (printed p. 72). One co-step of a co-spine therefore reads

  `ε(M) ∫ Q dμ_M = ε(M₁) ∫ ε(M₂) ∫ Q dK(state) dμ_{M₁}(state)`,

with the free output `M₁` outside and the fixed leaf `M₂` inside, at the
copied boundary of the SAME free state.

This file states that law (`KeptStepLaw`) for one kept leaf, derives it from
an unnormalized source identity by the exact one-cut epsilon product
(`generalCutOutput_associatedEpsilonFactor_mul`), and proves it for the four
existing kinds by their published source theorems, used with exactly their
hypotheses: `normal_step_source`, `same_side_step_source`,
`mixed_step_source` and `ActualNormalCRecoveredStep.lintegral_original_eq_free_step`.

Not claimed: the law for the two new kinds (C `{2}`, isolated leaf), which
are separate producers, or any statement about a whole co-spine.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputNormalization
open ActualProfileCutTree ActualNativeFreeSpine ActualGeneralFreeFullness
open scoped ENNReal

noncomputable section

/-- **The normalized one-step law of a kept leaf** (Proposition 8.14 at one
co-step): the parent's normalized full source equals the free output's
normalized full source of the leaf's normalized native step integral. -/
def KeptStepLaw {data : MoleculeData} {wf : data.WellFormed}
    {selection : Finset data.incidence.Atom} (step : KeptStep data wf selection) : Prop :=
  ∀ (full : data.IsFull) (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
    ∀ (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞), Measurable Q →
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
          (∫⁻ state, Q state ∂actualSource data wf d epsilon) =
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d
            (generalCutOutputData data wf selection true).incidence epsilon) *
          ∫⁻ state, ENNReal.ofReal (definition73AssociatedEpsilonFactor d
              (generalCutOutputData data wf selection false).incidence epsilon) *
            ∫⁻ output, Q output ∂step.kernel full d epsilon state
            ∂actualSource (generalCutOutputData data wf selection true)
              (generalCutOutputData_wellFormed data wf selection true) d epsilon

/-- The exact one-cut epsilon split, with the leaf factor moved inside the
free integral. No integral is cancelled; only the positive scalar algebra. -/
theorem normalized_cut_factor (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (d : ℕ) {epsilon : ℝ} (he : 0 < epsilon)
    (F : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf selection true).incidence → ℝ≥0∞) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
      (∫⁻ state, F state ∂actualSource (generalCutOutputData data wf selection true)
        (generalCutOutputData_wellFormed data wf selection true) d epsilon) =
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (generalCutOutputData data wf selection true).incidence epsilon) *
      (∫⁻ state, ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData data wf selection false).incidence epsilon) * F state
        ∂actualSource (generalCutOutputData data wf selection true)
          (generalCutOutputData_wellFormed data wf selection true) d epsilon) := by
  have nonnegative : 0 ≤ definition73AssociatedEpsilonFactor d
      (generalCutOutputData data wf selection true).incidence epsilon := zpow_nonneg he.le _
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul nonnegative,
    generalCutOutput_associatedEpsilonFactor_mul data wf selection d he.ne']

/-- An unnormalized source identity for a kept leaf gives its normalized
one-step law. The identity is the only input; it is supplied below by the
existing published producers for the existing kinds. -/
theorem keptStepLaw_of_source {data : MoleculeData} {wf : data.WellFormed}
    {selection : Finset data.incidence.Atom} (step : KeptStep data wf selection)
    (source : ∀ (full : data.IsFull) (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞),
        Measurable Q →
        (∫⁻ state, Q state ∂actualSource data wf d epsilon) =
          ∫⁻ state, ∫⁻ output, Q output ∂step.kernel full d epsilon state
            ∂actualSource (generalCutOutputData data wf selection true)
              (generalCutOutputData_wellFormed data wf selection true) d epsilon) :
    KeptStepLaw step := by
  intro full d hd epsilon he Q hQ
  rw [source full d hd epsilon he Q hQ]
  exact normalized_cut_factor data wf selection d he _

/-- Existing normal O `{3}` leaf: `normal_step_source`. -/
theorem keptStepLaw_normalThree {data target : MoleculeData} {wf : data.WellFormed}
    (deletion : ODeletion data target)
    (shape : (generalCutOutputData data wf (Finset.univ.erase deletion.site.atom)
      false).incidence.PieceIsThree Finset.univ Finset.univ) :
    KeptStepLaw (KeptStep.normalThree (wf := wf) deletion shape) := by
  apply keptStepLaw_of_source
  intro full d _ epsilon _ Q hQ
  let K := normalStepKernel deletion full shape d epsilon
  change (∫⁻ state, Q state ∂actualSource data deletion.sourceWellFormed d epsilon) =
    ∫⁻ state, ∫⁻ output, Q output ∂K state ∂actualSource _ _ d epsilon
  rw [normal_step_source deletion full shape d epsilon,
    Measure.lintegral_bind K.measurable.aemeasurable hQ.aemeasurable]

/-- Existing same-side O `{2}` leaf: `same_side_step_source`. -/
theorem keptStepLaw_sameSideTwo {data target : MoleculeData} {wf : data.WellFormed}
    (deletion : ODeletion data target)
    (shape : (generalCutOutputData data wf (Finset.univ.erase deletion.site.atom)
      false).incidence.PieceIsTwo Finset.univ Finset.univ)
    (sameSide :
      (∀ edge : (generalCutOutputData data wf (Finset.univ.erase deletion.site.atom)
          false).incidence.Edge,
        edge ∈ (generalCutOutputData data wf (Finset.univ.erase deletion.site.atom)
          false).incidence.fixedEndEdges ↔
        (generalCutOutputData data wf (Finset.univ.erase deletion.site.atom)
          false).incidence.IsBottomEnd edge) ∨
      (∀ edge : (generalCutOutputData data wf (Finset.univ.erase deletion.site.atom)
          false).incidence.Edge,
        edge ∈ (generalCutOutputData data wf (Finset.univ.erase deletion.site.atom)
          false).incidence.fixedEndEdges ↔
        (generalCutOutputData data wf (Finset.univ.erase deletion.site.atom)
          false).incidence.IsTopEnd edge)) :
    KeptStepLaw (KeptStep.sameSideTwo (wf := wf) deletion shape sameSide) := by
  apply keptStepLaw_of_source
  intro full d _ epsilon _ Q hQ
  let K := sameSideStepKernel deletion full shape sameSide d epsilon
  change (∫⁻ state, Q state ∂actualSource data deletion.sourceWellFormed d epsilon) =
    ∫⁻ state, ∫⁻ output, Q output ∂K state ∂actualSource _ _ d epsilon
  rw [same_side_step_source deletion full shape sameSide d epsilon,
    Measure.lintegral_bind K.measurable.aemeasurable hQ.aemeasurable]

/-- Existing top/bottom O `{2}` leaf: `mixed_step_source`. -/
theorem keptStepLaw_mixedTwo {data target : MoleculeData} {wf : data.WellFormed}
    (deletion : ODeletion data target)
    (shape : (generalCutOutputData data wf (Finset.univ.erase deletion.site.atom)
      false).incidence.PieceIsTwo Finset.univ Finset.univ)
    (upper lower : (generalCutOutputData data wf (Finset.univ.erase deletion.site.atom)
      false).incidence.Port)
    (upperSide : (generalCutOutputData data wf (Finset.univ.erase deletion.site.atom)
      false).incidence.portSide upper = .top)
    (lowerSide : (generalCutOutputData data wf (Finset.univ.erase deletion.site.atom)
      false).incidence.portSide lower = .bottom)
    (upperFixed : (generalCutOutputData data wf (Finset.univ.erase deletion.site.atom)
      false).incidence.edgeForm ((generalCutOutputData data wf
        (Finset.univ.erase deletion.site.atom) false).incidence.portEdge upper) =
          .nonemptyEnd .fixed)
    (lowerFixed : (generalCutOutputData data wf (Finset.univ.erase deletion.site.atom)
      false).incidence.edgeForm ((generalCutOutputData data wf
        (Finset.univ.erase deletion.site.atom) false).incidence.portEdge lower) =
          .nonemptyEnd .fixed) :
    KeptStepLaw (KeptStep.mixedTwo (wf := wf) deletion shape upper lower upperSide lowerSide
      upperFixed lowerFixed) := by
  apply keptStepLaw_of_source
  intro full d _ epsilon _ Q hQ
  let K := mixedStepKernel deletion full shape upper lower upperSide lowerSide
    upperFixed lowerFixed d epsilon
  change (∫⁻ state, Q state ∂actualSource data deletion.sourceWellFormed d epsilon) =
    ∫⁻ state, ∫⁻ output, Q output ∂K state ∂actualSource _ _ d epsilon
  rw [mixed_step_source deletion full shape upper lower upperSide lowerSide
      upperFixed lowerFixed d epsilon,
    Measure.lintegral_bind K.measurable.aemeasurable hQ.aemeasurable]

/-- Existing normal C `{3}` leaf with its top-first or bottom-last schedule:
`ActualNormalCRecoveredStep.lintegral_original_eq_free_step` at the
canonical schedule and family, with its positivity hypotheses. -/
theorem keptStepLaw_normalC {data : MoleculeData} {wf : data.WellFormed}
    (site : data.incidence.Atom) (kind : data.incidence.atomKind site = .C)
    (shape : (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry data site) :
    KeptStepLaw (KeptStep.normalC (wf := wf) site kind shape geometry) := by
  apply keptStepLaw_of_source
  intro full d hd epsilon he Q hQ
  exact ActualNormalCRecoveredStep.lintegral_original_eq_free_step data wf site full kind shape
    geometry (canonicalSchedule wf) (canonicalFamily wf) hd he hQ

end

end Boltzmann.Molecule.MixedFixedRootComposition
