module

public import Boltzmann.HardSphere.Section5ActualErrorResidualBound
public import Boltzmann.HardSphere.Section5ActualResidualPropagationBound
public import Boltzmann.HardSphere.Section5ActualNextResidualIntegrable

/-!
# The actual error satisfies the two-error inequality

Keep the original next residual unchanged. The finite native error-region
residual budget is combined with the absolute regular propagated residual
to form the second error. The first error is the positive part of the
original one-layer error magnitude after removing this budget. The proved
original marked class bound controls it by the geometric ALL-H sum, even
when that sum is infinite.

Both errors are genuine L1 functions. The second has the literal union of
regular and error class bounds. The paper's additional quantitative class
count is a separate step and is not assumed here.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualErrorSplit
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Section4ActualAE
open Section5GeometricCSourceWeight Section5ActualResidualPropagationBound
open scoped NNReal BigOperators ENNReal
noncomputable section

private theorem tensor_source_read {d : ℕ} (M : LabeledMolecule)
    (bounds : ∀ line, M.labels line ∈ Finset.Icc 1 M.data.incidence.lineCount)
    (labelsFull : M.labels.labelSet = Finset.Icc 1 M.data.incidence.lineCount)
    (factor : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (initial : Configuration d M.data.incidence.lineCount) :
    actualCoherentTensorDensity M.data.incidence.lineCount factor cumulant
        ((paperConfigurationMeasurableEquiv d M.data.incidence.lineCount).symm initial) =
      ∑' H : {H : Finset ℕ // H ∈ M.labels.labelSet.powerset},
        sourceInput M H.1 (Finset.mem_powerset.mp H.2) factor (cumulant.coherent.value H.1) initial := by
  let lines : M.data.incidence.Line ≃ Definition46ParticleLabel M.data.incidence.lineCount :=
    Equiv.ofBijective (fun line => ⟨M.labels line, bounds line⟩) (by
      constructor
      · intro first second equal
        exact M.labels.injective (congrArg Subtype.val equal)
      · intro label
        obtain ⟨line, same⟩ := (M.labels.mem_labelSet label.1).mp (labelsFull.symm ▸ label.2)
        exact ⟨line, Subtype.ext same⟩)
  let physical : Definition51FullConfiguration d M.data.incidence.lineCount :=
    fun label => initial (lines.symm label).val
  let subsets : {H : Finset ℕ // H ∈ M.labels.labelSet.powerset} ≃
      {H : Finset ℕ // H ⊆ Finset.Icc 1 M.data.incidence.lineCount} :=
    Equiv.subtypeEquivRight (fun H => by rw [Finset.mem_powerset, labelsFull])
  have sourceRead (H : {H : Finset ℕ // H ∈ M.labels.labelSet.powerset}) :
      sourceInput M H.1 (Finset.mem_powerset.mp H.2) factor (cumulant.coherent.value H.1) initial =
        (∏ label : Definition46ParticleLabel M.data.incidence.lineCount,
          if label.1 ∈ H.1 then 1 else factor (physical label)) *
          cumulant.coherent.value H.1
            (fun label => physical ⟨label.1, labelsFull ▸ (Finset.mem_powerset.mp H.2 label.2)⟩) := by
    unfold sourceInput
    apply congrArg₂ (· * ·)
    · apply Fintype.prod_equiv lines
      intro line
      change (if M.labels line ∈ H.1 then 1 else factor (initial line.val)) =
        if M.labels line ∈ H.1 then 1 else factor (initial (lines.symm (lines line)).val)
      rw [Equiv.symm_apply_apply]
    · apply congrArg (cumulant.coherent.value H.1)
      funext label
      let selected := ((M.labels.linesLabeledByEquiv H.1 (Finset.mem_powerset.mp H.2)).symm label).1
      have labelRead : M.labels selected = label.1 :=
        congrArg Subtype.val ((M.labels.linesLabeledByEquiv H.1 (Finset.mem_powerset.mp H.2)).apply_symm_apply label)
      change initial selected.val = initial (lines.symm ⟨label.1, _⟩).val
      apply congrArg (fun line : M.data.incidence.Line => initial line.val)
      apply lines.injective
      rw [Equiv.apply_symm_apply]
      exact Subtype.ext labelRead
  have physicalTensor : actualCoherentTensorDensity M.data.incidence.lineCount factor cumulant physical =
      ∑' H : {H : Finset ℕ // H ∈ M.labels.labelSet.powerset},
        sourceInput M H.1 (Finset.mem_powerset.mp H.2) factor (cumulant.coherent.value H.1) initial := by
    unfold actualCoherentTensorDensity
    rw [← subsets.tsum_eq]
    exact tsum_congr (fun H => (sourceRead H).symm)
  let paper := (paperConfigurationMeasurableEquiv d M.data.incidence.lineCount).symm initial
  let index := Identity.equivFin.symm.trans lines
  let permutation := index.symm.trans (paperParticleLabelEquivFin M.data.incidence.lineCount).symm
  have physicalRead : (fun label => paper (permutation label)) = physical := by
    funext label
    change (paperConfigurationMeasurableEquiv d M.data.incidence.lineCount).symm initial
      ((paperParticleLabelEquivFin M.data.incidence.lineCount).symm (index.symm label)) = _
    rw [paperConfigurationMeasurableEquiv_symm_apply, Equiv.apply_symm_apply]
    rfl
  have symmetric := actualCoherentTensorDensity_symmetric M.data.incidence.lineCount factor cumulant permutation paper
  have physicalTensorRead := congrArg
    (fun z : Definition51FullConfiguration d M.data.incidence.lineCount =>
      actualCoherentTensorDensity M.data.incidence.lineCount factor cumulant z) physicalRead
  exact symmetric.symm.trans (physicalTensorRead.trans physicalTensor)

private abbrev Anchor {ell s : ℕ} {parameters : Definition57Parameters}
    (cls : Definition511FError parameters ell s) := Definition537PhysicalErrorTailPlacementAnchor cls
      (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
        (definition537Definition511FErrorParticleCount cls - s) cls le_rfl)

private theorem orbit_bounds {ell s : ℕ} {parameters : Definition57Parameters}
    (cls : Definition511FError parameters ell s) (anchor : Anchor cls)
    (full : anchor.representative.1.data.IsFull) (permutation : NonrootLinePermutation anchor.representative.1) :
    let retained := errorAnchorFullSectorClass cls le_rfl anchor full permutation
      (definition537Definition511FErrorParticleCount cls - s) le_rfl
    let M := (fullErrorRetainedOneLayer retained).molecule
    (∀ line, M.labels line ∈ Finset.Icc 1 M.data.incidence.lineCount) ∧
      M.labels.labelSet = Finset.Icc 1 M.data.incidence.lineCount := by
  let retained := errorAnchorFullSectorClass cls le_rfl anchor full permutation
    (definition537Definition511FErrorParticleCount cls - s) le_rfl
  let M := (fullErrorRetainedOneLayer retained).molecule
  have count : M.data.incidence.lineCount = s + (definition537Definition511FErrorParticleCount cls - s) := by
    have native := (errorAnchorFullSectorClass_native cls le_rfl anchor full permutation
      (definition537Definition511FErrorParticleCount cls - s) le_rfl).2
    have contains := definition537_rootIndex_le_definition511FErrorParticleCount cls
    exact native.trans (by omega)
  have bounds (line : M.data.incidence.Line) : M.labels line ∈ Finset.Icc 1 M.data.incidence.lineCount :=
    (Iff.of_eq (congrArg (fun n => M.labels line ∈ Finset.Icc 1 n) count)).mpr
      (fullErrorRetained_labelBounds retained line)
  refine ⟨bounds, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro label member
    obtain ⟨line, rfl⟩ := (M.labels.mem_labelSet label).mp member
    exact bounds line
  · simp only [LineLabeling.card_labelSet, Nat.card_Icc, Nat.add_sub_cancel]
    exact M.data.incidence.particleLineNumber_eq_lineCount.ge

private theorem ofReal_sum_le {I : Type*} [Fintype I] (term : I → ℝ) :
    ENNReal.ofReal (∑ i, term i) ≤ ∑ i, ENNReal.ofReal (term i) := by
  have bound (indices : Finset I) : ENNReal.ofReal (∑ i ∈ indices, term i) ≤
      ∑ i ∈ indices, ENNReal.ofReal (term i) := by
    induction indices using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, ENNReal.ofReal_zero, le_refl]
    | @insert i indices absent ih =>
      rw [Finset.sum_insert absent, Finset.sum_insert absent]
      exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)
  exact bound Finset.univ

variable {d ell s : ℕ} {parameters : Definition57Parameters}
  (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (tau : PositiveLayerWidth) (caps : ℕ → ℕ) (L : ℕ)
  (f0 : OneParticleProbabilityDensity d) (residual : ∀ N, Configuration d N → ℝ)

/-- The first error uses the original error magnitude and the proved finite
native residual budget. The potentially infinite geometric row is not
converted to a real function. -/
def actualNextErrorOne (head : Configuration d s) : ℝ :=
  max (|actualOneLayerCorrelationError (ell := ell) two hd positive tau caps L f0 head| -
    actualErrorResidualBudget (parameters := parameters) (ell := ell) hd positive tau residual head) 0

/-- The second error includes both the complete original regular residual
and the complete original error-region absolute residual budget. -/
def actualNextErrorTwo (head : Configuration d s) : ℝ :=
  |∑' cls : Definition511F parameters ell s,
    actualRegularClassPropagatedResidual two hd positive tau cls residual head| +
    actualErrorResidualBudget (parameters := parameters) (ell := ell) hd positive tau residual head

/-- The actual next residual satisfies the paper's two-error inequality.
The first error has the original ALL-H geometric bound; both errors are L1,
and the second is bounded by the literal union of the regular and error
class norm sums. No next formula, output L1 or quantitative count is an input. -/
theorem actualNextErrors_spec
    (ellPositive : 1 ≤ ell)
    (capPositive : ∀ layer, 1 ≤ layer → layer ≤ L → 1 ≤ caps layer)
    (capNext : caps (L + 1) = parameters.Lambda) (finite : ∀ point, f0 point ≠ ⊤)
    (factor : PhasePoint d → ℝ) (factorL1 : Integrable factor)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (previousL1 : ∀ H, Integrable (cumulant.coherent.value H))
    (residualL1 : ∀ N, Integrable (residual N))
    (previousExpansion : ∀ N, ∀ᵐ initial : Configuration d N ∂volume,
      actualSignedCorrelation epsilon
          (actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0) N initial =
        actualCoherentTensorDensity N factor cumulant
          ((paperConfigurationMeasurableEquiv d N).symm initial) + residual N initial) :
    Integrable (actualNextErrorOne (ell := ell) (s := s) two hd positive tau caps L f0 residual) ∧
      Integrable (actualNextErrorTwo (ell := ell) (s := s) two hd positive tau residual) ∧
      (∀ᵐ head : Configuration d s ∂volume,
        |actualNextLayerResidual (ell := ell) two hd positive tau caps L f0 residual s head| ≤
          |actualNextErrorOne (ell := ell) two hd positive tau caps L f0 residual head| +
            |actualNextErrorTwo (ell := ell) two hd positive tau residual head| ∧
        ENNReal.ofReal |actualNextErrorOne (ell := ell) two hd positive tau caps L f0 residual head| ≤
          ∑' cls : Definition511FError parameters ell s,
            actualErrorClassMarkedPositiveRow hd positive tau cls factor cumulant.coherent head) ∧
      (∫ head : Configuration d s, |actualNextErrorTwo (ell := ell) two hd positive tau residual head|) ≤
        (∑' cls : Definition511F parameters ell s,
          epsilon ^ (-(((d - 1) * (definition537Definition511FParticleCount cls - s) : ℕ) : ℤ)) *
            ∫ initial : Configuration d (definition537Definition511FParticleCount cls),
              |residual (definition537Definition511FParticleCount cls) initial|) +
        (∑' cls : Definition511FError parameters ell s,
          epsilon ^ (-(((d - 1) * (definition537Definition511FErrorParticleCount cls - s) : ℕ) : ℤ)) *
            ∫ initial : Configuration d (definition537Definition511FErrorParticleCount cls),
              |residual (definition537Definition511FErrorParticleCount cls) initial|) := by
  letI : Finite (Definition511FError parameters ell s) := definition511FError_finite
  letI : Fintype (Definition511FError parameters ell s) := Fintype.ofFinite _
  let regular := fun head : Configuration d s => ∑' cls : Definition511F parameters ell s,
    actualRegularClassPropagatedResidual two hd positive tau cls residual head
  let original := actualOneLayerCorrelationError (ell := ell) (s := s) two hd positive tau caps L f0
  let budget := actualErrorResidualBudget (parameters := parameters) (ell := ell) (s := s) hd positive tau residual
  have regularBound := actualRegularPropagatedResidualSum_L1_bound (ell := ell) (s := s)
    two hd positive tau f0 finite residual residualL1
  have errorBound := actualErrorResidualBudget_spec (ell := ell) (s := s) hd positive tau
    (by omega : 1 ≤ parameters.Lambda) f0 finite residual residualL1
  have next := actualNextLayerResidual_spec two hd positive tau ellPositive caps L capPositive capNext
    f0 finite factor factorL1 cumulant previousL1 residual residualL1 previousExpansion s
  have originalL1 : Integrable original := (next.1.sub regularBound.1).congr
    (Filter.Eventually.of_forall fun head => by
      change (regular head + original head) - regular head = original head
      ring)
  have firstL1 : Integrable (actualNextErrorOne (ell := ell) (s := s) two hd positive tau caps L f0 residual) :=
    (originalL1.abs.sub errorBound.1).sup (integrable_zero _ _ _)
  have secondL1 : Integrable (actualNextErrorTwo (ell := ell) (s := s) two hd positive tau residual) :=
    regularBound.1.abs.add errorBound.1
  have secondNonnegative (head : Configuration d s) :
      0 ≤ actualNextErrorTwo (ell := ell) two hd positive tau residual head :=
    add_nonneg (abs_nonneg _) (errorBound.2.1 head).1
  have each (cls : Definition511FError parameters ell s) :=
    ae_actualErrorCorrelationClassTerm_markedBound hd positive tau caps L f0 cls
      (by omega : 1 ≤ parameters.Lambda) finite factor factorL1 cumulant.coherent previousL1 residual residualL1 (by
        intro present full permutation
        let anchor := Classical.choice present
        let retained := errorAnchorFullSectorClass cls le_rfl anchor full permutation
          (definition537Definition511FErrorParticleCount cls - s) le_rfl
        let M := (fullErrorRetainedOneLayer retained).molecule
        have bounds := orbit_bounds cls anchor full permutation
        have read := tensor_source_read M bounds.1 bounds.2 factor cumulant
        filter_upwards [previousExpansion M.data.incidence.lineCount] with initial equal
        have equal' : actualSignedCorrelation epsilon
            (actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0)
            M.data.incidence.lineCount initial =
          actualCoherentTensorDensity M.data.incidence.lineCount factor cumulant
            ((paperConfigurationMeasurableEquiv d M.data.incidence.lineCount).symm initial) +
              residual M.data.incidence.lineCount initial := equal
        rw [← tsum_fintype (L := .unconditional _)]
        exact equal'.trans (congrArg (fun value => value + residual M.data.incidence.lineCount initial) (read initial)))
  have markedBound : ∀ᵐ head : Configuration d s ∂volume,
      ENNReal.ofReal |original head| ≤
        (∑' cls : Definition511FError parameters ell s,
          actualErrorClassMarkedPositiveRow hd positive tau cls factor cumulant.coherent head) +
          ENNReal.ofReal (budget head) := by
    filter_upwards [ae_actualCorrelation_expansion (s := s) two hd positive tau ellPositive caps L
      capPositive capNext f0 finite, ae_all_iff.mpr each] with head expansion classes
    have originalBound := expansion.2
    simp only [tsum_fintype] at originalBound
    have summed := Finset.sum_le_sum (fun cls (_ : cls ∈ (Finset.univ : Finset (Definition511FError parameters ell s))) => classes cls)
    rw [Finset.sum_add_distrib] at summed
    have total := (ENNReal.ofReal_le_ofReal originalBound).trans
      ((ofReal_sum_le (fun cls : Definition511FError parameters ell s =>
        actualErrorCorrelationClassTerm hd positive tau caps L f0 cls head)).trans summed)
    have budgetRead := (errorBound.2.1 head).2
    simp only [tsum_fintype] at budgetRead
    rw [← budgetRead] at total
    simpa only [tsum_fintype] using total
  refine ⟨firstL1, secondL1, ?_, ?_⟩
  · filter_upwards [markedBound] with head marked
    have budgetNonnegative : 0 ≤ budget head := (errorBound.2.1 head).1
    have firstNonnegative : 0 ≤ actualNextErrorOne (ell := ell) two hd positive tau caps L f0 residual head :=
      le_max_right _ _
    constructor
    · rw [abs_of_nonneg firstNonnegative, abs_of_nonneg (secondNonnegative head)]
      change |regular head + original head| ≤ max (|original head| - budget head) 0 +
        (|regular head| + budget head)
      have leftover := le_max_left (|original head| - budget head) 0
      have triangle := abs_add_le (regular head) (original head)
      linarith
    · rw [abs_of_nonneg firstNonnegative]
      change ENNReal.ofReal (max (|original head| - budget head) 0) ≤ _
      rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le, ENNReal.ofReal_sub _ budgetNonnegative]
      exact tsub_le_iff_right.mpr marked
  · simp_rw [abs_of_nonneg (secondNonnegative _)]
    change (∫ head, |regular head| + budget head) ≤ _
    rw [integral_add regularBound.1.abs errorBound.1]
    exact add_le_add regularBound.2 errorBound.2.2

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualErrorSplit



namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualErrorSplit

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Section4ActualAE
open Section5GeometricCSourceWeight
open scoped NNReal BigOperators ENNReal

noncomputable section

/-- The original first error is bounded by the actual complete PAPER all-H
class rows. The previous expansion is read at each orbit's literal native
particle count. Its original finite propagated residual budget is removed
by the existing max definition; no geometric row is used. -/
theorem ae_actualNextErrorOne_paperMarkedBound
    {d ell s : ℕ} {parameters : Definition57Parameters}
    (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d)
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (caps : ℕ → ℕ) (L : ℕ) (f0 : OneParticleProbabilityDensity d)
    (residual : ∀ N, Configuration d N → ℝ)
    (ellPositive : 1 ≤ ell)
    (capPositive : ∀ layer, 1 ≤ layer → layer ≤ L → 1 ≤ caps layer)
    (capNext : caps (L + 1) = parameters.Lambda) (finite : ∀ point, f0 point ≠ ⊤)
    (factor : PhasePoint d → ℝ) (factorL1 : Integrable factor)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (previousL1 : ∀ H, Integrable (cumulant.coherent.value H))
    (residualL1 : ∀ N, Integrable (residual N))
    (previousExpansion : ∀ N, ∀ᵐ initial : Configuration d N ∂volume,
      actualSignedCorrelation epsilon
          (actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0) N initial =
        actualCoherentTensorDensity N factor cumulant
          ((paperConfigurationMeasurableEquiv d N).symm initial) + residual N initial) :
    ∀ᵐ head : Configuration d s ∂volume,
      ENNReal.ofReal |actualNextErrorOne (ell := ell) two hd positive tau caps L f0 residual head| ≤
        ∑' cls : Definition511FError parameters ell s,
          actualErrorClassPaperMarkedRow hd positive tau cls factor cumulant.coherent head := by
  letI : Finite (Definition511FError parameters ell s) := definition511FError_finite
  letI : Fintype (Definition511FError parameters ell s) := Fintype.ofFinite _
  let original := actualOneLayerCorrelationError (ell := ell) (s := s) two hd positive tau caps L f0
  let budget := actualErrorResidualBudget (parameters := parameters) (ell := ell) (s := s) hd positive tau residual
  have errorBudget := actualErrorResidualBudget_spec (ell := ell) (s := s) hd positive tau
    (by omega : 1 ≤ parameters.Lambda) f0 finite residual residualL1
  have each (cls : Definition511FError parameters ell s) :=
    ae_actualErrorCorrelationClassTerm_paperMarkedBound hd positive tau caps L f0 cls
      (by omega : 1 ≤ parameters.Lambda) finite factor factorL1 cumulant.coherent previousL1
      residual residualL1 (by
        intro present full permutation
        let anchor := Classical.choice present
        let retained := errorAnchorFullSectorClass cls le_rfl anchor full permutation
          (definition537Definition511FErrorParticleCount cls - s) le_rfl
        let M := (fullErrorRetainedOneLayer retained).molecule
        have bounds := orbit_bounds cls anchor full permutation
        have read := tensor_source_read M bounds.1 bounds.2 factor cumulant
        filter_upwards [previousExpansion M.data.incidence.lineCount] with initial equal
        have equal' : actualSignedCorrelation epsilon
            (actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0)
            M.data.incidence.lineCount initial =
          actualCoherentTensorDensity M.data.incidence.lineCount factor cumulant
            ((paperConfigurationMeasurableEquiv d M.data.incidence.lineCount).symm initial) +
              residual M.data.incidence.lineCount initial := equal
        rw [← tsum_fintype (L := .unconditional _)]
        exact equal'.trans (congrArg
          (fun value => value + residual M.data.incidence.lineCount initial) (read initial)))
  filter_upwards [ae_actualCorrelation_expansion (s := s) two hd positive tau ellPositive caps L
    capPositive capNext f0 finite, ae_all_iff.mpr each] with head expansion classes
  have originalBound := expansion.2
  simp only [tsum_fintype] at originalBound
  have summed := Finset.sum_le_sum (fun cls (_ : cls ∈ (Finset.univ : Finset (Definition511FError parameters ell s))) =>
    classes cls)
  rw [Finset.sum_add_distrib] at summed
  have total := (ENNReal.ofReal_le_ofReal originalBound).trans
    ((ofReal_sum_le (fun cls : Definition511FError parameters ell s =>
      actualErrorCorrelationClassTerm hd positive tau caps L f0 cls head)).trans summed)
  have budgetRead := (errorBudget.2.1 head).2
  simp only [tsum_fintype] at budgetRead
  rw [← budgetRead] at total
  have paperBound : ENNReal.ofReal |original head| ≤
      (∑' cls : Definition511FError parameters ell s,
        actualErrorClassPaperMarkedRow hd positive tau cls factor cumulant.coherent head) +
          ENNReal.ofReal (budget head) := by
    simpa only [tsum_fintype] using total
  have budgetNonnegative : 0 ≤ budget head := (errorBudget.2.1 head).1
  have firstNonnegative :
      0 ≤ actualNextErrorOne (ell := ell) two hd positive tau caps L f0 residual head :=
    le_max_right _ _
  rw [abs_of_nonneg firstNonnegative]
  change ENNReal.ofReal (max (|original head| - budget head) 0) ≤ _
  rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le,
    ENNReal.ofReal_sub _ budgetNonnegative]
  exact tsub_le_iff_right.mpr paperBound

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualErrorSplit
