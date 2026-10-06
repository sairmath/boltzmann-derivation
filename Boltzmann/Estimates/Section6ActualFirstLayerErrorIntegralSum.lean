module

public import Boltzmann.HardSphere.Section5InitialGainActualErrorWholeBound

/-!
# The actual first-layer error integral on its original whole target

Use the genuine initial-correlation domination before the PAPER operator.
The complete tensor-mark PAPER class rows are AE measurable by their proved
native L1 and the original root chart. Split this finite PAPER sum first,
then apply the existing termwise whole-Q comparison and source injection
to the integral values. The error, initial law and empty-forest target are
unchanged; no geometric measurability or quantitative estimate is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6ActualFirstLayerErrorIntegralSum
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Boltzmann.HardSphere
open Boltzmann.HardSphere.Section4ActualAE
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5ActualFirstErrorWholeBound Section5ActualFullErrorPaperPriorSum
open Section5ActualErrorPaperOrbitCollapse Section5ActualErrorSplit
open Section5ActualConstructedErrorFamily Section5ActualMeasurableLayerApproximation
open Section5ActualResidualFamilyIteration
open scoped NNReal ENNReal BigOperators
noncomputable section

private def tensorMarks (d : ℕ) : Definition514RelabelingCoherentCumulant d where
  value H _ := if H.card = 0 then 1 else 0
  natural := by
    intro source target names root
    have card : target.card = source.card := by
      simpa only [Fintype.card_coe] using (Fintype.card_congr names).symm
    simp only [card]

private theorem tensor_prior_integrable (d : ℕ) (H : Finset ℕ) :
    Integrable (fun root : LabelConfiguration d H => |(tensorMarks d).value H root|) := by
  by_cases empty : H = ∅
  · subst H
    letI (label : ↥(∅ : Finset ℕ)) : IsProbabilityMeasure (volume : Measure (PhasePoint d)) :=
      isEmptyElim label
    haveI : IsProbabilityMeasure (volume : Measure (LabelConfiguration d (∅ : Finset ℕ))) :=
      inferInstance
    simpa only [tensorMarks, Finset.card_empty, ↓reduceIte, abs_one] using
      (integrable_const (1 : ℝ) : Integrable (fun _ : LabelConfiguration d (∅ : Finset ℕ) => (1 : ℝ)))
  · have zero : Integrable (fun _ : LabelConfiguration d H => (0 : ℝ)) :=
      integrable_const_iff.mpr (Or.inl rfl)
    simpa only [tensorMarks, Finset.card_eq_zero, empty, ↓reduceIte, abs_zero] using zero

private theorem paper_root_preserving {d s : ℕ} (M : LabeledMolecule)
    (roots : M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s) :
    MeasurePreserving (fun head : Configuration d s => remark513PaperConfigurationToMoleculeRoot M s roots
      ((paperConfigurationMeasurableEquiv d s).symm head)) volume volume := by
  let index := (remark513RootLineEquivPaperParticleLabel M s roots).trans (paperParticleLabelEquivFin s)
  have read : MeasurableEquiv.piCongrLeft
      (fun _ : RootLine M.data.layers => PhasePoint d) index.symm =
      (fun head : Configuration d s => remark513PaperConfigurationToMoleculeRoot M s roots
        ((paperConfigurationMeasurableEquiv d s).symm head)) := by
    funext head line
    have coordinate := MeasurableEquiv.piCongrLeft_apply_apply index.symm
      (β := fun _ : RootLine M.data.layers => PhasePoint d) head (index line)
    rw [Equiv.symm_apply_apply] at coordinate
    rw [coordinate, remark513PaperConfigurationToMoleculeRoot_apply,
      paperConfigurationMeasurableEquiv_symm_apply]
    rfl
  rw [← read]
  exact volume_measurePreserving_piCongrLeft (fun _ : RootLine M.data.layers => PhasePoint d) index.symm

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {d s : ℕ}

private abbrev Anchor (cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s) :=
  Definition537PhysicalErrorTailPlacementAnchor cls
    (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
      (definition537Definition511FErrorParticleCount cls - s) cls le_rfl)

private instance classFinite : Finite
    (Definition511FError (parameters.definition57ParametersAt ell) ell.1 s) := definition511FError_finite
private instance classFintype : Fintype
    (Definition511FError (parameters.definition57ParametersAt ell) ell.1 s) := Fintype.ofFinite _
private instance targetFintype : Fintype
    (ExactDefinition320FErrorRootFiber (parameters.fParameters ell) (Finset.Icc 1 s)) := Fintype.ofFinite _

private theorem tensor_class_aemeasurable
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (capPositive : 1 ≤ parameters.Lambda ell.1)
    (cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s) :
    AEMeasurable (actualErrorClassPaperMarkedRow hd positive tau cls
      (fun point => (f0 point).toReal) (tensorMarks d)) volume := by
  by_cases present : Nonempty (Anchor cls)
  · let anchor := Classical.choice present
    by_cases full : anchor.representative.1.data.IsFull
    · let retained := errorAnchorFullSectorClass cls le_rfl anchor full 1
        (definition537Definition511FErrorParticleCount cls - s) le_rfl
      let M := (fullErrorRetainedOneLayer retained).molecule
      let roots := (fullErrorRetainedRepresentative_conditions retained).1.1.1.2.2.1
      let rootRead := fun head : Configuration d s => remark513PaperConfigurationToMoleculeRoot M s roots
        ((paperConfigurationMeasurableEquiv d s).symm head)
      let terms := fun H : {H : Finset ℕ // H ∈ M.labels.labelSet.powerset} =>
        fun head : Configuration d s =>
          ENNReal.ofReal (fullErrorPaperPriorIntegral retained H.1 (Finset.mem_powerset.mp H.2)
            hd positive tau (fun point => |(f0 point).toReal|)
            (fun previous => |(tensorMarks d).value H.1 previous|) (rootRead head))
      have factorL1 : Integrable (fun point => (f0 point).toReal) :=
        integrable_toReal_of_lintegral_ne_top f0.measurable_toFun.aemeasurable
          (by rw [f0.lintegral_eq_one]; exact ENNReal.one_ne_top)
      have each (H : {H : Finset ℕ // H ∈ M.labels.labelSet.powerset}) :
          AEMeasurable (terms H) volume := by
        have law := fullErrorPaperPriorIntegral_L1_nonnegative retained H.1
          (Finset.mem_powerset.mp H.2) hd positive tau capPositive f0 finite
          (fun point => |(f0 point).toReal|) factorL1.abs (fun _ => abs_nonneg _)
          (fun previous => |(tensorMarks d).value H.1 previous|) (tensor_prior_integrable d H.1)
          (fun _ => abs_nonneg _)
        exact ((paper_root_preserving M roots).integrable_comp_of_integrable law.1).aestronglyMeasurable.aemeasurable.ennreal_ofReal
      have sumMeasurable : AEMeasurable (fun head : Configuration d s => ∑ H, terms H head) volume :=
        Finset.aemeasurable_fun_sum Finset.univ (fun H _ => each H)
      have same : actualErrorClassPaperMarkedRow hd positive tau cls
          (fun point => (f0 point).toReal) (tensorMarks d) =ᵐ[volume]
          (fun head : Configuration d s => ∑ H, terms H head) := by
        exact ae_actualErrorClassPaperMarkedRow_eq_identity cls present full hd positive tau
          (fun point => (f0 point).toReal) (tensorMarks d)
      exact sumMeasurable.congr same.symm
    · have zero : actualErrorClassPaperMarkedRow hd positive tau cls
          (fun point => (f0 point).toReal) (tensorMarks d) = fun _ => 0 := by
        funext head
        rw [actualErrorClassPaperMarkedRow, dite_eq_left present, dite_eq_right full]
      rw [zero]
      exact aemeasurable_const
  · have zero : actualErrorClassPaperMarkedRow hd positive tau cls
        (fun point => (f0 point).toReal) (tensorMarks d) = fun _ => 0 := by
      funext head
      rw [actualErrorClassPaperMarkedRow, dite_eq_right present]
    rw [zero]
    exact aemeasurable_const

private theorem ofReal_sum_le {I : Type*} [Fintype I] (term : I → ℝ) :
    ENNReal.ofReal (∑ i, term i) ≤ ∑ i, ENNReal.ofReal (term i) := by
  have step (indices : Finset I) :
      ENNReal.ofReal (∑ i ∈ indices, term i) ≤ ∑ i ∈ indices, ENNReal.ofReal (term i) := by
    induction indices using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, ENNReal.ofReal_zero, le_refl]
    | @insert i indices absent ih =>
      rw [Finset.sum_insert absent, Finset.sum_insert absent]
      exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)
  exact step Finset.univ

/-- The same actual first-error family at layer one is bounded in extended
L1 by the individual integrals of its original empty-forest whole target.
The genuine initial law supplies the PAPER input and all required L1. -/
theorem actualConstructedFirstErrorFamily_first_lintegral_le_originalTargetIntegralSum
    (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (ell : PositiveCumulantLayerIndex parameters.L) (first : ell.1 = 1)
    (s : ℕ) (rootCap : s ≤ parameters.A ell.1) :
    let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
    (∫⁻ head : Configuration d s,
      ENNReal.ofReal |actualConstructedFirstErrorFamily parameters hd two f0 ell.1 s head|) ≤
      ∑ target : ExactDefinition320FErrorRootFiber (parameters.fParameters ell) (Finset.Icc 1 s),
        ∫⁻ head : Configuration d s,
          firstErrorTargetWholeMajorant first hd parameters.epsilon_positive parameters.tau fA rootCap target head := by
  let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
  let residual := actualLayerResidualFamily parameters hd two f0 (ell.1 - 1)
  have bounds := Finset.mem_Icc.mp ell.2
  have twoCap := two ell.1 bounds.1 bounds.2
  have capPositive : ∀ n, 1 ≤ n → n ≤ ell.1 - 1 → 1 ≤ parameters.Lambda n := by
    intro n positive bounded
    omega
  have capNext : parameters.Lambda (ell.1 - 1 + 1) = (parameters.definition57ParametersAt ell).Lambda := by
    change parameters.Lambda (ell.1 - 1 + 1) = parameters.Lambda ell.1
    congr 1
    omega
  have original := ae_actualCorrelation_expansion (parameters := parameters.definition57ParametersAt ell)
    (ell := ell.1) (s := s) twoCap hd parameters.epsilon_positive parameters.tau bounds.1
    parameters.Lambda (ell.1 - 1) capPositive capNext f0 finite
  have rows := ae_all_iff.mpr (fun cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s =>
    ae_actualFirstErrorCorrelationClass_le_tensorPaperRow (ell := ell) first hd parameters.epsilon_positive
      parameters.tau f0 finite (by omega) cls)
  have total : ∀ᵐ head : Configuration d s ∂volume,
      ENNReal.ofReal |actualConstructedFirstErrorFamily parameters hd two f0 ell.1 s head| ≤
        ∑ cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s,
          actualErrorClassPaperMarkedRow hd parameters.epsilon_positive parameters.tau cls
            (fun point => (f0 point).toReal) (tensorMarks d) head := by
    filter_upwards [original, rows] with head expansion bounded
    have budgetNonnegative : 0 ≤ actualErrorResidualBudget (parameters := parameters.definition57ParametersAt ell)
        (ell := ell.1) hd parameters.epsilon_positive parameters.tau residual head :=
      tsum_nonneg (fun _ => ENNReal.toReal_nonneg)
    have firstNonnegative : 0 ≤ actualNextErrorOne (parameters := parameters.definition57ParametersAt ell)
        (ell := ell.1) twoCap hd parameters.epsilon_positive parameters.tau
        parameters.Lambda (ell.1 - 1) f0 residual head := le_max_right _ _
    have errorBound : |actualNextErrorOne (parameters := parameters.definition57ParametersAt ell)
        (ell := ell.1) twoCap hd parameters.epsilon_positive parameters.tau
        parameters.Lambda (ell.1 - 1) f0 residual head| ≤
        |actualOneLayerCorrelationError (parameters := parameters.definition57ParametersAt ell)
          (ell := ell.1) twoCap hd parameters.epsilon_positive parameters.tau
          parameters.Lambda (ell.1 - 1) f0 head| := by
      rw [abs_of_nonneg firstNonnegative]
      exact max_le (sub_le_self _ budgetNonnegative) (abs_nonneg _)
    have correlationBound := expansion.2
    simp only [tsum_fintype] at correlationBound
    have estimate := (ENNReal.ofReal_le_ofReal (errorBound.trans correlationBound)).trans
      ((ofReal_sum_le _).trans (Finset.sum_le_sum (fun cls _ => bounded cls)))
    change ENNReal.ofReal |actualNextErrorOne (parameters := parameters.definition57ParametersAt ell)
        (ell := ell.1) twoCap hd parameters.epsilon_positive parameters.tau
        parameters.Lambda (ell.1 - 1) f0 residual head| ≤
      ∑ cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s,
        actualErrorClassPaperMarkedRow hd parameters.epsilon_positive parameters.tau cls
          (fun point => (f0 point).toReal) (tensorMarks d) head at estimate
    simpa only [actualConstructedFirstErrorFamily, dite_eq_left bounds,
      Proposition325Parameters.definition57ParametersAt] using estimate
  have measured := fun cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s =>
    tensor_class_aemeasurable (ell := ell) hd parameters.epsilon_positive parameters.tau f0 finite
      (by omega : 1 ≤ parameters.Lambda ell.1) cls
  calc
    _ ≤ ∫⁻ head : Configuration d s,
        ∑ cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s,
          actualErrorClassPaperMarkedRow hd parameters.epsilon_positive parameters.tau cls
            (fun point => (f0 point).toReal) (tensorMarks d) head := lintegral_mono_ae total
    _ = ∑ cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s,
        ∫⁻ head : Configuration d s,
          actualErrorClassPaperMarkedRow hd parameters.epsilon_positive parameters.tau cls
            (fun point => (f0 point).toReal) (tensorMarks d) head :=
      lintegral_finsetSum' Finset.univ (fun cls _ => measured cls)
    _ ≤ _ := firstErrorTensorPaperIntegralSum_le_originalTargetIntegralSum (ell := ell)
      first hd parameters.epsilon_positive parameters.tau f0 fA rootCap
      (actualMeasurableLayerApproximation_spec parameters hd two f0 finite).1

end
end Boltzmann.Estimates.Section6ActualFirstLayerErrorIntegralSum
