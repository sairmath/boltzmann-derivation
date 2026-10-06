module

public import Boltzmann.HardSphere.Section5ActualCorrelationCoherentRecurrence
public import Boltzmann.HardSphere.Section5ActualInitialTailL1
public import Boltzmann.HardSphere.Section5ActualMarginalContraction
public import Boltzmann.HardSphere.Proposition512Equation538IntegralTsum

/-!
# The actual propagated residual for the next iteration

The next residual is the original regular propagated residual sum plus the
unchanged one-layer error. Its L1 property follows from the proved actual
recurrence, the genuine factorial-tail L1 bounds for the actual correlation,
and the next coherent tensor input. Subtraction is used only in the proof
of integrability, never to define or change the residual.

This supplies the expansion and input L1 needed for another actual layer.
It does not assert the separate error split or the final epsilon norm bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Section4ActualAE
open scoped NNReal BigOperators
noncomputable section

private theorem actualCorrelation_integrable
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (caps : ℕ → ℕ) (Gamma : ℕ) (tau : ℝ≥0) (L : ℕ)
    (capPositive : ∀ layer, 1 ≤ layer → layer ≤ L → 1 ≤ caps layer)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤) (s : ℕ) :
    Integrable (actualSignedCorrelation epsilon
      (actualTruncatedInitialSector hd positive caps Gamma tau L f0) s) := by
  haveI : SigmaFinite (volume : Measure (Configuration d s)) := Measure.pi.sigmaFinite _
  let density := actualPreviousLayerDensity hd positive caps Gamma tau L f0
  let term : ℕ → Configuration d s → ℝ := fun n head =>
    definition48InverseFactorialReal n *
      ∫ tail : Configuration d n, density (s + n) (actualTailAppend head tail)
  have inputL1 (N : ℕ) : Integrable (density N) :=
    integrable_actualPreviousLayerDensity hd positive caps Gamma tau L capPositive f0 N
  have termL1 (n : ℕ) : Integrable (term n) :=
    (integrable_actualTailAppend (density (s + n)) (inputL1 (s + n))).2.const_mul _
  have normBound (n : ℕ) : (∫ head, ‖term n head‖) ≤
      definition48InverseFactorialReal n * ∫ initial, |density (s + n) initial| := by
    have coefficientNonnegative : 0 ≤ definition48InverseFactorialReal n := ENNReal.toReal_nonneg
    calc
      _ = definition48InverseFactorialReal n *
          ∫ head : Configuration d s,
            |∫ tail : Configuration d n, density (s + n) (actualTailAppend head tail)| := by
        simp only [term, Real.norm_eq_abs, abs_mul, abs_of_nonneg coefficientNonnegative,
          integral_const_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (integral_abs_actualTailAppend_le (density (s + n)) (inputL1 (s + n)))
          coefficientNonnegative
  have boundary : Definition538IntegralTsumBoundary volume term := {
    term_integrable := termL1
    integral_norm_summable := Summable.of_nonneg_of_le
      (fun _ => integral_nonneg (fun _ => norm_nonneg _)) normBound
      (summable_actualPreviousLayerDensity_factorialL1 hd positive caps Gamma tau L
        capPositive f0 finite s) }
  refine (boundary.integrable_tsum.const_mul (epsilon ^ (s * (d - 1)))).congr
    (Filter.Eventually.of_forall fun head => ?_)
  change epsilon ^ (s * (d - 1)) * (∑' n, term n head) = _
  unfold actualSignedCorrelation
  apply congrArg (fun value => epsilon ^ (s * (d - 1)) * value)
  apply tsum_congr
  intro n
  simp only [term, density, definition48InverseFactorialReal, actualPreviousLayerDensity,
    actualTailAppend, Equiv.apply_symm_apply]

private theorem coherentTensor_eq_complementSum {d : ℕ} (s : ℕ)
    (factor : PhasePoint d → ℝ)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (initial : Definition51FullConfiguration d s) :
    actualCoherentTensorDensity s factor cumulant initial =
      ∑' H : {H : Finset ℕ // H ⊆ Finset.Icc 1 s},
        cumulant.coherent.value H.1 (fun label => initial ⟨label.1, H.2 label.2⟩) *
          ∏ root : {root : ℕ // root ∈ Finset.Icc 1 s \ H.1},
            factor (initial ⟨root.1, (Finset.mem_sdiff.mp root.2).1⟩) := by
  unfold actualCoherentTensorDensity
  apply tsum_congr
  intro H
  rw [mul_comm]
  apply congrArg (fun value =>
    cumulant.coherent.value H.1 (fun label => initial ⟨label.1, H.2 label.2⟩) * value)
  let selected : Definition46ParticleLabel s → Prop := fun label => label.1 ∈ H.1
  let weight : Definition46ParticleLabel s → ℝ :=
    fun label => if label.1 ∈ H.1 then 1 else factor (initial label)
  let names : {label : Definition46ParticleLabel s // ¬ selected label} ≃
      {root : ℕ // root ∈ Finset.Icc 1 s \ H.1} := {
    toFun := fun label => ⟨label.1.1, Finset.mem_sdiff.mpr ⟨label.1.2, label.2⟩⟩
    invFun := fun root => ⟨⟨root.1, (Finset.mem_sdiff.mp root.2).1⟩,
      (Finset.mem_sdiff.mp root.2).2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  change (∏ label, weight label) = _
  rw [← Fintype.prod_subtype_mul_prod_subtype selected weight]
  have selectedOne : (∏ label : {label : Definition46ParticleLabel s // selected label},
      weight label.1) = 1 := Finset.prod_eq_one (fun label _ => ite_eq_left label.2)
  rw [selectedOne, one_mul]
  apply Fintype.prod_equiv names
  intro label
  exact ite_eq_right label.2

/-- The next residual retains the original signed regular propagation and
the original one-layer error as its two defining summands. -/
def actualNextLayerResidual {d ell : ℕ} {parameters : Definition57Parameters}
    (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (caps : ℕ → ℕ) (L : ℕ)
    (f0 : OneParticleProbabilityDensity d) (residual : ∀ N, Configuration d N → ℝ)
    (s : ℕ) (head : Configuration d s) : ℝ :=
  (∑' cls : Definition511F parameters ell s,
    actualRegularClassPropagatedResidual two hd positive tau cls residual head) +
      actualOneLayerCorrelationError (ell := ell) two hd positive tau caps L f0 head

/-- Genuine previous input L1 and the actual previous expansion give the
next residual L1 and the precise native tensor expansion needed at the
following layer. No next-output integrability or next expansion is assumed. -/
theorem actualNextLayerResidual_spec
    {d ell : ℕ} {parameters : Definition57Parameters}
    (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (ellPositive : 1 ≤ ell) (caps : ℕ → ℕ) (L : ℕ)
    (capPositive : ∀ layer, 1 ≤ layer → layer ≤ L → 1 ≤ caps layer)
    (capNext : caps (L + 1) = parameters.Lambda)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (fA : PhasePoint d → ℝ) (factorL1 : Integrable fA)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (previousL1 : ∀ H, Integrable (cumulant.coherent.value H))
    (residual : ∀ N, Configuration d N → ℝ) (residualL1 : ∀ N, Integrable (residual N))
    (previousExpansion : ∀ N, ∀ᵐ initial : Configuration d N ∂volume,
      actualSignedCorrelation epsilon
          (actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0) N initial =
        actualCoherentTensorDensity N fA cumulant
          ((paperConfigurationMeasurableEquiv d N).symm initial) + residual N initial)
    (s : ℕ) :
    Integrable (actualNextLayerResidual (ell := ell) two hd positive tau caps L f0 residual s) ∧
      ∀ᵐ head : Configuration d s ∂volume,
        actualSignedCorrelation epsilon
            (actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 (L + 1) f0) s head =
          actualCoherentTensorDensity s
            (actualNextLayerFactor parameters ell two hd positive tau fA)
            (actualNextLayerCoherentCumulant (ell := ell) two hd positive tau fA cumulant)
            ((paperConfigurationMeasurableEquiv d s).symm head) +
          actualNextLayerResidual (ell := ell) two hd positive tau caps L f0 residual s head := by
  let nextFactor := actualNextLayerFactor parameters ell two hd positive tau fA
  let nextCumulant := actualNextLayerCoherentCumulant (ell := ell) two hd positive tau fA cumulant
  let nextTensor : Configuration d s → ℝ := fun head =>
    actualCoherentTensorDensity s nextFactor nextCumulant
      ((paperConfigurationMeasurableEquiv d s).symm head)
  let nextCorrelation := actualSignedCorrelation epsilon
    (actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 (L + 1) f0) s
  let nextResidual := actualNextLayerResidual (ell := ell) two hd positive tau caps L f0 residual s
  have nextCaps : ∀ layer, 1 ≤ layer → layer ≤ L + 1 → 1 ≤ caps layer := by
    intro layer layerPositive layerBound
    by_cases previous : layer ≤ L
    · exact capPositive layer layerPositive previous
    · have next : layer = L + 1 := by omega
      subst layer
      rw [capNext]
      omega
  have correlationL1 : Integrable nextCorrelation :=
    actualCorrelation_integrable hd positive caps parameters.Gamma tau.1 (L + 1)
      nextCaps f0 finite s
  have nextFactorL1 : Integrable nextFactor :=
    actualNextLayerFactor_integrable parameters ell two hd positive tau f0 finite fA factorL1
  have nextCumulantL1 : ∀ H, Integrable (nextCumulant.coherent.value H) :=
    actualNextLayerCoherentCumulant_integrable two hd positive tau fA cumulant
      ellPositive f0 finite factorL1 previousL1
  have tensorL1 : Integrable nextTensor :=
    ((measurePreserving_paperConfigurationToConfiguration d s).symm
      (paperConfigurationMeasurableEquiv d s)).integrable_comp_of_integrable
        (actualCoherentTensorDensity_integrable s nextFactor nextCumulant nextFactorL1 nextCumulantL1)
  have expansion : ∀ᵐ head : Configuration d s ∂volume,
      nextCorrelation head = nextTensor head + nextResidual head := by
    filter_upwards [Section5ActualCorrelationCoherentRecurrence.ae_actualCorrelation_coherent_recurrence
      (s := s) two hd positive tau ellPositive caps L capPositive capNext f0 finite
      fA factorL1 cumulant previousL1 residual residualL1 previousExpansion] with head step
    have tensor := coherentTensor_eq_complementSum s nextFactor nextCumulant
      ((paperConfigurationMeasurableEquiv d s).symm head)
    have original := step.1
    change nextCorrelation head = _ at original
    change nextCorrelation head = nextTensor head + nextResidual head
    exact original.trans (by
      change _ = actualCoherentTensorDensity s nextFactor nextCumulant
        ((paperConfigurationMeasurableEquiv d s).symm head) + _
      rw [tensor]
      exact add_assoc _ _ _)
  refine ⟨(correlationL1.sub tensorL1).congr ?_, expansion⟩
  filter_upwards [expansion] with head equal
  change nextCorrelation head - nextTensor head = nextResidual head
  exact sub_eq_iff_eq_add.mpr (equal.trans (add_comm _ _))

end
end Boltzmann.HardSphere.Section5ActualAE.Topological

namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open MeasureTheory Boltzmann.Statistical Section4ActualAE
open scoped NNReal

/-- The original actual correlation L1 producer, exposed for the initial
coherent tensor construction as well as its existing next-layer consumer. -/
theorem integrable_actualSignedCorrelation
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (caps : ℕ → ℕ) (Gamma : ℕ) (tau : ℝ≥0) (L : ℕ)
    (capPositive : ∀ layer, 1 ≤ layer → layer ≤ L → 1 ≤ caps layer)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤) (s : ℕ) :
    Integrable (actualSignedCorrelation epsilon
      (actualTruncatedInitialSector hd positive caps Gamma tau L f0) s) :=
  actualCorrelation_integrable hd positive caps Gamma tau L capPositive f0 finite s

end Boltzmann.HardSphere.Section5ActualAE.Topological
