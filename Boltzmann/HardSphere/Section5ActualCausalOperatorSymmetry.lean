module

public import Boltzmann.HardSphere.Section5ActualAEPartialRelabel
public import Boltzmann.HardSphere.AlexanderModifiedNullImages
public import Boltzmann.HardSphere.ExtendedAESelectionIndependence
public import Boltzmann.HardSphere.Section4ActualAEIteration
public import Boltzmann.Statistical.ConfigurationAppend

/-!
# Actual truncated operators preserve AE permutation symmetry

The previously proved native particle-chart covariance of the SAME actual
causal trajectory gives covariance on initial volume. Genuine forward null
images upgrade this to the complete raw output operator, including every
exceptional predecessor. Iteration then preserves AE input symmetry.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Section4ActualAE
open scoped NNReal
noncomputable section

/-- One output conull set supports the actual native T covariance before
all signed densities. No pointwise covariance of selected flows is assumed. -/
theorem ae_actualCausalOperator_relabel {d N : ℕ} (hd : 2 ≤ d)
    {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)
    (query : ℝ≥0) (permutation : Equiv.Perm (Fin N)) :
    let realization := alexanderModifiedDynamicsRegularRealization hd positive
      (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)
    ∀ᵐ output : Configuration d N ∂volume, ∀ density : Configuration d N → ℝ,
      realization.flowOperatorReal query density (relabelConfiguration permutation output) =
        realization.flowOperatorReal query (fun initial => density (relabelConfiguration permutation initial)) output := by
  let realization := alexanderModifiedDynamicsRegularRealization (N := N) hd positive
    (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)
  let P := configurationRelabelMeasurableEquiv (d := d) permutation
  have P_apply (initial : Configuration d N) : P initial = relabelConfiguration permutation initial :=
    configurationRelabelMeasurableEquiv_apply permutation initial
  have preserving : MeasurePreserving P volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin N => PhasePoint d) permutation.symm
  let flow := realization.flowMap query
  let conjugate := fun initial => P.symm (flow (P initial))
  have equal : conjugate =ᵐ[volume] flow := by
    filter_upwards [ae_actualCausalTrajectory_equiv hd positive Lambda Gamma permutation] with initial same
    have covariant : flow (P initial) = P (flow initial) := by
      rw [P_apply, P_apply]
      exact funext (same query)
    exact (congrArg P.symm covariant).trans (P.symm_apply_apply (flow initial))
  have flowNull (bad : Set (Configuration d N)) (null : volume bad = 0) : volume (flow '' bad) = 0 :=
    volume_image_alexanderModifiedFlow_of_null hd positive _ query null
  have conjugateNull (bad : Set (Configuration d N)) (null : volume bad = 0) : volume (conjugate '' bad) = 0 := by
    have movedNull : volume (P '' bad) = 0 := by
      rw [P.image_eq_preimage_symm]
      exact (preserving.symm P).quasiMeasurePreserving.preimage_null null
    have reachedNull := flowNull (P '' bad) movedNull
    have inverseNull : volume (P.symm '' (flow '' (P '' bad))) = 0 := by
      rw [P.symm.image_eq_preimage_symm]
      exact preserving.quasiMeasurePreserving.preimage_null reachedNull
    simpa only [Set.image_image, Function.comp_def, conjugate] using inverseNull
  filter_upwards [ae_rawFiber_sum_congr_of_nullImages volume volume conjugate flow equal conjugateNull flowNull]
    with output compared
  intro density
  let equivalence : {initial // conjugate initial = output} ≃
      {initial // flow initial = P output} := Equiv.subtypeEquiv P.toEquiv (fun _ => P.symm_apply_eq)
  have reindex := equivalence.tsum_eq (fun initial => density initial.1)
  have raw := reindex.symm.trans (compared (fun initial => density (P initial)))
  change realization.flowOperatorReal query density (P output) =
    realization.flowOperatorReal query (fun initial => density (P initial)) output at raw
  simpa only [P_apply] using raw

/-- Every genuine ordered T iteration preserves AE permutation symmetry,
starting with AE symmetry of the unchanged original input. -/
theorem ae_actualTruncatedIteration_symmetric {d N : ℕ} (hd : 2 ≤ d)
    {epsilon : ℝ} (positive : 0 < epsilon) (caps : ℕ → ℕ) (Gamma : ℕ)
    (tau : ℝ≥0) (L : ℕ) (density : Configuration d N → ℝ)
    (symmetric : ∀ permutation : Equiv.Perm (Fin N),
      (fun initial => density (relabelConfiguration permutation initial)) =ᵐ[volume] density) :
    ∀ permutation : Equiv.Perm (Fin N),
      (fun output => actualTruncatedIteration hd positive caps Gamma tau L density
        (relabelConfiguration permutation output)) =ᵐ[volume]
        actualTruncatedIteration hd positive caps Gamma tau L density := by
  induction L with
  | zero => exact symmetric
  | succ L previous =>
    intro permutation
    have inputCongruent := alexanderModifiedFlowOperatorReal_ae_congr hd positive
      (section4CausalHistoryGoverning .particleLineCount (caps (L + 1)) Gamma) tau (previous permutation)
    filter_upwards [ae_actualCausalOperator_relabel hd positive (caps (L + 1)) Gamma tau permutation,
      inputCongruent] with output covariance congruent
    exact (covariance (actualTruncatedIteration hd positive caps Gamma tau L density)).trans congruent

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
