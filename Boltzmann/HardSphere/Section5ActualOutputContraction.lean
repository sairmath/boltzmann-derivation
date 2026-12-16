module

public import Boltzmann.HardSphere.Section5FullErrorOutputIntegrability
public import Boltzmann.HardSphere.Section5RetainedOutputIntegrability

/-!
# Actual raw transfer L1 bounds for the original factorial tail series

Finite actual raw fibers give the triangle inequality without a summability
premise. Exact positive-density integral laws then bound the original signed
outputs. These bounds supply the norm majorants needed to reuse the actual
Chapter 4 grand-canonical tail convergence.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

private theorem raw_abs_le {X Y : Type*} (flow : X → Y) (density : X → ℝ) (output : Y)
    (finite : Finite {initial // flow initial = output}) :
    |phaseFiberSumReal flow density output| ≤ phaseFiberSumReal flow (fun initial => |density initial|) output := by
  letI := finite
  simpa only [phaseFiberSumReal, Real.norm_eq_abs] using
    (norm_tsum_le_tsum_norm (Summable.of_finite :
      Summable (fun initial : {initial // flow initial = output} => ‖density initial.1‖)))

/-- Actual subset transfer contracts the original full signed L1 norm. -/
theorem integral_abs_actualSubsetOperator_le
    {d N : ℕ} (lambda : Definition51ParticleSubset N)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)
    (capPositive : 1 ≤ Lambda) (query : ℝ≥0)
    (density : Definition51FullConfiguration d N → ℝ) (inputL1 : Integrable density volume) :
    (∫ output, |phaseFiberSumReal (actualSubsetExtendedFlow lambda hd positive Lambda Gamma query) density output|) ≤
      ∫ initial, |density initial| := by
  have signed := integrable_integral_actualSubsetOperator lambda hd positive Lambda Gamma capPositive query density inputL1
  have absolute := integrable_integral_actualSubsetOperator lambda hd positive Lambda Gamma capPositive query _ inputL1.abs
  rw [← absolute.2]
  exact integral_mono signed.1.abs absolute.1
    (fun output => raw_abs_le _ density output
      (actualSubsetExtendedFlow_finite_fiber lambda hd positive Lambda Gamma query output))

/-- A BODY-supported genuine canonical weight bounded by one contracts
original signed L1, using its actual complete output fiber and exact integral. -/
theorem integral_abs_canonicalWeightedOperator_le
    {d N ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)
    (tau : PositiveLayerWidth)
    (caps : (deleted.target.incidence.lineCollisionGraph deleted.wellFormed.atomsHaveTwoBottomPorts).Section4ComponentCaps Lambda Gamma)
    (capPositive : 1 ≤ Lambda) (weight density : Definition51FullConfiguration d N → ℝ)
    (supported : ∀ initial, weight initial ≠ 0 →
      clusterSupportIndicator M
        (definition57ExactCanonicalCarrierBoundary_of_labels M deleted bounds M.molecule.labels.injective)
        hd positive Lambda Gamma tau.1 initial ≠ 0)
    (weightBound : ∀ initial, |weight initial| ≤ 1)
    (inputL1 : Integrable density volume)
    (weightedL1 : Integrable (fun initial => weight initial * density initial) volume) :
    (∫ output, |phaseFiberSumReal (canonicalGeometricUpdate M deleted bounds hd positive tau tau.1)
      (fun initial => weight initial * density initial) output|) ≤ ∫ initial, |density initial| := by
  have signed := integrable_integral_canonicalWeightedOperator M deleted bounds hd positive Lambda Gamma tau caps
    capPositive weight density supported weightedL1
  have absoluteL1 : Integrable (fun initial => |weight initial| * |density initial|) volume := by
    simpa only [abs_mul] using weightedL1.abs
  have absolute := integrable_integral_canonicalWeightedOperator M deleted bounds hd positive Lambda Gamma tau caps
    capPositive (fun initial => |weight initial|) (fun initial => |density initial|)
    (fun initial active => supported initial (abs_ne_zero.mp active)) absoluteL1
  have firstBound :
      (∫ output, |phaseFiberSumReal (canonicalGeometricUpdate M deleted bounds hd positive tau tau.1)
        (fun initial => weight initial * density initial) output|) ≤
      ∫ output, phaseFiberSumReal (canonicalGeometricUpdate M deleted bounds hd positive tau tau.1)
        (fun initial => |weight initial| * |density initial|) output := by
    apply integral_mono signed.1.abs absolute.1
    intro output
    simpa only [abs_mul] using raw_abs_le
      (canonicalGeometricUpdate M deleted bounds hd positive tau tau.1)
      (fun initial => weight initial * density initial) output
      (canonicalGeometricUpdate_finite_fiber M deleted bounds hd positive tau tau.1 output).to_subtype
  rw [absolute.2] at firstBound
  apply firstBound.trans (integral_mono absoluteL1 inputL1.abs (fun initial => ?_))
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (weightBound initial) (abs_nonneg (density initial))

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
