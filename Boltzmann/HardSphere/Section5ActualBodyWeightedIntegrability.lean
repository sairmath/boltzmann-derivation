module

public import Boltzmann.HardSphere.Section5ActualBodyMeasurability
public import Boltzmann.HardSphere.Section5TopologicalClusterGeometricHistory

/-!
# Integrable original BODY-weighted inputs

Actual individual C support and the complete finite deleted-cluster factor
are measurable bounded multipliers of every original signed L1 density.
This discharges the BODY part of the input integrability problem. It does
not assert measurability of ordered O contacts or the complete mixed weight.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

/-- Restricting the original signed L1 density to the actual C BODY event
preserves integrability on ordinary ambient configuration volume. -/
theorem integrable_actualTopologicalMoleculeIndicator_mul
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (capPositive : 1 ≤ Lambda) (tau : PositiveLayerWidth)
    (M : Definition53OneLayerCMolecule N ell)
    (density : Definition51FullConfiguration d N → ℝ) (inputL1 : Integrable density volume) :
    Integrable (fun initial =>
      actualTopologicalMoleculeIndicator hd positive Lambda Gamma tau.1 M initial * density initial) volume := by
  apply inputL1.bdd_mul
    (aemeasurable_actualTopologicalMoleculeIndicator hd positive Lambda Gamma capPositive tau M).aestronglyMeasurable
    (c := 1)
  apply Filter.Eventually.of_forall
  intro initial
  unfold actualTopologicalMoleculeIndicator
  split_ifs <;> norm_num

/-- The literal finite deleted-cluster factor in (5.10) is AE measurable,
including the empty product and proper physical particle subsets. -/
theorem aemeasurable_clusterSupportIndicator
    {N ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (capPositive : 1 ≤ Lambda) (tau : PositiveLayerWidth) :
    AEMeasurable (clusterSupportIndicator M boundary hd positive Lambda Gamma tau.1)
      (volume : Measure (Definition51FullConfiguration d N)) := by
  have events := NullMeasurableSet.iInter (fun cluster : Definition57ExactCluster M.molecule =>
    nullMeasurableSet_actualTopologicalMoleculeEvent hd positive Lambda Gamma capPositive tau
      (boundary.clusters.molecule cluster))
  have indicator := (aemeasurable_const :
    AEMeasurable (fun _ : Definition51FullConfiguration d N => (1 : ℝ)) volume).indicator₀ events
  convert indicator using 1
  funext initial
  simp only [clusterSupportIndicator, definition55_finiteIndicatorProduct_eq_indicator_forall,
    Set.indicator_apply, Set.mem_iInter, Set.mem_ofPred_eq]

/-- The original complete first factor of (5.10) is an integrable
multiplier of the original signed L1 input, with no measurability premise. -/
theorem integrable_clusterSupportIndicator_mul
    {N ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (capPositive : 1 ≤ Lambda) (tau : PositiveLayerWidth)
    (density : Definition51FullConfiguration d N → ℝ) (inputL1 : Integrable density volume) :
    Integrable (fun initial =>
      clusterSupportIndicator M boundary hd positive Lambda Gamma tau.1 initial * density initial) volume := by
  apply inputL1.bdd_mul
    (aemeasurable_clusterSupportIndicator M boundary hd positive Lambda Gamma capPositive tau).aestronglyMeasurable
    (c := 1)
  apply Filter.Eventually.of_forall
  intro initial
  simp only [clusterSupportIndicator, definition55_finiteIndicatorProduct_eq_indicator_forall]
  split_ifs <;> norm_num

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
