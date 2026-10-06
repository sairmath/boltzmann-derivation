module

public import Boltzmann.HardSphere.Definition322323GeometricDynamicsIntegral
public import Boltzmann.HardSphere.PenroseMolecules

/-!
# The original geometric weighted operator as a real linear map

The existing original mixed-support finite-fiber theorem supplies genuine
summability at every output for every density. Thus the literal geometric
operator, with its indicator, arbitrary multiplier and physical chart,
defines the original real linear-operator type without a domain premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere
open Classical MeasureTheory Boltzmann.Molecule
open Definition322323GeometricDynamicsIntegral
open scoped NNReal
noncomputable section

/-- Package the literal original mixed-indicator operator with its exact
weight and input/output chart. Linearity follows from existing finite
supported fibers, including exceptional outputs and empty carriers. -/
def geometricWeightedPullbackLinearOperator
    {data : MoleculeData} (deleted : AllODeletedCMolecule data)
    (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    {X : Type*} (chart : X ≃ Configuration d data.incidence.lineCount)
    (weight : X → ℝ) : Definition57LinearOperator X where
  toFun density output := geometricUnsignedOperator deleted labels hd positive tau
    (fun initial => weight (chart.symm initial) * density (chart.symm initial)) (chart output)
  map_add' first second := by
    funext output
    change geometricUnsignedOperator deleted labels hd positive tau
        (fun initial => weight (chart.symm initial) * (first (chart.symm initial) + second (chart.symm initial)))
        (chart output) = _
    unfold geometricUnsignedOperator
    simp only [Pi.add_apply]
    rw [← (summable_geometricSupportedFiber deleted labels hd positive tau
        (fun initial => weight (chart.symm initial) * first (chart.symm initial)) (chart output)).tsum_add
      (summable_geometricSupportedFiber deleted labels hd positive tau
        (fun initial => weight (chart.symm initial) * second (chart.symm initial)) (chart output))]
    apply tsum_congr
    intro initial
    by_cases member : initial.1 ∈ geometricReductionSupport deleted labels hd positive tau
    · simp only [Set.indicator_of_mem member, mul_add]
    · simp only [Set.indicator_of_notMem member, add_zero]
  map_smul' scalar density := by
    funext output
    change geometricUnsignedOperator deleted labels hd positive tau
        (fun initial => weight (chart.symm initial) * (scalar * density (chart.symm initial)))
        (chart output) = scalar * _
    unfold geometricUnsignedOperator
    rw [← tsum_mul_left]
    apply tsum_congr
    intro initial
    by_cases member : initial.1 ∈ geometricReductionSupport deleted labels hd positive tau
    · simp only [Set.indicator_of_mem member, mul_left_comm]
    · simp only [Set.indicator_of_notMem member, mul_zero]

end
end Boltzmann.HardSphere
