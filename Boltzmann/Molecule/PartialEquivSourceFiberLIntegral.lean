module

public import Boltzmann.Molecule.MeasurablePartialEquivSourceTransfer
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Nonnegative extended weights on the existing single-branch source fiber

Reuse the exact original source fiber and its proved subsingleton reader.
This extends the existing real-valued integral interface to nonnegative
extended weights, including infinite values. Restricted inverse measure
preservation and AE measurability suffice; no integrability is required.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Set
open scoped ENNReal
noncomputable section

/-- The same genuine source fiber reads the inverse target indicator for
an arbitrary nonnegative extended weight, including the value infinity. -/
theorem tsum_ennreal_partialEquivSourceFiber_eq_inverseIndicator
    {α β : Type*} (branch : PartialEquiv α β) (weight : α → ℝ≥0∞) (output : β) :
    (∑' initial : PartialEquivSourceFiber branch output, weight initial.1) =
      branch.target.indicator (fun final => weight (branch.symm final)) output := by
  by_cases member : output ∈ branch.target
  · rw [Set.indicator_of_mem member]
    letI := subsingleton_partialEquivSourceFiber branch output
    let initial : PartialEquivSourceFiber branch output :=
      ⟨branch.symm output, branch.map_target member, branch.right_inv member⟩
    exact (hasSum_single
      (f := fun point : PartialEquivSourceFiber branch output => weight point.1) initial
      (fun other different => (different (Subsingleton.elim other initial)).elim)).tsum_eq
  · rw [Set.indicator_of_notMem member]
    letI : IsEmpty (PartialEquivSourceFiber branch output) :=
      ⟨fun initial => member ((partialEquivSourceFiber_nonempty_iff branch output).mp
        ⟨initial⟩)⟩
    exact tsum_empty

/-- The literal nonnegative source-fiber transfer is AE measurable from
the original source weight and the genuine restricted inverse law. -/
theorem aemeasurable_tsum_ennreal_partialEquivSourceFiber
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (branch : PartialEquiv α β)
    (targetMeasurable : MeasurableSet branch.target)
    (inverse : MeasurePreserving branch.symm
      (ν.restrict branch.target) (μ.restrict branch.source))
    (weight : α → ℝ≥0∞) (measurable : AEMeasurable weight (μ.restrict branch.source)) :
    AEMeasurable (fun output =>
      ∑' initial : PartialEquivSourceFiber branch output, weight initial.1) ν := by
  simp_rw [tsum_ennreal_partialEquivSourceFiber_eq_inverseIndicator]
  apply (aemeasurable_indicator_iff targetMeasurable).mpr
  have mapped : AEMeasurable weight ((ν.restrict branch.target).map branch.symm) := by
    rw [inverse.map_eq]
    exact measurable
  exact mapped.comp_aemeasurable inverse.measurable.aemeasurable

/-- Exact nonnegative source-fiber integration with the original measures;
infinite integrals are allowed and source integrability is not assumed. -/
theorem lintegral_tsum_ennreal_partialEquivSourceFiber
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (branch : PartialEquiv α β)
    (targetMeasurable : MeasurableSet branch.target)
    (inverse : MeasurePreserving branch.symm
      (ν.restrict branch.target) (μ.restrict branch.source))
    (weight : α → ℝ≥0∞) (measurable : AEMeasurable weight (μ.restrict branch.source)) :
    (∫⁻ output, ∑' initial : PartialEquivSourceFiber branch output, weight initial.1 ∂ν) =
      ∫⁻ initial in branch.source, weight initial ∂μ := by
  simp_rw [tsum_ennreal_partialEquivSourceFiber_eq_inverseIndicator]
  rw [lintegral_indicator targetMeasurable]
  have mapped : AEMeasurable weight ((ν.restrict branch.target).map branch.symm) := by
    rw [inverse.map_eq]
    exact measurable
  have formula := lintegral_map' mapped inverse.measurable.aemeasurable
  rw [inverse.map_eq] at formula
  exact formula.symm

end
end Boltzmann.Molecule
