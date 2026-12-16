module

public import Boltzmann.Molecule.PartialEquivSourceFiberTransfer
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# Integral and L1 formulas for one genuine partial-equivalence source fiber

Locked source: arXiv:2408.07818v3, equation (3.4) and the complete
Proposition 4.5 proof in Appendix A, printed pages 30 and 186--188,
especially the single-branch changes of variables in (A.1)--(A.2).

This is the arbitrary-space, arbitrary-measure version of the already
proved physical-priority-branch integral calculation. The input carrier
is exactly `PartialEquivSourceFiber branch output`; it retains the
original source point. The branch maps and genuine domains are measurable,
and its supplied forward AND inverse restricted measure laws are used
literally. Later consumers derive these laws from actual collision words.

The unconditional real integral formulas retain the Bochner zero convention
outside integrability. The L1 conclusion separately requires source
integrability. Absolute value commutes only with this SINGLE subsingleton
fiber, not with a sum over many branches. No countable-series conclusion,
selected-map measurability, dynamics existence or full transport law is
assumed or asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set

noncomputable section

/-- Inverse integrability on the genuine target is equivalent to
integrability on the genuine source; no global inverse identity is used. -/
theorem integrableOn_partialEquiv_symm_iff_of_measurePreserving
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β}
    (branch : PartialEquiv α β)
    (data : Measurable branch ∧ Measurable branch.symm ∧
      MeasurableSet branch.source ∧ MeasurableSet branch.target)
    (forward : MeasurePreserving branch (μ.restrict branch.source)
      (ν.restrict branch.target))
    (inverse : MeasurePreserving branch.symm (ν.restrict branch.target)
      (μ.restrict branch.source))
    (f : α → ℝ) :
    IntegrableOn (fun output => f (branch.symm output)) branch.target ν ↔
      IntegrableOn f branch.source μ := by
  change Integrable (f ∘ branch.symm) (ν.restrict branch.target) ↔
    Integrable f (μ.restrict branch.source)
  constructor
  · intro pulled
    have twice := forward.integrable_comp_of_integrable pulled
    apply twice.congr
    filter_upwards [ae_restrict_mem data.2.2.1] with initial member
    exact congrArg f (branch.left_inv member)
  · intro original
    exact inverse.integrable_comp_of_integrable original

/-- Exact inverse integral with both original measures and restricted
domains. Nonintegrable inputs follow the usual real Bochner convention. -/
theorem integral_partialEquiv_symm_of_measurePreserving
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β}
    (branch : PartialEquiv α β)
    (data : Measurable branch ∧ Measurable branch.symm ∧
      MeasurableSet branch.source ∧ MeasurableSet branch.target)
    (forward : MeasurePreserving branch (μ.restrict branch.source)
      (ν.restrict branch.target))
    (inverse : MeasurePreserving branch.symm (ν.restrict branch.target)
      (μ.restrict branch.source))
    (f : α → ℝ) :
    (∫ output in branch.target, f (branch.symm output) ∂ν) =
      ∫ initial in branch.source, f initial ∂μ := by
  by_cases integrable : IntegrableOn f branch.source μ
  · have measurable : AEStronglyMeasurable f
        ((ν.restrict branch.target).map branch.symm) := by
      rw [inverse.map_eq]
      exact integrable.aestronglyMeasurable
    have formula := integral_map inverse.measurable.aemeasurable measurable
    rw [inverse.map_eq] at formula
    exact formula.symm
  · have inverseNotIntegrable : ¬ IntegrableOn
        (fun output => f (branch.symm output)) branch.target ν := by
      intro pulled
      exact integrable ((integrableOn_partialEquiv_symm_iff_of_measurePreserving
        branch data forward inverse f).mp pulled)
    rw [integral_undef inverseNotIntegrable, integral_undef integrable]

/-- Full-target-space integrability of the literal source-fiber transfer
is exactly source integrability. No countable aggregate is involved. -/
theorem integrable_tsum_partialEquivSourceFiber_iff_of_measurePreserving
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β}
    (branch : PartialEquiv α β)
    (data : Measurable branch ∧ Measurable branch.symm ∧
      MeasurableSet branch.source ∧ MeasurableSet branch.target)
    (forward : MeasurePreserving branch (μ.restrict branch.source)
      (ν.restrict branch.target))
    (inverse : MeasurePreserving branch.symm (ν.restrict branch.target)
      (μ.restrict branch.source))
    (f : α → ℝ) :
    Integrable (fun output =>
      ∑' initial : PartialEquivSourceFiber branch output, f initial.1) ν ↔
      IntegrableOn f branch.source μ := by
  simp_rw [tsum_partialEquivSourceFiber_eq_inverseIndicator]
  rw [integrable_indicator_iff data.2.2.2]
  exact integrableOn_partialEquiv_symm_iff_of_measurePreserving
    branch data forward inverse f

/-- Exact integral of the SAME original-input source-fiber series, with
zero outside the genuine target supplied by its proved indicator reader. -/
theorem integral_tsum_partialEquivSourceFiber_of_measurePreserving
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β}
    (branch : PartialEquiv α β)
    (data : Measurable branch ∧ Measurable branch.symm ∧
      MeasurableSet branch.source ∧ MeasurableSet branch.target)
    (forward : MeasurePreserving branch (μ.restrict branch.source)
      (ν.restrict branch.target))
    (inverse : MeasurePreserving branch.symm (ν.restrict branch.target)
      (μ.restrict branch.source))
    (f : α → ℝ) :
    (∫ output, (∑' initial : PartialEquivSourceFiber branch output, f initial.1) ∂ν) =
      ∫ initial in branch.source, f initial ∂μ := by
  simp_rw [tsum_partialEquivSourceFiber_eq_inverseIndicator]
  rw [integral_indicator data.2.2.2]
  exact integral_partialEquiv_symm_of_measurePreserving
    branch data forward inverse f

/-- Absolute value commutes with this SINGLE actual source-fiber sum,
whose carrier has at most one point. No measure assumptions are needed. -/
theorem abs_tsum_partialEquivSourceFiber
    {α β : Type*} (branch : PartialEquiv α β) (f : α → ℝ) (output : β) :
    |∑' initial : PartialEquivSourceFiber branch output, f initial.1| =
      ∑' initial : PartialEquivSourceFiber branch output, |f initial.1| := by
  rw [tsum_partialEquivSourceFiber_eq_inverseIndicator branch f output,
    tsum_partialEquivSourceFiber_eq_inverseIndicator branch (fun initial => |f initial|) output]
  by_cases member : output ∈ branch.target
  · rw [Set.indicator_of_mem member, Set.indicator_of_mem member]
  · rw [Set.indicator_of_notMem member, Set.indicator_of_notMem member, abs_zero]

/-- A source-integrable density has an integrable exact branch transfer
and the SAME source absolute integral as its true target-space L1 integral. -/
theorem integrable_and_integral_abs_tsum_partialEquivSourceFiber_of_measurePreserving
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β}
    (branch : PartialEquiv α β)
    (data : Measurable branch ∧ Measurable branch.symm ∧
      MeasurableSet branch.source ∧ MeasurableSet branch.target)
    (forward : MeasurePreserving branch (μ.restrict branch.source)
      (ν.restrict branch.target))
    (inverse : MeasurePreserving branch.symm (ν.restrict branch.target)
      (μ.restrict branch.source))
    (f : α → ℝ) (hf : IntegrableOn f branch.source μ) :
    Integrable (fun output =>
      ∑' initial : PartialEquivSourceFiber branch output, f initial.1) ν ∧
      (∫ output, |∑' initial : PartialEquivSourceFiber branch output, f initial.1| ∂ν) =
        ∫ initial in branch.source, |f initial| ∂μ := by
  refine ⟨(integrable_tsum_partialEquivSourceFiber_iff_of_measurePreserving
    branch data forward inverse f).mpr hf, ?_⟩
  simp_rw [abs_tsum_partialEquivSourceFiber]
  exact integral_tsum_partialEquivSourceFiber_of_measurePreserving
    branch data forward inverse (fun initial => |f initial|)

end

end Boltzmann.Molecule
