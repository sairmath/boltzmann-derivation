module

public import Boltzmann.Molecule.ActualOneAtomMixedFixedNormalization
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Exact evaluation on the original mixed fixed O carrier


Locked Definition7.3 and Remark7.4, printed64--65, Definition8.11(1),
printed71, and Proposition9.1(1), printed75--77. The original fixed labels
remain TOP0/BOTTOM1. The kernel below is only the existing raw atom kernel
comapped by the scalar-one mixed chart and the actual original bottom seed.
Its native ALL-fixed joint identity follows from C1571, not a source-law
premise or a retagged all-bottom molecule.

For O, a strict incoming contact gives the unchanged phase pair and the
original signed clock; absence of strict contact gives zero. These laws
derive integrability of every measurable real test on every explicitly
constructed fiber. C1572 supplies the original factor one. An everywhere
bound on the SAME test gives a coefficient-one pointwise output bound,
measurable output and its native fixed-volume essential bound, including
zero bounds. No ambient-essential-bound trace is substituted.

The explicit bottom shape remains in scope and does not erase isolated
empty components elsewhere. No finiteness, source integrability, physical
Delta, grazing-contact, independent conditional uniqueness or global
mixed-fixed cutting claim is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOneAtomMixedOFixedEvaluation

open Classical MeasureTheory ProbabilityTheory
open ActualFullOneAtomSource ActualOneAtomMixedOFixedSource
open scoped ENNReal

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

variable {M : RawIncidence} {d : ℕ}
variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily)
  (one : M.atomCount = 1)
  (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
    edge = (presentations (schedule.atomAt
      (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
    edge = (presentations (schedule.atomAt
      (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
  (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
    edge = (presentations (schedule.atomAt
      (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0 ∨
    edge = (presentations (schedule.atomAt
      (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)

local notation "Raw" => Definition73AllEdgeRealAssociatedVariables d M
local notation "Fixed" => Definition73FixedPhaseConfiguration d M
local notation "actualAtom" => schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
local notation "presentation" => presentations (actualAtom)
local notation "chart" => fixedPairChart d hpath (presentation) fixed_shape
local notation "seed" => (fun fixed : Fixed => definition73BottomSeed
  (MeasurableEquiv.symm (bottomPairChart d hpath (presentation) bottom_shape) ((chart) fixed)))

/-- The explicit mixed-fixed fiber is a comap of the existing ORIGINAL
raw atom kernel, with no new contact law. Its joint interpretation below
requires the actual atom to be O. -/
def mixedFixedKernel (epsilon : ℝ) : Kernel Fixed Raw :=
  ((presentation).definition73RawAtomStateKernel epsilon).comap (seed)
    (measurable_definition73BottomSeed.comp
      ((bottomPairChart d hpath (presentation) bottom_shape).symm.measurable.comp
        (chart).measurable))

variable (hO : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .O)
  (epsilon : ℝ)

include hO

local notation "source" =>
  mixedFixedKernel schedule hpath presentations one bottom_shape fixed_shape epsilon

private theorem source_eq_mapped_overlap (fixed : Fixed) :
    (source) fixed =
      (definition73PhaseTimeRegularContactKernel d .O (epsilon, (chart) fixed)).map
        (fun output => (presentation).updateAllEdgePhaseTimeState ((seed) fixed) output) := by
  rw [mixedFixedKernel, Kernel.comap_apply,
    (presentation).definition73RawAtomStateKernel_apply,
    (presentation).definition73RawAtomPhaseTimeKernel_apply,
    bottomPairChart_symm_incoming d hpath (presentation) bottom_shape ((chart) fixed), hO]

/-- This explicit kernel has the actual scheduled joint ALL-fixed/state
law proved from the original O serial-copy source, with native fixed volume. -/
theorem lintegral_joint_allFixed_test_eq_mixedFixedKernel
    {T : Fixed × Raw → ℝ≥0∞} (hT : Measurable T) :
    (∫⁻ state, T (definition73RestrictFixedPhase d M state.1, state)
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ fixed : Fixed, ∫⁻ state, T (fixed, state) ∂(source) fixed
        ∂(volume : Measure Fixed) := by
  calc
    _ = ∫⁻ fixed : Fixed, ∫⁻ output : Definition73LocalPhaseTimeOutput d,
        T (fixed, (presentation).updateAllEdgePhaseTimeState ((seed) fixed) output)
        ∂definition73PhaseTimeRegularContactKernel d .O (epsilon, (chart) fixed)
        ∂(volume : Measure Fixed) :=
      lintegral_joint_allFixed_test_eq_native_fixed_one_overlap
        schedule hpath presentations one bottom_shape fixed_shape hO epsilon hT
    _ = _ := by
      apply lintegral_congr
      intro fixed
      rw [source_eq_mapped_overlap schedule hpath presentations one bottom_shape fixed_shape
        hO epsilon fixed]
      have hupdate : Measurable (fun output : Definition73LocalPhaseTimeOutput d =>
          (presentation).updateAllEdgePhaseTimeState ((seed) fixed) output) :=
        (presentation).measurable_updateAllEdgePhaseTimeState.comp
          (measurable_const.prodMk measurable_id)
      exact (lintegral_map (hT.comp (measurable_const.prodMk measurable_id)) hupdate).symm

/-- At strict contact the normalized original integral evaluates Q at the
unchanged O pair and the SAME original signed time, not a reversed clock. -/
theorem integrable_and_integral_of_strictContact
    (fixed : Fixed) (Q : Raw → ℝ) (hQ : Measurable Q) {time : ℝ}
    (strict : time ∈ definition73IncomingTimes
      (((chart) fixed).1.1 - ((chart) fixed).2.1)
      (((chart) fixed).1.2 - ((chart) fixed).2.2))
    (radius : ‖((chart) fixed).1.1 - ((chart) fixed).2.1 +
      time • (((chart) fixed).1.2 - ((chart) fixed).2.2)‖ = epsilon) :
    Integrable Q ((source) fixed) ∧
      definition73AssociatedEpsilonFactor d M epsilon *
        (∫ state, Q state ∂(source) fixed) =
          Q ((presentation).updateAllEdgePhaseTimeState ((seed) fixed) ((chart) fixed, time)) := by
  have hupdate : Measurable (fun output : Definition73LocalPhaseTimeOutput d =>
      (presentation).updateAllEdgePhaseTimeState ((seed) fixed) output) :=
    (presentation).measurable_updateAllEdgePhaseTimeState.comp
      (measurable_const.prodMk measurable_id)
  have sourceEq : (source) fixed = Measure.dirac
      ((presentation).updateAllEdgePhaseTimeState ((seed) fixed) ((chart) fixed, time)) := by
    rw [source_eq_mapped_overlap schedule hpath presentations one bottom_shape fixed_shape
      hO epsilon fixed, definition73PhaseTimeRegularContactKernel_eq_dirac
        .O ((chart) fixed) strict radius]
    exact Measure.map_dirac' hupdate _
  rw [sourceEq, ActualOneAtomMixedFixedNormalization.associatedEpsilonFactor_eq_one
    (actualAtom) hpath presentations one bottom_shape fixed_shape epsilon, one_mul]
  exact ⟨integrable_dirac' hQ.stronglyMeasurable (by simp),
    integral_dirac' Q _ hQ.stronglyMeasurable⟩

/-- Without a strict contact the explicit original mixed source is zero.
This branch does not require measurability of the real test. -/
theorem integrable_and_integral_eq_zero_of_no_contact
    (fixed : Fixed) (Q : Raw → ℝ)
    (absent : ¬ ∃ time ∈ definition73IncomingTimes
      (((chart) fixed).1.1 - ((chart) fixed).2.1)
      (((chart) fixed).1.2 - ((chart) fixed).2.2),
      ‖((chart) fixed).1.1 - ((chart) fixed).2.1 +
        time • (((chart) fixed).1.2 - ((chart) fixed).2.2)‖ = epsilon) :
    Integrable Q ((source) fixed) ∧
      definition73AssociatedEpsilonFactor d M epsilon *
        (∫ state, Q state ∂(source) fixed) = 0 := by
  have sourceEq : (source) fixed = 0 := by
    rw [source_eq_mapped_overlap schedule hpath presentations one bottom_shape fixed_shape
      hO epsilon fixed, definition73PhaseTimeRegularContactKernel_eq_zero
        .O epsilon ((chart) fixed) absent, Measure.map_zero]
  rw [sourceEq, integral_zero_measure, mul_zero]
  exact ⟨integrable_zero_measure, rfl⟩

/-- Every measurable real test is integrable on every explicitly constructed
mixed-fixed O fiber, without boundedness or a supplied L1 premise. -/
theorem integrable (fixed : Fixed) (Q : Raw → ℝ) (hQ : Measurable Q) :
    Integrable Q ((source) fixed) := by
  by_cases contact : ∃ time ∈ definition73IncomingTimes
      (((chart) fixed).1.1 - ((chart) fixed).2.1)
      (((chart) fixed).1.2 - ((chart) fixed).2.2),
      ‖((chart) fixed).1.1 - ((chart) fixed).2.1 +
        time • (((chart) fixed).1.2 - ((chart) fixed).2.2)‖ = epsilon
  · obtain ⟨time, strict, radius⟩ := contact
    exact (integrable_and_integral_of_strictContact schedule hpath presentations one
      bottom_shape fixed_shape hO epsilon fixed Q hQ strict radius).1
  · exact (integrable_and_integral_eq_zero_of_no_contact schedule hpath presentations one
      bottom_shape fixed_shape hO epsilon fixed Q contact).1

/-- The exact original normalization gives coefficient one from an
everywhere bound on the SAME test, not an ambient AE restriction. -/
theorem integrable_and_abs_integral_le
    (fixed : Fixed) (Q : Raw → ℝ) (hQ : Measurable Q) (B : ℝ)
    (bound : ∀ state, |Q state| ≤ B) :
    Integrable Q ((source) fixed) ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        (∫ state, Q state ∂(source) fixed)| ≤ B := by
  by_cases contact : ∃ time ∈ definition73IncomingTimes
      (((chart) fixed).1.1 - ((chart) fixed).2.1)
      (((chart) fixed).1.2 - ((chart) fixed).2.2),
      ‖((chart) fixed).1.1 - ((chart) fixed).2.1 +
        time • (((chart) fixed).1.2 - ((chart) fixed).2.2)‖ = epsilon
  · obtain ⟨time, strict, radius⟩ := contact
    obtain ⟨hL1, evaluation⟩ := integrable_and_integral_of_strictContact
      schedule hpath presentations one bottom_shape fixed_shape hO epsilon fixed Q hQ strict radius
    refine ⟨hL1, ?_⟩
    rw [evaluation]
    exact bound _
  · obtain ⟨hL1, zero⟩ := integrable_and_integral_eq_zero_of_no_contact
      schedule hpath presentations one bottom_shape fixed_shape hO epsilon fixed Q contact
    refine ⟨hL1, ?_⟩
    rw [zero, abs_zero]
    exact (abs_nonneg (Q ((seed) fixed))).trans (bound ((seed) fixed))

/-- The actual normalized output is measurable and obeys the native
ALL-fixed essential bound with coefficient one, including B=0. -/
theorem measurable_output_and_native_norm_le
    (Q : Raw → ℝ) (hQ : Measurable Q) (B : ℝ)
    (bound : ∀ state, |Q state| ≤ B) :
    let output := fun fixed : Fixed => definition73AssociatedEpsilonFactor d M epsilon *
      ∫ state, Q state ∂(source) fixed
    Measurable output ∧
      (∀ fixed : Fixed, Integrable Q ((source) fixed) ∧ |output fixed| ≤ B) ∧
      eLpNorm output ∞ (volume : Measure Fixed) ≤ ENNReal.ofReal B := by
  let output := fun fixed : Fixed => definition73AssociatedEpsilonFactor d M epsilon *
    ∫ state, Q state ∂(source) fixed
  have measurableOutput : Measurable output :=
    measurable_const.mul hQ.stronglyMeasurable.integral_kernel.measurable
  have pointwise (fixed : Fixed) : Integrable Q ((source) fixed) ∧ |output fixed| ≤ B :=
    integrable_and_abs_integral_le schedule hpath presentations one bottom_shape fixed_shape
      hO epsilon fixed Q hQ B bound
  refine ⟨measurableOutput, pointwise, ?_⟩
  rw [eLpNorm_exponent_top measurableOutput.aestronglyMeasurable]
  apply eLpNormEssSup_le_of_ae_bound
  exact Filter.Eventually.of_forall fun fixed => by
    simpa only [Real.norm_eq_abs] using (pointwise fixed).2

end

end Boltzmann.Molecule.ActualOneAtomMixedOFixedEvaluation
