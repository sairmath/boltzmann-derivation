module

public import Boltzmann.Estimates.ActualBottomLogEnergy
public import Boltzmann.Estimates.ActualLiteralCapEvent

/-!
# Exact bottom-cap partition of the original literal source

Section 9.2 first localizes the original bottom velocities. This module
partitions the SAME original event/input into its bottom-capped part and
its complementary tail on the actual regular source, without discarding
the tail. The capped part has the fixed bottom-energy bound required by
the actual clock-volume consumer, from the original full regular-F count.
The signed clock domain, literal input, initial-link factor, all bottom
ends and original epsilon factor remain unchanged. No spatial cover,
high-velocity estimate or complete cutting classification is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualBottomCapPartition

open Classical MeasureTheory Section10 ActualBottomLogEnergy
open scoped ENNReal BigOperators

noncomputable section

/-- The original bottom velocities, read on the literal full-real carrier. -/
def fullBottomVelocityCap {M : RawIncidence} (full : M.IsFull)
    (d : ℕ) (R : ℝ) : Set (Definition73RealAssociatedVariables d M) :=
  {input | ∀ bottom : M.BottomEnd,
    ‖((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      (d := d) full input).1 bottom.1).2‖ ≤ R}

theorem measurableSet_fullBottomVelocityCap {M : RawIncidence}
    (full : M.IsFull) (d : ℕ) (R : ℝ) :
    MeasurableSet (fullBottomVelocityCap full d R) := by
  let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
    (d := d) full
  change MeasurableSet {input | ∀ bottom : M.BottomEnd,
    ‖((chart input).1 bottom.1).2‖ ≤ R}
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro bottom
  exact measurableSet_le
    (((measurable_pi_apply bottom.1).comp chart.measurable.fst).snd.norm)
    measurable_const

/-- The actual literal source is exactly capped source PLUS complementary
tail. The capped test produces C853's bottom-energy premise with Cv fixed
by dimension and total layers, not chosen after the analytic B factory.
No source finiteness is required, and the tail is not claimed small. -/
theorem literal_source_eq_bottom_cap_add_tail
    (scales : RealScaleSequence) (dimension : 1 ≤ scales.dimension)
    (Gamma : ℕ) (small : (Gamma : ℝ) + 2 ≤ |Real.log scales.epsilon|)
    (ell : PositiveCumulantLayerIndex scales.layers) (M : LabeledMolecule)
    (source : RealScaleRegularFClauses scales Gamma ell M) (q : ℕ)
    (full : M.data.IsFull) (d : ℕ)
    (schedule : M.data.incidence.Definition73AtomLinearization)
    (hpath : M.data.incidence.LinePathWellFormed)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (lowestPositive : 1 ≤ M.data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling M.data.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) M.wellFormed
      labels scales.epsilon)
    (event : Set (Definition73RealAssociatedVariables d M.data.incidence))
    (eventMeasurable : MeasurableSet event) :
    let Q := fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input full lowestPositive
        labels tau fA initialLinks) input)
    let cap := fullBottomVelocityCap full d (|Real.log scales.epsilon| ^ q)
    let cappedQ := (event ∩ cap).indicator Q
    let tailQ := (event \ cap).indicator Q
    MeasurableSet (event ∩ cap) ∧ MeasurableSet (event \ cap) ∧
      (∀ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
        cappedQ
          ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).symm state) ≠ 0 →
          (∑ bottom ∈ M.data.incidence.bottomEndEdges, ‖(state.1 bottom).2‖ ^ 2) ≤
            (|Real.log scales.epsilon| ^ ((scales.sizeExponent + 2 * q : ℕ) : ℝ)) ^ 2) ∧
      schedule.definition73FullRegularAssociatedLIntegral full hpath presentations
          scales.epsilon (event.indicator Q) =
        schedule.definition73FullRegularAssociatedLIntegral full hpath presentations
            scales.epsilon cappedQ +
          schedule.definition73FullRegularAssociatedLIntegral full hpath presentations
            scales.epsilon tailQ := by
  intro Q cap cappedQ tailQ
  let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
    (d := d) full
  have capMeasurable : MeasurableSet cap :=
    measurableSet_fullBottomVelocityCap full d (|Real.log scales.epsilon| ^ q)
  refine ⟨eventMeasurable.inter capMeasurable,
    eventMeasurable.diff capMeasurable, ?_, ?_⟩
  · intro state nonzero
    have member : chart.symm state ∈ event ∩ cap := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside _)
    have bottomCap : ∀ bottom ∈ M.data.incidence.bottomEndEdges,
        ‖(state.1 bottom).2‖ ≤ |Real.log scales.epsilon| ^ q := by
      intro bottom bottomMember
      have bound := member.2 (⟨bottom, bottomMember⟩ : M.data.incidence.BottomEnd)
      change ‖((chart (chart.symm state)).1 bottom).2‖ ≤
        |Real.log scales.epsilon| ^ q at bound
      simpa only [chart.apply_symm_apply] using bound
    exact realScaleRegularF_bottom_energy_le_log_cutoff_sq scales dimension
      Gamma small ell M source q (fun edge => (state.1 edge).2) bottomCap
  · have measurableQ : Measurable Q := by
      exact ENNReal.measurable_ofReal.comp
        (measurable_definition73RealTimeZeroExtension
          (measurable_definition73FullLiteralEquation78Input full lowestPositive
            labels tau fA initialLinks))
    have partition : event.indicator Q = fun input => cappedQ input + tailQ input := by
      funext input
      by_cases member : input ∈ event
      · by_cases inside : input ∈ cap
        · simp [cappedQ, tailQ, Set.indicator_of_mem, member, inside]
        · simp [cappedQ, tailQ, Set.indicator_of_mem, member, inside]
      · simp [cappedQ, tailQ, Set.indicator_of_notMem, member]
    unfold RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
    rw [partition, lintegral_add_left
      (measurableQ.indicator (eventMeasurable.inter capMeasurable)), mul_add]

end

end Boltzmann.Molecule.ActualBottomCapPartition
