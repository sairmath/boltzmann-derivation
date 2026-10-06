module

public import Boltzmann.Molecule.Section14TwistStateIntegral
public import Boltzmann.Molecule.Definition75HeadBoundaryInvariance
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Equation (14.1) and its actual local C/O cancellation

The single-layer input on printed page 169 is the signed product of g at
the shifted original bottom ends, restricted to the literal time domain D.
It has the printed plus spatial shift and no initial-link factor. Changing
an atom kind leaves this function unchanged. Writing either outgoing phase
pair also gives the same value when the event time is held fixed.

For the original raw atom-state kernels these identities prove equality
of the two signed integrals and cancellation after multiplying by the
actual overlap signs. This is the local factor step in Proposition 14.2;
it is not yet its full molecule integral or quotient-class sum.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

open Classical MeasureTheory
open scoped BigOperators

noncomputable section

/-- The literal single-layer equation-(14.1) input, with signed g, the plus
spatial shift, every original bottom end and the strict associated domain. -/
def section14InputQ {d : ℕ} (data : MoleculeData) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) : ℝ :=
  if state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau then
    ∏ edge : data.incidence.BottomEnd,
      g ( (state.1 edge.1).1 +
          (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)) • (state.1 edge.1).2,
        (state.1 edge.1).2 )
  else 0

theorem section14InputQ_measurable {d : ℕ} (data : MoleculeData)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (hg : Measurable g) :
    Measurable (data.section14InputQ tau g) := by
  unfold section14InputQ
  apply Measurable.ite
    ((measurableSet_definition73RealAssociatedTimeDomain data.layers tau).preimage
      measurable_snd)
  · apply Finset.measurable_prod
    intro edge _
    exact hg.comp (by fun_prop)
  · exact measurable_const

/-- Equation (14.1) is the same function before and after the actual twist,
on the identical original edge/time carrier. -/
theorem section14InputQ_twist_eq {d : ℕ} (data : MoleculeData)
    (atom : data.incidence.Atom) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) :
    (data.section14TwistAt atom).section14InputQ tau g = data.section14InputQ tau g := by
  rfl

/-- The concrete input reads only the bottom-end phases and actual times. -/
theorem section14InputQ_eq_of_bottom_and_times {d : ℕ} (data : MoleculeData)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (first second : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (bottom : ∀ edge : data.incidence.BottomEnd, first.1 edge.1 = second.1 edge.1)
    (times : first.2 = second.2) :
    data.section14InputQ tau g first = data.section14InputQ tau g second := by
  unfold section14InputQ
  rw [times]
  split_ifs
  · apply Finset.prod_congr rfl
    intro edge _
    rw [bottom edge]
  · rfl

/-- The two original top-edge writes cannot change a bottom-end input;
with the same atom-time write, the actual Q values coincide. -/
theorem section14InputQ_update_pair_eq {d : ℕ} (data : MoleculeData)
    (path : data.incidence.LinePathWellFormed) (atom : data.incidence.Atom)
    (presentation : data.incidence.Definition73AtomBranchPresentation atom)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (first second : PhasePoint d × PhasePoint d) (time : ℝ) :
    data.section14InputQ tau g (presentation.updateAllEdgePhaseTimeState state (first, time)) =
      data.section14InputQ tau g (presentation.updateAllEdgePhaseTimeState state (second, time)) := by
  refine data.section14InputQ_eq_of_bottom_and_times tau g _ _ ?_ ?_
  · intro edge
    exact (presentation.updateOutgoingAllEdgePhase_apply_bottomEnd
      path state.1 first edge.1 edge.2).trans
        (presentation.updateOutgoingAllEdgePhase_apply_bottomEnd
          path state.1 second edge.1 edge.2).symm
  · rfl

/-- The local signed integral of the original (14.1) input is invariant
under the actual C/O change. Its equality is proved from the existing
regular contact fibers and the bottom-end invariance above. -/
theorem section14InputQ_rawAtom_integral_twist_eq {d : ℕ} (data : MoleculeData)
    (path : data.incidence.LinePathWellFormed) (atom : data.incidence.Atom)
    (presentation : data.incidence.Definition73AtomBranchPresentation atom)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (hg : Measurable g)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    ∫ final, data.section14InputQ tau g final
        ∂presentation.definition73RawAtomStateKernel epsilon state =
      ∫ final, (data.section14TwistAt atom).section14InputQ tau g final
        ∂(presentation.section14Twist atom).definition73RawAtomStateKernel epsilon state := by
  rw [data.section14InputQ_twist_eq atom tau g]
  let twisted := presentation.section14Twist atom
  let incoming := presentation.incomingPhasePair state.1
  have updateMeasurable : Measurable
      (fun output : Definition73LocalPhaseTimeOutput d =>
        presentation.updateAllEdgePhaseTimeState state output) :=
    presentation.measurable_updateAllEdgePhaseTimeState.comp
      (measurable_const.prodMk measurable_id)
  have updateMeasurableTwisted : Measurable
      (fun output : Definition73LocalPhaseTimeOutput d =>
        twisted.updateAllEdgePhaseTimeState state output) :=
    twisted.measurable_updateAllEdgePhaseTimeState.comp
      (measurable_const.prodMk measurable_id)
  have sameIncoming : twisted.incomingPhasePair state.1 = incoming := rfl
  rw [presentation.definition73RawAtomStateKernel_apply,
    twisted.definition73RawAtomStateKernel_apply,
    presentation.definition73RawAtomPhaseTimeKernel_apply,
    twisted.definition73RawAtomPhaseTimeKernel_apply, sameIncoming]
  by_cases contact : ∃ time ∈ definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2),
      ‖incoming.1.1 - incoming.2.1 + time • (incoming.1.2 - incoming.2.2)‖ = epsilon
  · obtain ⟨time, strict, radius⟩ := contact
    rw [definition73PhaseTimeRegularContactKernel_eq_dirac
        (data.incidence.atomKind atom) incoming strict radius,
      definition73PhaseTimeRegularContactKernel_eq_dirac
        ((data.incidence.section14TwistAt atom).atomKind atom) incoming strict radius,
      Measure.map_dirac' updateMeasurable,
      Measure.map_dirac' updateMeasurableTwisted,
      integral_dirac' _ _ (data.section14InputQ_measurable tau g hg).stronglyMeasurable,
      integral_dirac' _ _ (data.section14InputQ_measurable tau g hg).stronglyMeasurable]
    exact data.section14InputQ_update_pair_eq path atom presentation tau g state _ _ time
  · rw [definition73PhaseTimeRegularContactKernel_eq_zero
        (data.incidence.atomKind atom) epsilon incoming contact,
      definition73PhaseTimeRegularContactKernel_eq_zero
        ((data.incidence.section14TwistAt atom).atomKind atom) epsilon incoming contact]
    simp only [Measure.map_zero, integral_zero_measure]

/-- The two actual local signed terms cancel with the original overlap
counts. No cross-kind integral equality is a premise. -/
theorem section14InputQ_signed_local_pair_cancels {d : ℕ} (data : MoleculeData)
    (path : data.incidence.LinePathWellFormed) (atom : data.incidence.Atom)
    (presentation : data.incidence.Definition73AtomBranchPresentation atom)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (hg : Measurable g)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    (-1 : ℝ) ^ data.incidence.overlapAtoms.card *
        (∫ final, data.section14InputQ tau g final
          ∂presentation.definition73RawAtomStateKernel epsilon state) +
      (-1 : ℝ) ^ (data.incidence.section14TwistAt atom).overlapAtoms.card *
        (∫ final, (data.section14TwistAt atom).section14InputQ tau g final
          ∂(presentation.section14Twist atom).definition73RawAtomStateKernel epsilon state) = 0 := by
  rw [data.incidence.section14TwistAt_sign atom,
    ← data.section14InputQ_rawAtom_integral_twist_eq path atom presentation tau g hg epsilon state]
  ring

end

end Boltzmann.Molecule.MoleculeData
