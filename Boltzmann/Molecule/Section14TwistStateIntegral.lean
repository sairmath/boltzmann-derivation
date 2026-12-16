module

public import Boltzmann.Molecule.Section14Twist
public import Boltzmann.Molecule.Definition73RawAtomStateKernel

/-!
# Proposition 14.2: retain every other edge and every actual atom time

The local cancellation on printed page 170 integrates just the selected
atom's two top phases. The following identity uses its actual raw state
kernel, whose outputs are written into the original shared edges and atom
time. After restricting phases to all the other edges, the resulting
measure is identical before and after the actual C/O twist. All time
coordinates, bottom inputs and the other original edges are retained.

This is a local marginal identity, not an equality of the complete output
states: collision and overlap generally have different outgoing phases.
No new integral kernel is constructed. Global physical realization,
chronological composition and the original class sum remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.Definition73AtomBranchPresentation

open Classical MeasureTheory

noncomputable section

variable {M : RawIncidence} {atom : M.Atom}

/-- Keep the same original four ports and serial pairing after the kind
change. The new presentation is constructed, not supplied as a premise. -/
abbrev section14Twist (presentation : M.Definition73AtomBranchPresentation atom)
    (current : M.Atom) :
    (M.section14TwistAt current).Definition73AtomBranchPresentation atom where
  bottomFirst := presentation.bottomFirst
  bottomSecond := presentation.bottomSecond
  topFirst := presentation.topFirst
  topSecond := presentation.topSecond
  bottomFirst_mem := presentation.bottomFirst_mem
  bottomSecond_mem := presentation.bottomSecond_mem
  topFirst_mem := presentation.topFirst_mem
  topSecond_mem := presentation.topSecond_mem
  bottomFirst_ne_second := presentation.bottomFirst_ne_second
  topFirst_ne_second := presentation.topFirst_ne_second
  first_serial := presentation.first_serial
  second_serial := presentation.second_serial
  bottom_exhaustive := presentation.bottom_exhaustive
  top_exhaustive := presentation.top_exhaustive

/-- Literal restriction of the state to all edges except this atom's two
outgoing edges. Every original atom-time coordinate is retained. -/
def section14RetainOtherEdges {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    ({edge : M.Edge // edge ∉ presentation.outgoingEdgeSupport} → PhasePoint d) ×
      (M.Atom → ℝ) :=
  (fun edge => state.1 edge.1, state.2)

theorem section14RetainOtherEdges_measurable {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom) :
    Measurable (presentation.section14RetainOtherEdges (d := d)) := by
  unfold section14RetainOtherEdges
  fun_prop

/-- The retained state sees the same original edge phases and the same time
write for any outgoing phase pair. -/
theorem section14RetainOtherEdges_update {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (output : (PhasePoint d × PhasePoint d) × ℝ) :
    presentation.section14RetainOtherEdges
        (presentation.updateAllEdgePhaseTimeState state output) =
      ((presentation.section14RetainOtherEdges state).1,
        Function.update state.2 atom output.2) := by
  apply Prod.ext
  · funext edge
    exact presentation.updateOutgoingAllEdgePhase_apply_of_not_mem
      state.1 output.1 edge.1 edge.2
  · rfl

/-- The actual raw atom-state measures agree after integrating the two
top phases, before and after the C/O twist on the same original atom. -/
theorem section14Twist_rawState_retainedMeasure_eq {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M) :
    (presentation.definition73RawAtomStateKernel epsilon state).map
        presentation.section14RetainOtherEdges =
      ((presentation.section14Twist atom).definition73RawAtomStateKernel epsilon state).map
        presentation.section14RetainOtherEdges := by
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
        (M.atomKind atom) incoming strict radius,
      definition73PhaseTimeRegularContactKernel_eq_dirac
        ((M.section14TwistAt atom).atomKind atom) incoming strict radius,
      Measure.map_dirac' updateMeasurable,
      Measure.map_dirac' updateMeasurableTwisted,
      Measure.map_dirac' presentation.section14RetainOtherEdges_measurable,
      Measure.map_dirac' presentation.section14RetainOtherEdges_measurable]
    congr 1
    change presentation.section14RetainOtherEdges
        (presentation.updateAllEdgePhaseTimeState state _) =
      presentation.section14RetainOtherEdges
        (presentation.updateAllEdgePhaseTimeState state _)
    rw [presentation.section14RetainOtherEdges_update,
      presentation.section14RetainOtherEdges_update]
  · rw [definition73PhaseTimeRegularContactKernel_eq_zero
        (M.atomKind atom) epsilon incoming contact,
      definition73PhaseTimeRegularContactKernel_eq_zero
        ((M.section14TwistAt atom).atomKind atom) epsilon incoming contact]
    simp only [Measure.map_zero]

end

end Boltzmann.Molecule.RawIncidence.Definition73AtomBranchPresentation
