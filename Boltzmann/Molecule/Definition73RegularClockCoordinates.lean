module

public import Boltzmann.Molecule.AssociatedReductionResidualContact
public import Boltzmann.Molecule.Definition73RegularContactSupport

/-!
# Exact regular-state clock covariance on the original carriers

Locked source: arXiv:2408.07818v3, Definition 7.3, equations (7.3)--(7.5),
Remark 7.4 and Proposition 7.5, printed pages 64--67. A simultaneous origin
change sends each real event time to time + origin and each virtual edge
phase to freeTransport (-origin). These are genuine measurable equivalences
on the entire original all-edge/time carrier and on every actual bottom
phase. No time is clamped and no bottom or empty end is removed.

The original C/O regular-contact predicate is invariant under this exact
change. Strict radial sign, contact norm and ordered serial outputs are
transported using their already proved literal formulas. The whole time
domain D is NOT asserted invariant: its layer endpoints remain fixed.

The bottom equivalence preserves the actual ordinary finite-product phase
volume and is jointly measurable in origin and bottom. These facts are a
route toward a separate fixed-event-time nullity argument using ordinary
bottom volume and a real shift parameter, not an assertion that ambient
time-null sets pull back through a Dirac measure. No exceptional-set,
physical-indicator, global flow or input-sign identification is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- Inverse free transport on each actual bottom virtual phase. -/
def definition73BottomClockOriginMeasurableEquiv (origin : ℝ) :
    Definition73BottomEndPhaseConfiguration d M ≃ᵐ
      Definition73BottomEndPhaseConfiguration d M where
  toEquiv :=
    { toFun := fun bottom edge ↦ Kinetic.freeTransport (-origin) (bottom edge)
      invFun := fun bottom edge ↦ Kinetic.freeTransport origin (bottom edge)
      left_inv := by
        intro bottom
        funext edge
        change Kinetic.freeTransport origin (Kinetic.freeTransport (-origin) (bottom edge)) = _
        rw [← Kinetic.freeTransport_add, add_neg_cancel, Kinetic.freeTransport_zero]
      right_inv := by
        intro bottom
        funext edge
        change Kinetic.freeTransport (-origin) (Kinetic.freeTransport origin (bottom edge)) = _
        rw [← Kinetic.freeTransport_add, neg_add_cancel, Kinetic.freeTransport_zero] }
  measurable_toFun := measurable_pi_lambda _ fun edge ↦
    (Kinetic.measurable_freeTransport (-origin)).comp (measurable_pi_apply edge)
  measurable_invFun := measurable_pi_lambda _ fun edge ↦
    (Kinetic.measurable_freeTransport origin).comp (measurable_pi_apply edge)

/-- The simultaneous original-edge and all-real-time clock change. -/
def definition73AllEdgeClockOriginMeasurableEquiv (origin : ℝ) :
    Definition73AllEdgeRealAssociatedVariables d M ≃ᵐ
      Definition73AllEdgeRealAssociatedVariables d M where
  toEquiv :=
    { toFun := fun state ↦
        (fun edge ↦ Kinetic.freeTransport (-origin) (state.1 edge),
          fun atom ↦ state.2 atom + origin)
      invFun := fun state ↦
        (fun edge ↦ Kinetic.freeTransport origin (state.1 edge),
          fun atom ↦ state.2 atom - origin)
      left_inv := by
        intro state
        apply Prod.ext
        · funext edge
          change Kinetic.freeTransport origin
            (Kinetic.freeTransport (-origin) (state.1 edge)) = _
          rw [← Kinetic.freeTransport_add, add_neg_cancel, Kinetic.freeTransport_zero]
        · funext atom
          exact add_sub_cancel_right (state.2 atom) origin
      right_inv := by
        intro state
        apply Prod.ext
        · funext edge
          change Kinetic.freeTransport (-origin)
            (Kinetic.freeTransport origin (state.1 edge)) = _
          rw [← Kinetic.freeTransport_add, neg_add_cancel, Kinetic.freeTransport_zero]
        · funext atom
          exact sub_add_cancel (state.2 atom) origin }
  measurable_toFun := by
    change Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M ↦
      (fun edge ↦ Kinetic.freeTransport (-origin) (state.1 edge),
        fun atom ↦ state.2 atom + origin))
    unfold Kinetic.freeTransport
    fun_prop
  measurable_invFun := by
    change Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M ↦
      (fun edge ↦ Kinetic.freeTransport origin (state.1 edge),
        fun atom ↦ state.2 atom - origin))
    unfold Kinetic.freeTransport
    fun_prop

/-- The bottom map retains every original coordinate and its velocity. -/
theorem definition73BottomClockOriginMeasurableEquiv_apply
    (origin : ℝ) (bottom : Definition73BottomEndPhaseConfiguration d M) :
    definition73BottomClockOriginMeasurableEquiv origin bottom =
      fun edge ↦ Kinetic.freeTransport (-origin) (bottom edge) := rfl

/-- The exact time reader adds the same real origin at every atom. -/
theorem definition73AllEdgeClockOriginMeasurableEquiv_apply
    (origin : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M) :
    definition73AllEdgeClockOriginMeasurableEquiv origin state =
      (fun edge ↦ Kinetic.freeTransport (-origin) (state.1 edge),
        fun atom ↦ state.2 atom + origin) := rfl

-- Match the actual bottom enumeration used by the independent joint measure.
attribute [local instance 2000] Fintype.ofFinite

/-- Ordinary all-bottom volume is invariant under the actual clock shear.
This is not an invariance claim for a singular conditional measure. -/
theorem measurePreserving_definition73BottomClockOriginMeasurableEquiv (origin : ℝ) :
    MeasurePreserving
      (definition73BottomClockOriginMeasurableEquiv (d := d) (M := M) origin)
      volume volume := by
  exact MeasureTheory.volume_preserving_pi fun _ : M.BottomEnd ↦
    Kinetic.measurePreserving_freeTransport (-origin)

/-- Joint measurability includes the actual real shift parameter. -/
theorem measurable_definition73BottomClockOrigin_joint :
    Measurable (fun input : ℝ × Definition73BottomEndPhaseConfiguration d M ↦
      definition73BottomClockOriginMeasurableEquiv input.1 input.2) := by
  change Measurable (fun input : ℝ × Definition73BottomEndPhaseConfiguration d M ↦
    fun edge ↦ Kinetic.freeTransport (-input.1) (input.2 edge))
  unfold Kinetic.freeTransport
  fun_prop

/-- Restricting the changed all-edge phase tuple reads exactly the changed
original bottom tuple, including the same empty ends. -/
theorem definition73BottomEndPhaseRestriction_clockOrigin
    (origin : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M) :
    definition73BottomEndPhaseRestriction
        (definition73AllEdgeClockOriginMeasurableEquiv origin state).1 =
      definition73BottomClockOriginMeasurableEquiv origin
        (definition73BottomEndPhaseRestriction state.1) := rfl

namespace RawIncidence.Definition73AtomBranchPresentation

/-- Every actual C/O regular-contact conjunction is invariant under the
literal simultaneous clock-origin change, without a positivity premise. -/
theorem definition73RegularContactStateSet_clockOrigin_iff
    {atom : M.Atom} (presentation : M.Definition73AtomBranchPresentation atom)
    (epsilon origin : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M) :
    definition73AllEdgeClockOriginMeasurableEquiv origin state ∈
        presentation.definition73RegularContactStateSet epsilon ↔
      state ∈ presentation.definition73RegularContactStateSet epsilon := by
  let incoming := presentation.incomingPhasePair state.1
  let outgoing := presentation.outgoingPhasePair state.1
  have hseparation :
      (Kinetic.freeTransport (-origin) incoming.1).1 -
          (Kinetic.freeTransport (-origin) incoming.2).1 +
          (state.2 atom + origin) •
            ((Kinetic.freeTransport (-origin) incoming.1).2 -
              (Kinetic.freeTransport (-origin) incoming.2).2) =
        incoming.1.1 - incoming.2.1 + state.2 atom • (incoming.1.2 - incoming.2.2) := by
    dsimp only [Kinetic.freeTransport]
    module
  have hpair : Function.Injective (fun pair : PhasePoint d × PhasePoint d ↦
      (Kinetic.freeTransport (-origin) pair.1, Kinetic.freeTransport (-origin) pair.2)) :=
    (Equiv.prodCongr (Kinetic.freeTransportEquiv (-origin))
      (Kinetic.freeTransportEquiv (-origin))).injective
  change
    ((state.2 atom + origin ∈ definition73IncomingTimes
        ((Kinetic.freeTransport (-origin) incoming.1).1 -
          (Kinetic.freeTransport (-origin) incoming.2).1)
        ((Kinetic.freeTransport (-origin) incoming.1).2 -
          (Kinetic.freeTransport (-origin) incoming.2).2)) ∧
      ‖(Kinetic.freeTransport (-origin) incoming.1).1 -
          (Kinetic.freeTransport (-origin) incoming.2).1 +
          (state.2 atom + origin) •
            ((Kinetic.freeTransport (-origin) incoming.1).2 -
              (Kinetic.freeTransport (-origin) incoming.2).2)‖ = epsilon ∧
      (Kinetic.freeTransport (-origin) outgoing.1,
          Kinetic.freeTransport (-origin) outgoing.2) =
        definition73SerialOutput (M.atomKind atom) epsilon
          (state.2 atom + origin, (Kinetic.freeTransport (-origin) incoming.1,
            Kinetic.freeTransport (-origin) incoming.2))) ↔
      state.2 atom ∈ definition73IncomingTimes
          (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) ∧
        ‖incoming.1.1 - incoming.2.1 + state.2 atom • (incoming.1.2 - incoming.2.2)‖ =
          epsilon ∧
        outgoing = definition73SerialOutput (M.atomKind atom) epsilon (state.2 atom, incoming)
  rw [definition73IncomingTimes_clockOrigin, hseparation, definition73SerialOutput_clockOrigin]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ hpair.eq_iff

end RawIncidence.Definition73AtomBranchPresentation

end

end Boltzmann.Molecule
