module

public import Boltzmann.Molecule.Definition73FixedTopContactSurface
public import Boltzmann.Molecule.Definition73LocalSwapCovariance

/-!
# Every original fixed top slot has its exact contact-surface law

The surface chart first built with the second top fixed is transported by
the genuine simultaneous branch covariance, not a cardinality-only
relabeling. Each supplied original Fin 2 top slot reads the SAME anchor;
both original bottom slots, both original top slots, and signed time are
retained. The regular reverse kernel itself obeys the swap identity before
any top phase is integrated. No bottom marginal or null-slice conditional
measure is assumed, and no mixed fixed-end global operator is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.FixedTopSlotSurface

open Classical MeasureTheory ProbabilityTheory
open CollisionJointReversal
open FixedTopContactSurface
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {d : ℕ}

/-- The actual reverse C kernel covaries under simultaneous original branch
exchange. Time reversal and branch exchange commute; neither is omitted. -/
theorem reverseContactKernel_branchSwap (epsilon : ℝ)
    (top : PhasePoint d × PhasePoint d) :
    reverseContactKernel d epsilon (Prod.swap top) =
      (reverseContactKernel d epsilon top).map
        (definition73LocalTimePhaseBranchSwap d) := by
  have hswap : reversePair (Prod.swap top) = Prod.swap (reversePair top) := rfl
  rw [reverseContactKernel_apply, hswap,
    definition73RegularContactKernel_branchSwap,
    Measure.map_map measurable_reverseOutput
      (definition73LocalTimePhaseBranchSwap d).measurable,
    reverseContactKernel_apply,
    Measure.map_map (definition73LocalTimePhaseBranchSwap d).measurable
      measurable_reverseOutput]
  apply Measure.map_congr
  exact Filter.Eventually.of_forall fun _ => rfl

/-- Insert the fixed anchor into its literal original ordered top slot. -/
def topAtSlot (slot : Fin 2) (anchor partner : PhasePoint d) :
    PhasePoint d × PhasePoint d :=
  if slot = 0 then (anchor, partner) else (partner, anchor)

theorem topAtSlot_read (slot : Fin 2) (anchor partner : PhasePoint d) :
    definition73PhasePairAtSlot (topAtSlot slot anchor partner) slot = anchor := by
  unfold topAtSlot definition73PhasePairAtSlot
  split_ifs <;> rfl

/-- Exchange BOTH ordered pairs when moving the canonical second anchor
to the first original slot. The signed time is never changed. -/
def orientJoint (slot : Fin 2) (joint : ContactJoint d) : ContactJoint d :=
  if slot = 0 then (joint.1, (Prod.swap joint.2.1, Prod.swap joint.2.2)) else joint

theorem measurable_orientJoint (slot : Fin 2) :
    Measurable (orientJoint (d := d) slot) := by
  unfold orientJoint
  split_ifs <;> fun_prop

theorem orientJoint_time (slot : Fin 2) (joint : ContactJoint d) :
    (orientJoint slot joint).1 = joint.1 := by
  unfold orientJoint
  split_ifs <;> rfl

/-- This is an explicit original-slot decoder, with no chosen bijection. -/
def slotSurfaceDecoder (epsilon : ℝ) (slot : Fin 2) (anchor : PhasePoint d)
    (parameters : SurfaceParameters d) : ContactJoint d :=
  orientJoint slot (surfaceDecoder epsilon anchor parameters)

theorem measurable_slotSurfaceDecoder (epsilon : ℝ) (slot : Fin 2)
    (anchor : PhasePoint d) :
    Measurable (slotSurfaceDecoder epsilon slot anchor) :=
  (measurable_orientJoint slot).comp (measurable_surfaceDecoder epsilon anchor)

theorem slotSurfaceDecoder_top_read (epsilon : ℝ) (slot : Fin 2)
    (anchor : PhasePoint d) (parameters : SurfaceParameters d) :
    definition73PhasePairAtSlot
      (slotSurfaceDecoder epsilon slot anchor parameters).2.2 slot = anchor := by
  unfold slotSurfaceDecoder orientJoint surfaceDecoder
    CollisionJointSurfaceReversal.surfacePhasePair definition73PhasePairAtSlot
  split_ifs <;> rfl

/-- The original oriented top separation is explicit: moving the anchor
to the first slot reverses the canonical surface vector, not the clock. -/
theorem slotSurfaceDecoder_topSeparation (epsilon : ℝ) (slot : Fin 2)
    (anchor : PhasePoint d) (parameters : SurfaceParameters d) :
    let joint := slotSurfaceDecoder epsilon slot anchor parameters
    joint.2.2.1.1 - joint.2.2.2.1 +
        joint.1 • (joint.2.2.1.2 - joint.2.2.2.2) =
      if slot = 0 then -parameters.2.2 else parameters.2.2 := by
  unfold slotSurfaceDecoder orientJoint surfaceDecoder
    CollisionJointSurfaceReversal.surfacePhasePair
  split_ifs <;> dsimp only [Prod.swap] <;> module

/-- The decoded bottom and top are related by the ACTUAL ordered C update
on the contact surface, including the first-slot orientation change. -/
theorem slotSurfaceDecoder_serialOutput {epsilon : ℝ} (he : 0 < epsilon)
    (slot : Fin 2) (anchor : PhasePoint d) (parameters : SurfaceParameters d)
    (hr : ‖parameters.2.2‖ = epsilon) :
    let joint := slotSurfaceDecoder epsilon slot anchor parameters
    definition73SerialOutput .C epsilon (joint.1, joint.2.1) = joint.2.2 := by
  have actual := CollisionJointSurfaceReversal.serialOutput_recoveredIncoming
    he parameters.2.2 hr parameters.2.1 (parameters.1, anchor.2) anchor.1
  unfold slotSurfaceDecoder orientJoint surfaceDecoder
  split_ifs
  · dsimp only
    exact (definition73SerialOutput_branchSwap .C epsilon
      (parameters.2.1, CollisionJointSurfaceReversal.recoveredIncoming
        epsilon parameters.2.2 parameters.2.1 (parameters.1, anchor.2) anchor.1)).trans
          (congrArg Prod.swap actual)
  · exact actual

/-- Native complement phase volume followed by the real reverse C fiber,
with all original bottom/top/time coordinates in the SAME observable. -/
theorem lintegral_reverseContact_atSlot (epsilon : ℝ) (slot : Fin 2)
    (anchor : PhasePoint d) {Q : ContactJoint d → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ partner : PhasePoint d, ∫⁻ output,
      Q (output.1, (output.2, topAtSlot slot anchor partner))
        ∂reverseContactKernel d epsilon (topAtSlot slot anchor partner)) =
      ∫⁻ joint, Q (orientJoint slot joint) ∂anchoredReverseMeasure epsilon anchor := by
  have htest : Measurable (fun joint : ContactJoint d => Q (orientJoint slot joint)) :=
    hQ.comp (measurable_orientJoint slot)
  rw [lintegral_anchoredReverseMeasure epsilon anchor htest]
  apply lintegral_congr
  intro partner
  by_cases hslot : slot = 0
  · simp only [topAtSlot, orientJoint, hslot, ite_eq_left]
    have hswap := reverseContactKernel_branchSwap epsilon (partner, anchor)
    change reverseContactKernel d epsilon (anchor, partner) = _ at hswap
    have houtput : Measurable (fun output : ℝ × (PhasePoint d × PhasePoint d) =>
        Q (output.1, (output.2, (anchor, partner)))) :=
      hQ.comp (measurable_fst.prodMk
        (measurable_snd.prodMk measurable_const))
    rw [hswap, lintegral_map houtput
      (definition73LocalTimePhaseBranchSwap d).measurable]
    rfl
  · simp only [topAtSlot, orientJoint, hslot, ite_false]

/-- Exact independent surface representation at either supplied original
top slot. The selected slot is read pointwise; bottoms remain a genuine
joint distribution and are not conditioned on another prescribed value. -/
theorem lintegral_reverseContact_atSlot_surface (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon) (slot : Fin 2) (anchor : PhasePoint d)
    {Q : ContactJoint d → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ partner : PhasePoint d, ∫⁻ output,
      Q (output.1, (output.2, topAtSlot slot anchor partner))
        ∂reverseContactKernel d epsilon (topAtSlot slot anchor partner)) =
      ∫⁻ parameters, Q (slotSurfaceDecoder epsilon slot anchor parameters)
        ∂surfaceParameterMeasure epsilon anchor := by
  have htest : Measurable (fun joint : ContactJoint d => Q (orientJoint slot joint)) :=
    hQ.comp (measurable_orientJoint slot)
  rw [lintegral_reverseContact_atSlot epsilon slot anchor hQ,
    anchoredReverseMeasure_eq_surface hd he anchor, anchoredSurfaceMeasure,
    lintegral_map htest
      (measurable_surfaceDecoder epsilon anchor)]
  rfl

/-- Every measurable signed-time window and arbitrary original bottom/top
event is retained in the same surface identity, including endpoints. -/
theorem lintegral_reverseContact_atSlot_indicator (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon) (slot : Fin 2) (anchor : PhasePoint d)
    {event : Set (ContactJoint d)} (hevent : MeasurableSet event)
    {Q : ContactJoint d → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ partner : PhasePoint d, ∫⁻ output,
      event.indicator Q (output.1, (output.2, topAtSlot slot anchor partner))
        ∂reverseContactKernel d epsilon (topAtSlot slot anchor partner)) =
      ∫⁻ parameters,
        event.indicator Q (slotSurfaceDecoder epsilon slot anchor parameters)
        ∂surfaceParameterMeasure epsilon anchor :=
  lintegral_reverseContact_atSlot_surface hd he slot anchor (hQ.indicator hevent)

end

end Boltzmann.Molecule.FixedTopSlotSurface
