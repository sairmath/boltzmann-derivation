module

public import Boltzmann.Molecule.ActualComplementCausalReadback
public import Boltzmann.Molecule.ActualComplementResidualImage
public import Boltzmann.Molecule.ActualMaskedLocalResidualTransport
public import Boltzmann.Molecule.Definition73FixedBottomFluxProducts

/-!
# Actual scheduled complementary residual rows and radial weights

Locked source: Definition 7.3 and Proposition 8.14 / Remark 8.15,
printed pp.64--67 and 72--74. The scheduled map is exactly the existing
reduced residual conjugated by the scalar-one complementary schedule chart.
Its local rows use the actual incoming reader of the decoded shared history,
not independently supplied incoming pairs.


The complete local row agrees with the proved masked residual map, including
its literal scalar radius-minus-epsilon coordinate. Agreement through an
index determines that row; strictly earlier blocks determine its incoming
pair. No claim is made that a compressed update changes only one full output.
The actual radial Jacobian product is reindexed once, with the original
signed clock at each atom, and the strict stratum is the exact conjunction
of those original incoming-time conditions. Every bottom, fixed/empty end,
kind and mask is retained in all dimensions and at every real epsilon.
No source, contact, diagonal, causality or measure-transport premise is added.
This is not the finite measure induction or a printed-flux identification.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualScheduledResidualRows

open Classical MeasureTheory Set
open ActualConsumedResidualSlice ActualComplementHistoryCoordinates
open ActualComplementScheduleVolume ActualComplementCausalReadback
open ActualComplementResidualImage ActualMaskedLocalResidualTransport
open ConsumedMaskScheduleGrouping MaskedOverlapLocalDisintegration
open ConsumedBranchLocalCompression
open scoped ENNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)

private theorem schedule_projectResidual_apply
    (residual : M.Atom → Definition73LocalPhaseTimeOutput d) (index : Fin M.atomCount) :
    scheduleMeasurableEquiv schedule hpath presentations selection d
        (projectResidual hpath presentations selection residual) index =
      compressOutput (branchesAtIndex schedule hpath presentations selection index)
        (residual (schedule.atomAt index)) := by
  apply Prod.ext
  · funext branch
    rcases branch with ⟨branch, remaining⟩
    cases branch <;> rfl
  · rfl

/-- The actual reduced residual in the exact dependent scheduled blocks;
the chart changes only the coordinate grouping, not any source law. -/
def scheduledReducedResidual (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (blocks : ∀ index : Fin M.atomCount,
      CompressedOutput d (branchesAtIndex schedule hpath presentations selection index)) :
    ∀ index : Fin M.atomCount,
      CompressedOutput d (branchesAtIndex schedule hpath presentations selection index) :=
  scheduleMeasurableEquiv schedule hpath presentations selection d
    (reducedResidual schedule hpath presentations selection epsilon bottom
      ((scheduleMeasurableEquiv schedule hpath presentations selection d).symm blocks))

/-- Every row is exactly the actual local masked map at the causal incoming
pair and the supplied block, with vector and scalar readers both preserved. -/
theorem scheduledReducedResidual_apply (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (blocks : ∀ index : Fin M.atomCount,
      CompressedOutput d (branchesAtIndex schedule hpath presentations selection index))
    (index : Fin M.atomCount) :
    scheduledReducedResidual schedule hpath presentations selection epsilon bottom blocks index =
      localResidualCoordinates (branchesAtIndex schedule hpath presentations selection index)
        (M.atomKind (schedule.atomAt index)) epsilon
        (scheduledIncoming schedule hpath presentations selection bottom
          ((scheduleMeasurableEquiv schedule hpath presentations selection d).symm blocks) index)
        (blocks index) := by
  unfold scheduledReducedResidual reducedResidual
  rw [schedule_projectResidual_apply]
  change compressOutput (branchesAtIndex schedule hpath presentations selection index)
      (definition73PrintedRadiusResidualMeasurableEquiv epsilon
        (definition73PrintedPhaseRadiusCoordinates (M.atomKind (schedule.atomAt index)) epsilon
          (scheduledIncoming schedule hpath presentations selection bottom
            ((scheduleMeasurableEquiv schedule hpath presentations selection d).symm blocks) index)
          (decodedOutputs schedule hpath presentations selection bottom
            ((scheduleMeasurableEquiv schedule hpath presentations selection d).symm blocks)
              (schedule.atomAt index)))) = _
  rw [decodedOutputs_eq_decodeOutput, MeasurableEquiv.apply_symm_apply]
  rfl

/-- Measurability is joint in the original bottom tuple and all scheduled
remaining phase/time blocks, even when a local mask consumes both branches. -/
theorem measurable_scheduledReducedResidual (epsilon : ℝ) :
    Measurable (fun input : Definition73BottomEndPhaseConfiguration d M ×
      (∀ index : Fin M.atomCount,
        CompressedOutput d (branchesAtIndex schedule hpath presentations selection index)) =>
      scheduledReducedResidual schedule hpath presentations selection epsilon input.1 input.2) := by
  apply measurable_pi_lambda
  intro index
  have incoming : Measurable (fun input : Definition73BottomEndPhaseConfiguration d M ×
      (∀ position : Fin M.atomCount,
        CompressedOutput d (branchesAtIndex schedule hpath presentations selection position)) =>
      scheduledIncoming schedule hpath presentations selection input.1
        ((scheduleMeasurableEquiv schedule hpath presentations selection d).symm input.2) index) :=
    (measurable_scheduledIncoming schedule hpath presentations selection index).comp
    (measurable_fst.prodMk
      ((scheduleMeasurableEquiv schedule hpath presentations selection d).symm.measurable.comp
        measurable_snd))
  have row := (measurable_localResidualCoordinates
    (branchesAtIndex schedule hpath presentations selection index)
    (M.atomKind (schedule.atomAt index)) epsilon).comp
      (incoming.prodMk ((measurable_pi_apply index).comp measurable_snd))
  simpa only [scheduledReducedResidual_apply, Function.comp_def] using row

private theorem incoming_eq_of_blocks_agree_before
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (first second : ∀ index : Fin M.atomCount,
      CompressedOutput d (branchesAtIndex schedule hpath presentations selection index))
    (index : Fin M.atomCount) (agree : ∀ earlier, earlier < index → first earlier = second earlier) :
    scheduledIncoming schedule hpath presentations selection bottom
        ((scheduleMeasurableEquiv schedule hpath presentations selection d).symm first) index =
      scheduledIncoming schedule hpath presentations selection bottom
        ((scheduleMeasurableEquiv schedule hpath presentations selection d).symm second) index := by
  apply scheduledIncoming_eq_of_agree_before
  intro earlier before
  simpa only [MeasurableEquiv.apply_symm_apply] using agree earlier before

/-- Genuine lower-triangular row dependence on complementary blocks.
Later FULL decoded outputs are allowed to change. -/
theorem scheduledReducedResidual_eq_of_agree_through (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (first second : ∀ index : Fin M.atomCount,
      CompressedOutput d (branchesAtIndex schedule hpath presentations selection index))
    (index : Fin M.atomCount) (agree : ∀ earlier, earlier ≤ index → first earlier = second earlier) :
    scheduledReducedResidual schedule hpath presentations selection epsilon bottom first index =
      scheduledReducedResidual schedule hpath presentations selection epsilon bottom second index := by
  have incoming := incoming_eq_of_blocks_agree_before schedule hpath presentations selection
    bottom first second index (fun earlier before => agree earlier before.le)
  rw [scheduledReducedResidual_apply, scheduledReducedResidual_apply, incoming, agree index le_rfl]

private theorem decodedOutputs_block_time
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (blocks : ∀ index : Fin M.atomCount,
      CompressedOutput d (branchesAtIndex schedule hpath presentations selection index))
    (index : Fin M.atomCount) :
    (decodedOutputs schedule hpath presentations selection bottom
      ((scheduleMeasurableEquiv schedule hpath presentations selection d).symm blocks)
        (schedule.atomAt index)).2 = (blocks index).2 := by
  have readback := decodedOutputs_compress schedule hpath presentations selection bottom
    ((scheduleMeasurableEquiv schedule hpath presentations selection d).symm blocks) index
  rw [MeasurableEquiv.apply_symm_apply] at readback
  exact congrArg Prod.snd readback

/-- One original radial factor at one actual schedule index. This uses the
stored signed time and the actual separation normal, not epsilon-normal flux. -/
def scheduledRadialWeight (bottom : Definition73BottomEndPhaseConfiguration d M)
    (blocks : ∀ index : Fin M.atomCount,
      CompressedOutput d (branchesAtIndex schedule hpath presentations selection index))
    (index : Fin M.atomCount) : ℝ≥0∞ :=
  let incoming := scheduledIncoming schedule hpath presentations selection bottom
    ((scheduleMeasurableEquiv schedule hpath presentations selection d).symm blocks) index
  definition73RadialFlux (incoming.1.1 - incoming.2.1)
    (incoming.1.2 - incoming.2.2) (blocks index).2

/-- The actual radial row weight is jointly measurable, without strictness
or a positive-diameter assumption. -/
theorem measurable_scheduledRadialWeight (index : Fin M.atomCount) :
    Measurable (fun input : Definition73BottomEndPhaseConfiguration d M ×
      (∀ index : Fin M.atomCount,
        CompressedOutput d (branchesAtIndex schedule hpath presentations selection index)) =>
      scheduledRadialWeight schedule hpath presentations selection input.1 input.2 index) := by
  have incoming : Measurable (fun input : Definition73BottomEndPhaseConfiguration d M ×
      (∀ position : Fin M.atomCount,
        CompressedOutput d (branchesAtIndex schedule hpath presentations selection position)) =>
      scheduledIncoming schedule hpath presentations selection input.1
        ((scheduleMeasurableEquiv schedule hpath presentations selection d).symm input.2) index) :=
    (measurable_scheduledIncoming schedule hpath presentations selection index).comp
    (measurable_fst.prodMk
      ((scheduleMeasurableEquiv schedule hpath presentations selection d).symm.measurable.comp
        measurable_snd))
  have clock : Measurable (fun input : Definition73BottomEndPhaseConfiguration d M ×
      (∀ position : Fin M.atomCount,
        CompressedOutput d (branchesAtIndex schedule hpath presentations selection position)) =>
      (input.2 index).2) := ((measurable_pi_apply index).comp measurable_snd).snd
  have flux : Measurable (fun input : (Velocity d × Velocity d) × ℝ =>
      definition73RadialFlux input.1.1 input.1.2 input.2) := by
    unfold definition73RadialFlux
    fun_prop
  let incomingMap := fun input : Definition73BottomEndPhaseConfiguration d M ×
      (∀ position : Fin M.atomCount,
        CompressedOutput d (branchesAtIndex schedule hpath presentations selection position)) =>
    scheduledIncoming schedule hpath presentations selection input.1
      ((scheduleMeasurableEquiv schedule hpath presentations selection d).symm input.2) index
  exact flux.comp
    (g := fun input : (Velocity d × Velocity d) × ℝ =>
      definition73RadialFlux input.1.1 input.1.2 input.2)
    (f := fun input : Definition73BottomEndPhaseConfiguration d M ×
      (∀ position : Fin M.atomCount,
        CompressedOutput d (branchesAtIndex schedule hpath presentations selection position)) =>
      (((incomingMap input).1.1 - (incomingMap input).2.1,
        (incomingMap input).1.2 - (incomingMap input).2.2), (input.2 index).2))
    (((incoming.fst.fst.sub incoming.snd.fst).prodMk
      (incoming.fst.snd.sub incoming.snd.snd)).prodMk clock)

/-- The weight has the same through-index dependence as its residual row. -/
theorem scheduledRadialWeight_eq_of_agree_through
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (first second : ∀ index : Fin M.atomCount,
      CompressedOutput d (branchesAtIndex schedule hpath presentations selection index))
    (index : Fin M.atomCount) (agree : ∀ earlier, earlier ≤ index → first earlier = second earlier) :
    scheduledRadialWeight schedule hpath presentations selection bottom first index =
      scheduledRadialWeight schedule hpath presentations selection bottom second index := by
  have incoming := incoming_eq_of_blocks_agree_before schedule hpath presentations selection
    bottom first second index (fun earlier before => agree earlier before.le)
  unfold scheduledRadialWeight
  rw [incoming, agree index le_rfl]

/-- Reindex the SAME full radial Jacobian product exactly once. An O atom
with two consumed branches still contributes one factor, and empty products
retain their usual value one. -/
theorem radialJacobianProduct_eq_prod_scheduledRadialWeight
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (blocks : ∀ index : Fin M.atomCount,
      CompressedOutput d (branchesAtIndex schedule hpath presentations selection index)) :
    definition73FixedBottomRadialJacobianProduct hpath presentations bottom
        (decodedOutputs schedule hpath presentations selection bottom
          ((scheduleMeasurableEquiv schedule hpath presentations selection d).symm blocks)) =
      ∏ index : Fin M.atomCount,
        scheduledRadialWeight schedule hpath presentations selection bottom blocks index := by
  unfold definition73FixedBottomRadialJacobianProduct
  rw [← schedule.atomAt.prod_comp]
  apply Finset.prod_congr rfl
  intro index _
  change definition73RadialFlux _ _
      (decodedOutputs schedule hpath presentations selection bottom
        ((scheduleMeasurableEquiv schedule hpath presentations selection d).symm blocks)
          (schedule.atomAt index)).2 = _
  rw [decodedOutputs_block_time]
  rfl

/-- Exact scheduled form of the ORIGINAL strict stratum, with no contact
radius condition and no discarded clock, atom or complementary coordinate. -/
theorem mem_strictStratum_iff_incomingTimes
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (blocks : ∀ index : Fin M.atomCount,
      CompressedOutput d (branchesAtIndex schedule hpath presentations selection index)) :
    (scheduleMeasurableEquiv schedule hpath presentations selection d).symm blocks ∈
        strictStratum schedule hpath presentations selection bottom ↔
      ∀ index : Fin M.atomCount,
        let incoming := scheduledIncoming schedule hpath presentations selection bottom
          ((scheduleMeasurableEquiv schedule hpath presentations selection d).symm blocks) index
        (blocks index).2 ∈ definition73IncomingTimes
          (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) := by
  constructor
  · intro strict index
    have step := strict (schedule.atomAt index)
    change (decodedOutputs schedule hpath presentations selection bottom
        ((scheduleMeasurableEquiv schedule hpath presentations selection d).symm blocks)
          (schedule.atomAt index)).2 ∈ _ at step
    rw [decodedOutputs_block_time] at step
    exact step
  · intro strict atom
    obtain ⟨index, rfl⟩ := schedule.atomAt.surjective atom
    change (decodedOutputs schedule hpath presentations selection bottom
      ((scheduleMeasurableEquiv schedule hpath presentations selection d).symm blocks)
        (schedule.atomAt index)).2 ∈ _
    rw [decodedOutputs_block_time]
    exact strict index

end

end Boltzmann.Molecule.ActualScheduledResidualRows
