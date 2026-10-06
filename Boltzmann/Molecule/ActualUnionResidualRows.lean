module

public import Boltzmann.Molecule.ActualUnionResidualImage
public import Boltzmann.Molecule.ActualMaskCausalReadback
public import Boltzmann.Molecule.ActualMaskedLocalResidualTransport
public import Boltzmann.Molecule.Definition73FixedBottomFluxProducts

/-!
# Actual union-mask scheduled residual rows and radial factors


Locked source: Definition 7.3 / Proposition 7.5, printed pp.64--67,
and Definition 8.12 / Proposition 8.14 / Remark 8.15, pp.71--74.
The two selections name ORIGINAL atoms; their original atom/Bool masks
are united, rather than taking the consumed mask of their atom union.

The actual reduced residual is grouped by its existing scalar-one schedule
chart. Each row is the original masked local residual at the genuine
incoming pair from the SAME decoded earlier history. Only blocks through
the index determine a row or its radial factor. No independent incoming,
causality, diagonal, compatibility or local-map hypothesis is supplied.

The complete original radial Jacobian product is reindexed exactly once,
and the original strict incoming stratum is precisely the conjunction of
the original incoming signed-clock conditions. All bottom parameters,
fixed/empty ends, remaining Bool coordinates and signed clocks remain.
Dimensions and epsilon are unrestricted. A two-consumed-branch O atom
still has its one scalar and one radial factor. Empty products remain one.
No printed off-contact flux identification, step/global measure induction,
source disintegration, radial transport or profile limit is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualUnionResidualRows

open Classical MeasureTheory Set
open ActualUnionSourcePrefixRecovery UnionScheduleCoordinates
open ActualUnionResidualImage ActualMaskedLocalResidualTransport
open MaskedOverlapLocalDisintegration ConsumedBranchLocalCompression
open scoped ENNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily) (first second : Finset M.Atom)

local notation "mask" => unionBranchesAtIndex schedule hpath presentations first second
local notation "chart" => scheduleMeasurableEquiv schedule hpath presentations first second d

private theorem schedule_projectResidual_apply
    (residual : M.Atom → Definition73LocalPhaseTimeOutput d) (index : Fin M.atomCount) :
    chart (projectResidual hpath presentations first second residual) index =
      compressOutput (mask index) (residual (schedule.atomAt index)) := by
  apply Prod.ext
  · funext branch
    rcases branch with ⟨branch, remaining⟩
    cases branch <;> rfl
  · rfl

private theorem decodedOutputs_chart_symm
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (blocks : ∀ index : Fin M.atomCount, CompressedOutput d (mask index)) :
    decodedOutputs schedule hpath presentations first second bottom ((chart).symm blocks) =
      ActualMaskHistoryPacking.decodedOutputs schedule hpath presentations mask bottom blocks := by
  unfold decodedOutputs
  rw [MeasurableEquiv.apply_symm_apply]

/-- The actual incoming reader on the inverse ORIGINAL shared-history chart,
written directly on the SAME dependent scheduled complementary blocks. -/
def scheduledIncoming (bottom : Definition73BottomEndPhaseConfiguration d M)
    (blocks : ∀ index : Fin M.atomCount, CompressedOutput d (mask index))
    (index : Fin M.atomCount) : PhasePoint d × PhasePoint d :=
  ActualMaskCausalReadback.scheduledIncoming schedule hpath presentations mask bottom blocks index

/-- Joint measurability includes every original bottom parameter and every
scheduled remaining phase/time block; no independent incoming data appear. -/
theorem measurable_scheduledIncoming (index : Fin M.atomCount) :
    Measurable (fun input : Definition73BottomEndPhaseConfiguration d M ×
      (∀ index : Fin M.atomCount, CompressedOutput d (mask index)) =>
        scheduledIncoming schedule hpath presentations first second input.1 input.2 index) := by
  exact ActualMaskCausalReadback.measurable_scheduledIncoming
    schedule hpath presentations mask index

/-- Only strictly EARLIER actual blocks determine this incoming pair.
Changing the current or later block needs no equality at that coordinate. -/
theorem scheduledIncoming_eq_of_agree_before
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (firstBlocks secondBlocks : ∀ index : Fin M.atomCount, CompressedOutput d (mask index))
    (index : Fin M.atomCount)
    (agree : ∀ earlier, earlier < index → firstBlocks earlier = secondBlocks earlier) :
    scheduledIncoming schedule hpath presentations first second bottom firstBlocks index =
      scheduledIncoming schedule hpath presentations first second bottom secondBlocks index := by
  exact ActualMaskCausalReadback.scheduledIncoming_eq_of_agree_before
    schedule hpath presentations mask bottom firstBlocks secondBlocks index agree

/-- The original reduced residual in the exact scheduled union-complement
blocks. Only coordinate grouping changes; no source or law is replaced. -/
def scheduledReducedResidual (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (blocks : ∀ index : Fin M.atomCount, CompressedOutput d (mask index)) :
    ∀ index : Fin M.atomCount, CompressedOutput d (mask index) :=
  chart (reducedResidual schedule hpath presentations first second epsilon bottom
    ((chart).symm blocks))

/-- Every row is the original local masked residual at the genuine causal
incoming pair, including its literal radius-minus-epsilon scalar reader. -/
theorem scheduledReducedResidual_apply (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (blocks : ∀ index : Fin M.atomCount, CompressedOutput d (mask index))
    (index : Fin M.atomCount) :
    scheduledReducedResidual schedule hpath presentations first second epsilon bottom blocks index =
      localResidualCoordinates (mask index) (M.atomKind (schedule.atomAt index)) epsilon
        (scheduledIncoming schedule hpath presentations first second bottom blocks index)
        (blocks index) := by
  unfold scheduledReducedResidual reducedResidual
  rw [schedule_projectResidual_apply, decodedOutputs_chart_symm]
  change compressOutput (mask index)
      (definition73PrintedRadiusResidualMeasurableEquiv epsilon
        (definition73PrintedPhaseRadiusCoordinates (M.atomKind (schedule.atomAt index)) epsilon
          (scheduledIncoming schedule hpath presentations first second bottom blocks index)
          (ActualMaskHistoryPacking.decodedOutputs schedule hpath presentations mask bottom blocks
            (schedule.atomAt index)))) = _
  rw [ActualMaskCausalReadback.decodedOutputs_eq_decodeOutput]
  rfl

/-- Joint measurability of the entire scheduled residual, including rows
whose mask consumes both branches and leaves only the signed clock. -/
theorem measurable_scheduledReducedResidual (epsilon : ℝ) :
    Measurable (fun input : Definition73BottomEndPhaseConfiguration d M ×
      (∀ index : Fin M.atomCount, CompressedOutput d (mask index)) =>
        scheduledReducedResidual schedule hpath presentations first second epsilon input.1 input.2) := by
  apply measurable_pi_lambda
  intro index
  have incoming := measurable_scheduledIncoming schedule hpath presentations first second
    (d := d) index
  have row := (measurable_localResidualCoordinates (mask index)
    (M.atomKind (schedule.atomAt index)) epsilon).comp
      (incoming.prodMk ((measurable_pi_apply index).comp measurable_snd))
  simpa only [scheduledReducedResidual_apply, Function.comp_def] using row

/-- Genuine through-index row dependence. Later complete decoded outputs
may change; their equality is neither assumed nor inferred. -/
theorem scheduledReducedResidual_eq_of_agree_through (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (firstBlocks secondBlocks : ∀ index : Fin M.atomCount, CompressedOutput d (mask index))
    (index : Fin M.atomCount)
    (agree : ∀ earlier, earlier ≤ index → firstBlocks earlier = secondBlocks earlier) :
    scheduledReducedResidual schedule hpath presentations first second epsilon bottom firstBlocks index =
      scheduledReducedResidual schedule hpath presentations first second epsilon bottom secondBlocks index := by
  have incoming := scheduledIncoming_eq_of_agree_before schedule hpath presentations first second
    bottom firstBlocks secondBlocks index (fun earlier before => agree earlier before.le)
  rw [scheduledReducedResidual_apply, scheduledReducedResidual_apply, incoming, agree index le_rfl]

/-- One original radial factor, using the actual separation normal and
the supplied signed clock, not an epsilon-normal off-contact replacement. -/
def scheduledRadialWeight (bottom : Definition73BottomEndPhaseConfiguration d M)
    (blocks : ∀ index : Fin M.atomCount, CompressedOutput d (mask index))
    (index : Fin M.atomCount) : ℝ≥0∞ :=
  let incoming := scheduledIncoming schedule hpath presentations first second bottom blocks index
  definition73RadialFlux (incoming.1.1 - incoming.2.1)
    (incoming.1.2 - incoming.2.2) (blocks index).2

/-- The actual radial factor is jointly measurable with no strictness,
diameter positivity or nonempty-carrier assumption. -/
theorem measurable_scheduledRadialWeight (index : Fin M.atomCount) :
    Measurable (fun input : Definition73BottomEndPhaseConfiguration d M ×
      (∀ index : Fin M.atomCount, CompressedOutput d (mask index)) =>
        scheduledRadialWeight schedule hpath presentations first second input.1 input.2 index) := by
  have incoming := measurable_scheduledIncoming schedule hpath presentations first second
    (d := d) index
  have clock : Measurable (fun input : Definition73BottomEndPhaseConfiguration d M ×
      (∀ position : Fin M.atomCount, CompressedOutput d (mask position)) =>
        (input.2 index).2) := ((measurable_pi_apply index).comp measurable_snd).snd
  have flux : Measurable (fun input : (Velocity d × Velocity d) × ℝ =>
      definition73RadialFlux input.1.1 input.1.2 input.2) := by
    unfold definition73RadialFlux
    fun_prop
  let incomingMap := fun input : Definition73BottomEndPhaseConfiguration d M ×
      (∀ position : Fin M.atomCount, CompressedOutput d (mask position)) =>
    scheduledIncoming schedule hpath presentations first second input.1 input.2 index
  exact flux.comp
    (g := fun input : (Velocity d × Velocity d) × ℝ =>
      definition73RadialFlux input.1.1 input.1.2 input.2)
    (f := fun input : Definition73BottomEndPhaseConfiguration d M ×
      (∀ position : Fin M.atomCount, CompressedOutput d (mask position)) =>
        (((incomingMap input).1.1 - (incomingMap input).2.1,
          (incomingMap input).1.2 - (incomingMap input).2.2), (input.2 index).2))
    (((incoming.fst.fst.sub incoming.snd.fst).prodMk
      (incoming.fst.snd.sub incoming.snd.snd)).prodMk clock)

/-- Through-index agreement determines the original radial weight as
well as the local residual row. -/
theorem scheduledRadialWeight_eq_of_agree_through
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (firstBlocks secondBlocks : ∀ index : Fin M.atomCount, CompressedOutput d (mask index))
    (index : Fin M.atomCount)
    (agree : ∀ earlier, earlier ≤ index → firstBlocks earlier = secondBlocks earlier) :
    scheduledRadialWeight schedule hpath presentations first second bottom firstBlocks index =
      scheduledRadialWeight schedule hpath presentations first second bottom secondBlocks index := by
  have incoming := scheduledIncoming_eq_of_agree_before schedule hpath presentations first second
    bottom firstBlocks secondBlocks index (fun earlier before => agree earlier before.le)
  unfold scheduledRadialWeight
  rw [incoming, agree index le_rfl]

/-- Exactly one original radial factor per original atom, merely
reindexed. Empty atom products remain one; no factor is removed by a mask. -/
theorem radialJacobianProduct_eq_prod_scheduledRadialWeight
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (blocks : ∀ index : Fin M.atomCount, CompressedOutput d (mask index)) :
    definition73FixedBottomRadialJacobianProduct hpath presentations bottom
        (decodedOutputs schedule hpath presentations first second bottom ((chart).symm blocks)) =
      ∏ index : Fin M.atomCount,
        scheduledRadialWeight schedule hpath presentations first second bottom blocks index := by
  unfold definition73FixedBottomRadialJacobianProduct
  rw [← schedule.atomAt.prod_comp]
  apply Finset.prod_congr rfl
  intro index _
  rw [decodedOutputs_chart_symm]
  change definition73RadialFlux _ _
      (ActualMaskHistoryPacking.decodedOutputs schedule hpath presentations mask bottom blocks
        (schedule.atomAt index)).2 = _
  rw [ActualMaskHistoryPacking.decodedOutputs_time]
  rfl

/-- The original full strict incoming domain is precisely the conjunction
of original incoming signed-clock conditions on these actual blocks. -/
theorem mem_strictStratum_iff_incomingTimes
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (blocks : ∀ index : Fin M.atomCount, CompressedOutput d (mask index)) :
    (chart).symm blocks ∈ strictStratum schedule hpath presentations first second bottom ↔
      ∀ index : Fin M.atomCount,
        let incoming := scheduledIncoming schedule hpath presentations first second bottom blocks index
        (blocks index).2 ∈ definition73IncomingTimes
          (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) := by
  constructor
  · intro strict index
    have step := strict (schedule.atomAt index)
    change (decodedOutputs schedule hpath presentations first second bottom ((chart).symm blocks)
      (schedule.atomAt index)).2 ∈ _ at step
    rw [decodedOutputs_chart_symm] at step
    rw [ActualMaskHistoryPacking.decodedOutputs_time] at step
    exact step
  · intro strict atom
    obtain ⟨index, rfl⟩ := schedule.atomAt.surjective atom
    change (decodedOutputs schedule hpath presentations first second bottom ((chart).symm blocks)
      (schedule.atomAt index)).2 ∈ _
    rw [decodedOutputs_chart_symm]
    rw [ActualMaskHistoryPacking.decodedOutputs_time]
    exact strict index

end

end Boltzmann.Molecule.ActualUnionResidualRows
