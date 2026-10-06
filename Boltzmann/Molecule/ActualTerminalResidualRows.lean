module

public import Boltzmann.Molecule.ActualTerminalResidualImage
public import Boltzmann.Molecule.ActualMaskCausalReadback
public import Boltzmann.Molecule.ActualMaskedLocalResidualTransport
public import Boltzmann.Molecule.Definition73FixedBottomFluxProducts

/-!
# Actual complete-tree scheduled residual rows

For the common original profile limit of Proposition 8.18, group the exact
treeConsumedMask complement in the original causal schedule. Each row uses
the SAME decoded incoming history and the existing local residual map.
No arbitrary mask, incoming pair or source-compatibility premise is added.

Every original bottom parameter, remaining ordered Bool coordinate, signed
clock and radial factor remains. A twice-consumed O atom still has its one
radial factor. C1956 supplies the original O provenance. This is the direct
tree application of the verified original-union row argument, not a new
unmasked local transport theory, global Delta law or profile limit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalResidualRows

open Classical MeasureTheory Set
open ActualProfileCutTree ActualTerminalSourceRecovery ActualTerminalScheduleCoordinates
open ActualTerminalResidualImage ActualMaskedLocalResidualTransport
open MaskedOverlapLocalDisintegration ConsumedBranchLocalCompression
open scoped ENNReal

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {d : ℕ}
variable (tree : CutTree data wf) (schedule : data.incidence.Definition73AtomLinearization)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)

local notation "mask" => treeBranchesAtIndex tree schedule presentations
local notation "chart" => scheduleMeasurableEquiv tree schedule presentations d

private theorem schedule_projectResidual_apply
    (residual : data.incidence.Atom → Definition73LocalPhaseTimeOutput d) (index : Fin data.incidence.atomCount) :
    chart (projectResidual tree presentations residual) index =
      compressOutput (mask index) (residual (schedule.atomAt index)) := by
  apply Prod.ext
  · funext branch
    rcases branch with ⟨branch, remaining⟩
    cases branch <;> rfl
  · rfl

private theorem decodedOutputs_chart_symm
    (bottom : Definition73BottomEndPhaseConfiguration d data.incidence)
    (blocks : ∀ index : Fin data.incidence.atomCount, CompressedOutput d (mask index)) :
    decodedOutputs tree schedule presentations bottom ((chart).symm blocks) =
      ActualMaskHistoryPacking.decodedOutputs schedule wf.linePathWellFormed presentations mask bottom blocks := by
  unfold decodedOutputs
  rw [MeasurableEquiv.apply_symm_apply]

/-- The actual incoming reader on the inverse ORIGINAL shared-history chart,
written directly on the SAME dependent scheduled complementary blocks. -/
def scheduledIncoming (bottom : Definition73BottomEndPhaseConfiguration d data.incidence)
    (blocks : ∀ index : Fin data.incidence.atomCount, CompressedOutput d (mask index))
    (index : Fin data.incidence.atomCount) : PhasePoint d × PhasePoint d :=
  ActualMaskCausalReadback.scheduledIncoming schedule wf.linePathWellFormed presentations mask bottom blocks index

/-- Joint measurability includes every original bottom parameter and every
scheduled remaining phase/time block; no independent incoming data appear. -/
theorem measurable_scheduledIncoming (index : Fin data.incidence.atomCount) :
    Measurable (fun input : Definition73BottomEndPhaseConfiguration d data.incidence ×
      (∀ index : Fin data.incidence.atomCount, CompressedOutput d (mask index)) =>
        scheduledIncoming tree schedule presentations input.1 input.2 index) := by
  exact ActualMaskCausalReadback.measurable_scheduledIncoming
    schedule wf.linePathWellFormed presentations mask index

/-- Only strictly EARLIER actual blocks determine this incoming pair.
Changing the current or later block needs no equality at that coordinate. -/
theorem scheduledIncoming_eq_of_agree_before
    (bottom : Definition73BottomEndPhaseConfiguration d data.incidence)
    (firstBlocks secondBlocks : ∀ index : Fin data.incidence.atomCount, CompressedOutput d (mask index))
    (index : Fin data.incidence.atomCount)
    (agree : ∀ earlier, earlier < index → firstBlocks earlier = secondBlocks earlier) :
    scheduledIncoming tree schedule presentations bottom firstBlocks index =
      scheduledIncoming tree schedule presentations bottom secondBlocks index := by
  exact ActualMaskCausalReadback.scheduledIncoming_eq_of_agree_before
    schedule wf.linePathWellFormed presentations mask bottom firstBlocks secondBlocks index agree

/-- The original reduced residual in the exact scheduled tree-complement
blocks. Only coordinate grouping changes; no source or law is replaced. -/
def scheduledReducedResidual (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d data.incidence)
    (blocks : ∀ index : Fin data.incidence.atomCount, CompressedOutput d (mask index)) :
    ∀ index : Fin data.incidence.atomCount, CompressedOutput d (mask index) :=
  chart (reducedResidual tree schedule presentations epsilon bottom
    ((chart).symm blocks))

/-- Every row is the original local masked residual at the genuine causal
incoming pair, including its literal radius-minus-epsilon scalar reader. -/
theorem scheduledReducedResidual_apply (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d data.incidence)
    (blocks : ∀ index : Fin data.incidence.atomCount, CompressedOutput d (mask index))
    (index : Fin data.incidence.atomCount) :
    scheduledReducedResidual tree schedule presentations epsilon bottom blocks index =
      localResidualCoordinates (mask index) (data.incidence.atomKind (schedule.atomAt index)) epsilon
        (scheduledIncoming tree schedule presentations bottom blocks index)
        (blocks index) := by
  unfold scheduledReducedResidual reducedResidual
  rw [schedule_projectResidual_apply, decodedOutputs_chart_symm]
  change compressOutput (mask index)
      (definition73PrintedRadiusResidualMeasurableEquiv epsilon
        (definition73PrintedPhaseRadiusCoordinates (data.incidence.atomKind (schedule.atomAt index)) epsilon
          (scheduledIncoming tree schedule presentations bottom blocks index)
          (ActualMaskHistoryPacking.decodedOutputs schedule wf.linePathWellFormed presentations mask bottom blocks
            (schedule.atomAt index)))) = _
  rw [ActualMaskCausalReadback.decodedOutputs_eq_decodeOutput]
  rfl

/-- Joint measurability of the entire scheduled residual, including rows
whose mask consumes both branches and leaves only the signed clock. -/
theorem measurable_scheduledReducedResidual (epsilon : ℝ) :
    Measurable (fun input : Definition73BottomEndPhaseConfiguration d data.incidence ×
      (∀ index : Fin data.incidence.atomCount, CompressedOutput d (mask index)) =>
        scheduledReducedResidual tree schedule presentations epsilon input.1 input.2) := by
  apply measurable_pi_lambda
  intro index
  have incoming := measurable_scheduledIncoming tree schedule presentations
    (d := d) index
  have row := (measurable_localResidualCoordinates (mask index)
    (data.incidence.atomKind (schedule.atomAt index)) epsilon).comp
      (incoming.prodMk ((measurable_pi_apply index).comp measurable_snd))
  simpa only [scheduledReducedResidual_apply, Function.comp_def] using row

/-- Genuine through-index row dependence. Later complete decoded outputs
may change; their equality is neither assumed nor inferred. -/
theorem scheduledReducedResidual_eq_of_agree_through (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d data.incidence)
    (firstBlocks secondBlocks : ∀ index : Fin data.incidence.atomCount, CompressedOutput d (mask index))
    (index : Fin data.incidence.atomCount)
    (agree : ∀ earlier, earlier ≤ index → firstBlocks earlier = secondBlocks earlier) :
    scheduledReducedResidual tree schedule presentations epsilon bottom firstBlocks index =
      scheduledReducedResidual tree schedule presentations epsilon bottom secondBlocks index := by
  have incoming := scheduledIncoming_eq_of_agree_before tree schedule presentations
    bottom firstBlocks secondBlocks index (fun earlier before => agree earlier before.le)
  rw [scheduledReducedResidual_apply, scheduledReducedResidual_apply, incoming, agree index le_rfl]

/-- One original radial factor, using the actual separation normal and
the supplied signed clock, not an epsilon-normal off-contact replacement. -/
def scheduledRadialWeight (bottom : Definition73BottomEndPhaseConfiguration d data.incidence)
    (blocks : ∀ index : Fin data.incidence.atomCount, CompressedOutput d (mask index))
    (index : Fin data.incidence.atomCount) : ℝ≥0∞ :=
  let incoming := scheduledIncoming tree schedule presentations bottom blocks index
  definition73RadialFlux (incoming.1.1 - incoming.2.1)
    (incoming.1.2 - incoming.2.2) (blocks index).2

/-- The actual radial factor is jointly measurable with no strictness,
diameter positivity or nonempty-carrier assumption. -/
theorem measurable_scheduledRadialWeight (index : Fin data.incidence.atomCount) :
    Measurable (fun input : Definition73BottomEndPhaseConfiguration d data.incidence ×
      (∀ index : Fin data.incidence.atomCount, CompressedOutput d (mask index)) =>
        scheduledRadialWeight tree schedule presentations input.1 input.2 index) := by
  have incoming := measurable_scheduledIncoming tree schedule presentations
    (d := d) index
  have clock : Measurable (fun input : Definition73BottomEndPhaseConfiguration d data.incidence ×
      (∀ position : Fin data.incidence.atomCount, CompressedOutput d (mask position)) =>
        (input.2 index).2) := ((measurable_pi_apply index).comp measurable_snd).snd
  have flux : Measurable (fun input : (Velocity d × Velocity d) × ℝ =>
      definition73RadialFlux input.1.1 input.1.2 input.2) := by
    unfold definition73RadialFlux
    fun_prop
  let incomingMap := fun input : Definition73BottomEndPhaseConfiguration d data.incidence ×
      (∀ position : Fin data.incidence.atomCount, CompressedOutput d (mask position)) =>
    scheduledIncoming tree schedule presentations input.1 input.2 index
  exact flux.comp
    (g := fun input : (Velocity d × Velocity d) × ℝ =>
      definition73RadialFlux input.1.1 input.1.2 input.2)
    (f := fun input : Definition73BottomEndPhaseConfiguration d data.incidence ×
      (∀ position : Fin data.incidence.atomCount, CompressedOutput d (mask position)) =>
        (((incomingMap input).1.1 - (incomingMap input).2.1,
          (incomingMap input).1.2 - (incomingMap input).2.2), (input.2 index).2))
    (((incoming.fst.fst.sub incoming.snd.fst).prodMk
      (incoming.fst.snd.sub incoming.snd.snd)).prodMk clock)

/-- Through-index agreement determines the original radial weight as
well as the local residual row. -/
theorem scheduledRadialWeight_eq_of_agree_through
    (bottom : Definition73BottomEndPhaseConfiguration d data.incidence)
    (firstBlocks secondBlocks : ∀ index : Fin data.incidence.atomCount, CompressedOutput d (mask index))
    (index : Fin data.incidence.atomCount)
    (agree : ∀ earlier, earlier ≤ index → firstBlocks earlier = secondBlocks earlier) :
    scheduledRadialWeight tree schedule presentations bottom firstBlocks index =
      scheduledRadialWeight tree schedule presentations bottom secondBlocks index := by
  have incoming := scheduledIncoming_eq_of_agree_before tree schedule presentations
    bottom firstBlocks secondBlocks index (fun earlier before => agree earlier before.le)
  unfold scheduledRadialWeight
  rw [incoming, agree index le_rfl]

/-- Exactly one original radial factor per original atom, merely
reindexed. Empty atom products remain one; no factor is removed by a mask. -/
theorem radialJacobianProduct_eq_prod_scheduledRadialWeight
    (bottom : Definition73BottomEndPhaseConfiguration d data.incidence)
    (blocks : ∀ index : Fin data.incidence.atomCount, CompressedOutput d (mask index)) :
    definition73FixedBottomRadialJacobianProduct wf.linePathWellFormed presentations bottom
        (decodedOutputs tree schedule presentations bottom ((chart).symm blocks)) =
      ∏ index : Fin data.incidence.atomCount,
        scheduledRadialWeight tree schedule presentations bottom blocks index := by
  unfold definition73FixedBottomRadialJacobianProduct
  rw [← schedule.atomAt.prod_comp]
  apply Finset.prod_congr rfl
  intro index _
  rw [decodedOutputs_chart_symm]
  change definition73RadialFlux _ _
      (ActualMaskHistoryPacking.decodedOutputs schedule wf.linePathWellFormed presentations mask bottom blocks
        (schedule.atomAt index)).2 = _
  rw [ActualMaskHistoryPacking.decodedOutputs_time]
  rfl

/-- The original full strict incoming domain is precisely the conjunction
of original incoming signed-clock conditions on these actual blocks. -/
theorem mem_strictStratum_iff_incomingTimes
    (bottom : Definition73BottomEndPhaseConfiguration d data.incidence)
    (blocks : ∀ index : Fin data.incidence.atomCount, CompressedOutput d (mask index)) :
    (chart).symm blocks ∈ strictStratum tree schedule presentations bottom ↔
      ∀ index : Fin data.incidence.atomCount,
        let incoming := scheduledIncoming tree schedule presentations bottom blocks index
        (blocks index).2 ∈ definition73IncomingTimes
          (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) := by
  constructor
  · intro strict index
    have step := strict (schedule.atomAt index)
    change (decodedOutputs tree schedule presentations bottom ((chart).symm blocks)
      (schedule.atomAt index)).2 ∈ _ at step
    rw [decodedOutputs_chart_symm] at step
    rw [ActualMaskHistoryPacking.decodedOutputs_time] at step
    exact step
  · intro strict atom
    obtain ⟨index, rfl⟩ := schedule.atomAt.surjective atom
    change (decodedOutputs tree schedule presentations bottom ((chart).symm blocks)
      (schedule.atomAt index)).2 ∈ _
    rw [decodedOutputs_chart_symm]
    rw [ActualMaskHistoryPacking.decodedOutputs_time]
    exact strict index

end

end Boltzmann.Molecule.ActualTerminalResidualRows
