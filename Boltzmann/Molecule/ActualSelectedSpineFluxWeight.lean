module

public import Boltzmann.Molecule.ActualSelectedFreeSpineAngular
public import Boltzmann.Molecule.ActualSelectedAngularFreeReadback

/-!
# Actual selected flux products along the current free spine

The weight is evaluated on the complete current original state. Selected
nodes contribute their actual incoming flux, then read the genuine free
output for the remaining product. Kept nodes only perform that same free
readback. No angular choices or assumed source identity define this weight.

The local selected identity uses the SAME incoming witness and a common
event on its actual free source. Kept identities hold on the corresponding
actual native fibers. Neither statement asserts arbitrary-state readback,
an unweighted angular marginal, or the final original-terminal B_N identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSelectedSpineFluxWeight

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualProfileCutTree ActualNativeFreeSpine ActualSelectedFreeSpineAngular
open ActualNativeKeptFreeReadback ActualSelectedAngularFreeReadback
open ActualNormalThreeAngularChart
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- A literal recursive product of actual current-state incoming fluxes.
Every descent uses the actual complete free output, including empty edges
and signed clocks. No selected edge choice appears in this definition. -/
def selectedFlux {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} {spine : FreeSpine tree} (mask : Mask spine)
    (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) : ℝ≥0∞ :=
  match mask with
  | .leaf _ _ => 1
  | .normalKeep deletion _ _ _ next =>
      selectedFlux next d epsilon
        (freeReader _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) d state)
  | .normalSelect deletion _ _ _ next =>
      definition73IncomingFlux epsilon
        (state.2 deletion.site.atom,
          (canonicalFamily deletion.sourceWellFormed deletion.site.atom).incomingPhasePair
            state.1) *
        selectedFlux next d epsilon
          (freeReader _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) d state)
  | .sameSideTwo deletion _ _ _ _ next =>
      selectedFlux next d epsilon
        (freeReader _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) d state)
  | .mixedTwo deletion _ _ _ _ _ _ _ _ _ next =>
      selectedFlux next d epsilon
        (freeReader _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) d state)

private theorem measurable_currentFlux (data : MoleculeData) (wf : data.WellFormed)
    (atom : data.incidence.Atom) (d : ℕ) (epsilon : ℝ) :
    Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      definition73IncomingFlux epsilon
        (state.2 atom, (canonicalFamily wf atom).incomingPhasePair state.1)) := by
  have measurableFlux : Measurable (definition73IncomingFlux (d := d) epsilon) := by
    unfold definition73IncomingFlux HardSphere.collisionCoefficient definition73ContactNormal
    fun_prop
  exact measurableFlux.comp
    (((measurable_pi_apply atom).comp measurable_snd).prodMk
      ((canonicalFamily wf atom).measurable_incomingPhasePair.comp measurable_fst))

/-- Joint measurability on the complete current state, without contact,
positivity, fullness or angular-source assumptions. -/
theorem measurable_selectedFlux {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} {spine : FreeSpine tree}
    (mask : Mask spine) (d : ℕ) (epsilon : ℝ) :
    Measurable (selectedFlux mask d epsilon) := by
  induction mask with
  | leaf _ _ => exact measurable_const
  | normalKeep deletion shape free rest next ih =>
      exact ih.comp (measurable_freeReader _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) d)
  | normalSelect deletion shape free rest next ih =>
      exact (measurable_currentFlux _ deletion.sourceWellFormed
        deletion.site.atom d epsilon).mul
        (ih.comp (measurable_freeReader _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) d))
  | sameSideTwo deletion shape sameSide free rest next ih =>
      exact ih.comp (measurable_freeReader _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) d)
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed
      free rest next ih =>
      exact ih.comp (measurable_freeReader _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) d)

section Steps

variable {source target : MoleculeData} (deletion : ODeletion source target)

local notation "S" => Finset.univ.erase deletion.site.atom
local notation "A" => MoleculeData.incidence
  (generalCutOutputData source deletion.sourceWellFormed S true)
variable (free : CutTree
    (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true)
    (generalCutOutputData_wellFormed source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true))
  (rest : FreeSpine free) (next : Mask rest)

section Normal

variable (shape : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
  Finset.univ Finset.univ)

include shape

/-- On one COMMON event of the actual free source, every angular variable
restores the genuine selected flux times the actual tail weight. The head
uses the SAME witness as the full source law; the tail uses free readback.
This is not a pointwise assertion for arbitrary free states. -/
theorem ae_selectedFlux_restore
    (choices : Choices (.normalSelect deletion shape free rest next))
    (orientations : Orientations (.normalSelect deletion shape free rest next))
    (witness : IncomingWitness (.normalSelect deletion shape free rest next)
      choices orientations)
    (scheduleA : (A).Definition73AtomLinearization)
    (pA : (A).Definition73AtomBranchPresentationFamily)
    (d : ℕ) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ state ∂scheduleA.definition73ScheduledRegularJointMeasure (d := d) pA epsilon,
      ∀ theta : AngularVariables d,
        selectedFlux (.normalSelect deletion shape free rest next) d epsilon
          (restore deletion choices.1 epsilon state theta) =
          flux deletion choices.1 state theta * selectedFlux next d epsilon state := by
  filter_upwards [ae_freeReader_restore deletion scheduleA pA epsilon] with state read
  intro theta
  have clock : (restore deletion choices.1 epsilon state theta).2 deletion.site.atom =
      theta.1 := by
    simp only [restore, Function.update_self]
  change definition73IncomingFlux epsilon
      ((restore deletion choices.1 epsilon state theta).2 deletion.site.atom,
        (canonicalFamily deletion.sourceWellFormed deletion.site.atom).incomingPhasePair
          (restore deletion choices.1 epsilon state theta).1) *
      selectedFlux next d epsilon
        (freeReader source deletion.sourceWellFormed S d
          (restore deletion choices.1 epsilon state theta)) = _
  rw [clock, incomingWitness_normalSelect_flux deletion shape free rest next
    choices orientations witness d he state theta, read choices.1 theta]

/-- The actual kept normal-three fiber changes no selected tail weight.
Its mass is neither asserted to be one nor divided out. -/
theorem ae_normalKeep_selectedFlux (full : source.IsFull) (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d A) :
    ∀ᵐ output ∂normalStepKernel deletion full shape d epsilon state,
      selectedFlux (.normalKeep deletion shape free rest next) d epsilon output =
        selectedFlux next d epsilon state := by
  filter_upwards [ae_normalStepKernel_freeReader deletion full d epsilon shape state]
    with output read
  change selectedFlux next d epsilon
    (freeReader source deletion.sourceWellFormed S d output) = _
  rw [read]

end Normal

section SameSide

variable (shape : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsTwo
  Finset.univ Finset.univ)
  (sameSide :
    (∀ edge : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.Edge,
      edge ∈ (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.fixedEndEdges ↔
      (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.IsBottomEnd edge) ∨
    (∀ edge : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.Edge,
      edge ∈ (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.fixedEndEdges ↔
      (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.IsTopEnd edge))

include shape sameSide

/-- Complete tail-weight retention on the actual same-side-two native fiber. -/
theorem ae_sameSideTwo_selectedFlux (full : source.IsFull) (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d A) :
    ∀ᵐ output ∂sameSideStepKernel deletion full shape sameSide d epsilon state,
      selectedFlux (.sameSideTwo deletion shape sameSide free rest next) d epsilon output =
        selectedFlux next d epsilon state := by
  filter_upwards [ae_sameSideStepKernel_freeReader
    deletion full d epsilon shape sameSide state] with output read
  change selectedFlux next d epsilon
    (freeReader source deletion.sourceWellFormed S d output) = _
  rw [read]

end SameSide

section Mixed

variable (shape : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsTwo
  Finset.univ Finset.univ)
  (upper lower : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.Port)
  (upperSide : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.portSide upper = .top)
  (lowerSide : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.portSide lower = .bottom)
  (upperFixed : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.edgeForm
    ((generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.portEdge upper) =
      .nonemptyEnd .fixed)
  (lowerFixed : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.edgeForm
    ((generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.portEdge lower) =
      .nonemptyEnd .fixed)

include shape upper lower upperSide lowerSide upperFixed lowerFixed

/-- Complete tail-weight retention on the actual mixed-two native fiber. -/
theorem ae_mixedTwo_selectedFlux (full : source.IsFull) (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d A) :
    ∀ᵐ output ∂mixedStepKernel deletion full shape upper lower upperSide lowerSide
        upperFixed lowerFixed d epsilon state,
      selectedFlux (.mixedTwo deletion shape upper lower upperSide lowerSide
        upperFixed lowerFixed free rest next) d epsilon output =
        selectedFlux next d epsilon state := by
  filter_upwards [ae_mixedStepKernel_freeReader deletion full d epsilon shape
    upper lower upperSide lowerSide upperFixed lowerFixed state] with output read
  change selectedFlux next d epsilon
    (freeReader source deletion.sourceWellFormed S d output) = _
  rw [read]

end Mixed
end Steps

end

end Boltzmann.Molecule.ActualSelectedSpineFluxWeight
