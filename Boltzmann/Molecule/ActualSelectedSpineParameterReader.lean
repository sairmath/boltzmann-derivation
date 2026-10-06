module

public import Boltzmann.Molecule.ActualSelectedFreeSpineAngular
public import Boltzmann.Molecule.ActualNativeKeptFreeReadback

/-!
# Actual selected time and partner-velocity readers

The parameter tuple follows the SAME nested O Mask as its angular carrier.
It contains time and partner velocity at selected nodes, but no normal:
the O copy equation requires no scattering-normal choice. Kept nodes only
descend through their actual complete free reader.

The selected-head identity is pointwise from the existing IncomingWitness,
including its ordered-or-swapped branch. The tail remains the reader of
the actual free output of restoration. No unsupported arbitrary-state
tail readback or finite weighted support assertion is made here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSelectedSpineParameterReader

open Classical MeasureTheory
open ActualProfileCutTree ActualNativeFreeSpine ActualSelectedFreeSpineAngular
open ActualNativeKeptFreeReadback ActualNormalThreeAngularChart
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents

noncomputable section

/-- One literal time/partner pair per selected node, in the Mask's nested
order. No finite enumeration or cardinality-chosen names are introduced. -/
@[reducible] def Parameters {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} {spine : FreeSpine tree} (mask : Mask spine) (d : ℕ) : Type :=
  match mask with
  | .leaf _ _ => PUnit
  | .normalKeep _ _ _ _ next => Parameters next d
  | .normalSelect _ _ _ _ next => (ℝ × Velocity d) × Parameters next d
  | .sameSideTwo _ _ _ _ _ next => Parameters next d
  | .mixedTwo _ _ _ _ _ _ _ _ _ _ next => Parameters next d

@[reducible] private def parameterSpace {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} {spine : FreeSpine tree} (mask : Mask spine) (d : ℕ) :
    MeasurableSpace (Parameters mask d) :=
  match mask with
  | .leaf _ _ => inferInstanceAs (MeasurableSpace PUnit)
  | .normalKeep _ _ _ _ next => parameterSpace next d
  | .normalSelect _ _ _ _ next =>
      MeasurableSpace.prod (inferInstanceAs (MeasurableSpace (ℝ × Velocity d)))
        (parameterSpace next d)
  | .sameSideTwo _ _ _ _ _ next => parameterSpace next d
  | .mixedTwo _ _ _ _ _ _ _ _ _ _ next => parameterSpace next d

@[reducible] instance measurableSpaceParameters
    {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} {spine : FreeSpine tree} (mask : Mask spine) (d : ℕ) :
    MeasurableSpace (Parameters mask d) := parameterSpace mask d

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
  {spine : FreeSpine tree}

/-- The literal diagonal is measurable, including the zero-selection
carrier. This allows the eventual joint equality event to be used as a
measurable test without imposing a new support premise. -/
instance measurableEqParameters (mask : Mask spine) (d : ℕ) :
    MeasurableEq (Parameters mask d) := by
  induction mask with
  | leaf _ _ => change MeasurableEq PUnit; infer_instance
  | normalKeep _ _ _ _ next ih => exact ih
  | normalSelect _ _ _ _ next ih =>
      letI : MeasurableEq (Parameters next d) := ih
      change MeasurableEq ((ℝ × Velocity d) × Parameters next d)
      constructor
      have head := measurableSet_eq_fun
        (measurable_fst.fst : Measurable (fun point :
          ((ℝ × Velocity d) × Parameters next d) ×
            ((ℝ × Velocity d) × Parameters next d) => point.1.1))
        measurable_snd.fst
      have tail := measurableSet_eq_fun
        (measurable_fst.snd : Measurable (fun point :
          ((ℝ × Velocity d) × Parameters next d) ×
            ((ℝ × Velocity d) × Parameters next d) => point.1.2))
        measurable_snd.snd
      simpa only [Set.diagonal, Prod.ext_iff, Set.ofPred_and] using head.inter tail
  | sameSideTwo _ _ _ _ _ next ih => exact ih
  | mixedTwo _ _ _ _ _ _ _ _ _ _ next ih => exact ih

/-- Forget only the collision normals, retaining the exact independent
selected times and partner velocities in their existing nested order. -/
def parameterProjection {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} {spine : FreeSpine tree} (mask : Mask spine) (d : ℕ)
    (theta : Angles mask d) : Parameters mask d :=
  match mask with
  | .leaf _ _ => PUnit.unit
  | .normalKeep _ _ _ _ next => parameterProjection next d theta
  | .normalSelect _ _ _ _ next =>
      ((theta.1.1, theta.1.2.2), parameterProjection next d theta.2)
  | .sameSideTwo _ _ _ _ _ next => parameterProjection next d theta
  | .mixedTwo _ _ _ _ _ _ _ _ _ _ next => parameterProjection next d theta

theorem measurable_parameterProjection (mask : Mask spine) (d : ℕ) :
    Measurable (parameterProjection mask d) := by
  induction mask with
  | leaf _ _ => exact measurable_const
  | normalKeep _ _ _ _ next ih => exact ih
  | normalSelect _ _ _ _ next ih =>
      exact (measurable_fst.fst.prodMk measurable_fst.snd.snd).prodMk
        (ih.comp measurable_snd)
  | sameSideTwo _ _ _ _ _ next ih => exact ih
  | mixedTwo _ _ _ _ _ _ _ _ _ _ next ih => exact ih

/-- The source clock and the actual incoming PARTNER slot. A swapped
witness places the partner first; an unswapped witness places it second.
This is not the old-edge anchor slot. -/
def headParameterReader (data : MoleculeData) (wf : data.WellFormed)
    (atom : data.incidence.Atom) (swapped : Bool) (d : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) : ℝ × Velocity d :=
  let incoming := (canonicalFamily wf atom).incomingPhasePair state.1
  (state.2 atom, (if swapped then incoming.1 else incoming.2).2)

theorem measurable_headParameterReader (data : MoleculeData) (wf : data.WellFormed)
    (atom : data.incidence.Atom) (swapped : Bool) (d : ℕ) :
    Measurable (headParameterReader data wf atom swapped d) := by
  have clock : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      state.2 atom) := (measurable_pi_apply atom).comp measurable_snd
  have incoming : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      (canonicalFamily wf atom).incomingPhasePair state.1) :=
    (canonicalFamily wf atom).measurable_incomingPhasePair.comp measurable_fst
  cases swapped with
  | false => exact clock.prodMk incoming.snd.snd
  | true => exact clock.prodMk incoming.fst.snd

/-- Read the complete selected parameter tuple from the actual original
state. Every descent is the literal cut free reader; the definition needs
no epsilon, old-edge choice, source law, fullness or compatibility input. -/
def parameterReader {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} {spine : FreeSpine tree} (mask : Mask spine)
    (orientations : Orientations mask) (d : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) : Parameters mask d :=
  match mask with
  | .leaf _ _ => PUnit.unit
  | .normalKeep deletion _ _ _ next =>
      parameterReader next orientations d (freeReader _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) d state)
  | .normalSelect deletion _ _ _ next =>
      (headParameterReader _ deletion.sourceWellFormed deletion.site.atom orientations.1 d state,
        parameterReader next orientations.2 d (freeReader _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) d state))
  | .sameSideTwo deletion _ _ _ _ next =>
      parameterReader next orientations d (freeReader _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) d state)
  | .mixedTwo deletion _ _ _ _ _ _ _ _ _ next =>
      parameterReader next orientations d (freeReader _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) d state)

theorem measurable_parameterReader (mask : Mask spine) (d : ℕ) :
    ∀ orientations : Orientations mask, Measurable (parameterReader mask orientations d) := by
  induction mask with
  | leaf _ _ => intro orientations; exact measurable_const
  | normalKeep deletion shape free rest next ih =>
      intro orientations
      exact (ih orientations).comp (measurable_freeReader _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) d)
  | normalSelect deletion shape free rest next ih =>
      intro orientations
      exact (measurable_headParameterReader _ deletion.sourceWellFormed
        deletion.site.atom orientations.1 d).prodMk
        ((ih orientations.2).comp (measurable_freeReader _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) d))
  | sameSideTwo deletion shape sameSide free rest next ih =>
      intro orientations
      exact (ih orientations).comp (measurable_freeReader _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) d)
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed
      free rest next ih =>
      intro orientations
      exact (ih orientations).comp (measurable_freeReader _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) d)

/-- Measurability only: no assertion that this event has full mass under
an unweighted product, a fixed-theta fiber, or a finite weighted trace. -/
theorem measurableSet_parameterGraph (mask : Mask spine)
    (orientations : Orientations mask) (d : ℕ) :
    MeasurableSet {point : Angles mask d ×
      Definition73AllEdgeRealAssociatedVariables d data.incidence |
      parameterReader mask orientations d point.2 = parameterProjection mask d point.1} :=
  measurableSet_eq_fun
    ((measurable_parameterReader mask d orientations).comp measurable_snd)
    ((measurable_parameterProjection mask d).comp measurable_fst)

section SelectedHead

variable {source target : MoleculeData} (deletion : ODeletion source target)
  (shape : (generalCutOutputData source deletion.sourceWellFormed
    (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
  (free : CutTree
    (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true)
    (generalCutOutputData_wellFormed source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true))
  (rest : FreeSpine free) (next : Mask rest)

local notation "A" => MoleculeData.incidence
  (generalCutOutputData source deletion.sourceWellFormed
    (Finset.univ.erase deletion.site.atom) true)

/-- The existing SAME incoming witness identifies the actual chosen
partner slot, while restoration updates the exact original site clock.
This head-coordinate identity is pointwise, even without positive radius
or dimension; it makes no pointwise claim about the tail free reader. -/
theorem headParameterReader_restore
    (choices : Choices (.normalSelect deletion shape free rest next))
    (orientations : Orientations (.normalSelect deletion shape free rest next))
    (witness : IncomingWitness (.normalSelect deletion shape free rest next)
      choices orientations)
    (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d A) (theta : AngularVariables d) :
    headParameterReader source deletion.sourceWellFormed deletion.site.atom orientations.1 d
      (restore deletion choices.1 epsilon state theta) = (theta.1, theta.2.2) := by
  let phase : PhasePoint d :=
    ((state.1 choices.1).1 + theta.1 • ((state.1 choices.1).2 - theta.2.2) -
      epsilon • (theta.2.1 : Velocity d), theta.2.2)
  have incoming := witness.1 d epsilon state theta
  change (canonicalFamily deletion.sourceWellFormed deletion.site.atom).incomingPhasePair
      (restore deletion choices.1 epsilon state theta).1 =
      (if orientations.1 then (phase, state.1 choices.1) else (state.1 choices.1, phase)) at incoming
  apply Prod.ext
  · simp only [headParameterReader, restore, Function.update_self]
  · change (if orientations.1 then
        ((canonicalFamily deletion.sourceWellFormed deletion.site.atom).incomingPhasePair
          (restore deletion choices.1 epsilon state theta).1).1 else
        ((canonicalFamily deletion.sourceWellFormed deletion.site.atom).incomingPhasePair
          (restore deletion choices.1 epsilon state theta).1).2).2 = theta.2.2
    rw [incoming]
    cases orientations.1 <;> simp [phase]

/-- Exact one-step parameter recursion. Only the head is replaced by its
angular value; the tail explicitly keeps the actual free reader of the
complete restored original state until a genuine support theorem applies. -/
theorem parameterReader_normalSelect_restore
    (choices : Choices (.normalSelect deletion shape free rest next))
    (orientations : Orientations (.normalSelect deletion shape free rest next))
    (witness : IncomingWitness (.normalSelect deletion shape free rest next)
      choices orientations)
    (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d A) (theta : AngularVariables d) :
    parameterReader (.normalSelect deletion shape free rest next) orientations d
      (restore deletion choices.1 epsilon state theta) =
      ((theta.1, theta.2.2), parameterReader next orientations.2 d
        (freeReader source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) d
          (restore deletion choices.1 epsilon state theta))) := by
  change (headParameterReader source deletion.sourceWellFormed deletion.site.atom orientations.1 d
      (restore deletion choices.1 epsilon state theta), _) = _
  rw [headParameterReader_restore deletion shape free rest next choices orientations witness
    d epsilon state theta]

end SelectedHead

end

end Boltzmann.Molecule.ActualSelectedSpineParameterReader
