module

public import Boltzmann.Molecule.Section14OriginalTreeAngularRealization

/-!
# Section 14: the complete joint continuation of an actual angular step

The exact current ordered pair and signed clock restore the full current
top and append to the entire earlier history. Original freshness shows
that this same continuation works for every earlier active free tuple.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

open Classical MeasureTheory BackwardPrefixSuccessor
open scoped ENNReal

noncomputable section

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)
  (allDescendants : M.data.incidence.descendantsOf
    (M.section14RootAtom uniqueRoot connected hasAtom) = Finset.univ)
  (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
  (schedule : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomLinearization)
  (presentations : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)

variable {d : ℕ}

local notation "B" => (M.section14RootBoundary uniqueRoot connected hasAtom)
local notation "Lines" => Definition73LinePhaseConfiguration d M.data.incidence
local notation "Parameters" => ℝ × (HardSphere.CollisionNormal d × Velocity d)

/-- Reconstruct the entire current joint input from the previous full top
and history, using the SAME actual ordered pair and signed clock. -/
def section14OriginalTreeAngularContinue (index : Fin M.data.incidence.atomCount) (epsilon : ℝ)
    (base : Lines) (parameters : Parameters)
    (previous : Lines × Definition73GrowingHistoryPrefix d (B).data.incidence index.val) :
    Lines × Definition73GrowingHistoryPrefix d (B).data.incidence (index.val + 1) :=
  let owners := actualBottomOwnerPair schedule presentations index
  let draw := M.section14OriginalTreeAngularDraw uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations index epsilon base parameters
  let recorded := actualTopOutputPair schedule presentations index (Function.update base
    (M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule index) draw.1)
  (Function.update (Function.update previous.1 owners.1 recorded.1) owners.2 recorded.2,
    definition73GrowingHistoryAppend index.val (previous.2, (recorded, draw.2.1.1)))

/-- Joint measurability in the angular triple and complete preceding joint
state supplies all parameter-dependent continuation tests internally. -/
theorem measurable_section14OriginalTreeAngularContinue
    (index : Fin M.data.incidence.atomCount) (epsilon : ℝ) (base : Lines) :
    Measurable (fun input : Parameters × (Lines × Definition73GrowingHistoryPrefix d (B).data.incidence index.val) =>
      M.section14OriginalTreeAngularContinue uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
        index epsilon base input.1 input.2) := by
  let X := Parameters × (Lines × Definition73GrowingHistoryPrefix d (B).data.incidence index.val)
  let owners := actualBottomOwnerPair schedule presentations index
  let draw := fun input : X => M.section14OriginalTreeAngularDraw uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations index epsilon base input.1
  have hdraw : Measurable draw :=
    (M.measurable_section14OriginalTreeAngularDraw uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations index epsilon).comp
      (f := fun input : X => (base, input.1)) (measurable_const.prodMk measurable_fst)
  let current := fun input : X => Function.update base
    (M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule index) (draw input).1
  have hcurrent : Measurable current := by dsimp only [current]; fun_prop
  let recorded := fun input : X => actualTopOutputPair schedule presentations index (current input)
  have hrecorded : Measurable recorded := (measurable_actualTopOutputPair schedule presentations index).comp
    (f := current) hcurrent
  have restored : Measurable (fun input : X =>
      Function.update (Function.update input.2.1 owners.1 (recorded input).1) owners.2 (recorded input).2) := by fun_prop
  have history : Measurable (fun input : X => definition73GrowingHistoryAppend index.val
      (input.2.2, (recorded input, (draw input).2.1.1))) :=
    (measurable_definition73GrowingHistoryAppend (M := (B).data.incidence) index.val).comp
      (f := fun input : X => (input.2.2, (recorded input, (draw input).2.1.1)))
      (measurable_snd.snd.prodMk (hrecorded.prodMk hdraw.snd.fst.fst))
  exact restored.prodMk history

/-- The entire actual draw is independent of the earlier active free
inputs, because the proved original anchor reader is unchanged. -/
theorem section14OriginalTreeAngularDraw_active
    (index : Fin M.data.incidence.atomCount) (epsilon : ℝ) (base : Lines)
    (values : Fin index.val → PhasePoint d) (parameters : Parameters) :
    M.section14OriginalTreeAngularDraw uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index epsilon
      (M.section14OriginalTreeActiveTop uniqueRoot connected hasAtom allDescendants rhoZero schedule index.val
        (Nat.le_of_lt index.isLt) base values) parameters =
      M.section14OriginalTreeAngularDraw uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
        index epsilon base parameters :=
  congrArg (fun anchor => section14AngularDraw
    ((B).data.incidence.atomKind (schedule.atomAt index))
    (M.section14OriginalTreeAnchorSlot uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index)
    epsilon anchor parameters)
    (M.section14OriginalTreeActiveTop_anchor uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index base values)

/-- Applying the same complete continuation to the actual previous active
input gives exactly the full current input and its actual appended history. -/
theorem section14OriginalTreeAngularContinue_active
    (index : Fin M.data.incidence.atomCount) (epsilon : ℝ) (base : Lines)
    (values : Fin index.val → PhasePoint d) (parameters : Parameters)
    (past : Definition73GrowingHistoryPrefix d (B).data.incidence index.val) :
    let owners := actualBottomOwnerPair schedule presentations index
    let draw := M.section14OriginalTreeAngularDraw uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations index epsilon base parameters
    let previous := M.section14OriginalTreeActiveTop uniqueRoot connected hasAtom allDescendants rhoZero schedule index.val
      (Nat.le_of_lt index.isLt) (Function.update (Function.update base owners.1 draw.2.1.2.1) owners.2 draw.2.1.2.2) values
    let current := Function.update
      (M.section14OriginalTreeActiveTop uniqueRoot connected hasAtom allDescendants rhoZero schedule index.val
        (Nat.le_of_lt index.isLt) base values)
      (M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule index) draw.1
    M.section14OriginalTreeAngularContinue uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
      index epsilon base parameters (previous, past) =
      (current, definition73GrowingHistoryAppend index.val (past,
        (actualTopOutputPair schedule presentations index current, draw.2.1.1))) := by
  let owners := actualBottomOwnerPair schedule presentations index
  let draw := M.section14OriginalTreeAngularDraw uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations index epsilon base parameters
  let previous := M.section14OriginalTreeActiveTop uniqueRoot connected hasAtom allDescendants rhoZero schedule index.val
    (Nat.le_of_lt index.isLt) (Function.update (Function.update base owners.1 draw.2.1.2.1) owners.2 draw.2.1.2.2) values
  have pair := M.section14OriginalTreeActiveTop_current_pair uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations index base values draw.1
  exact Prod.ext
    ((congrArg (fun recorded : PhasePoint d × PhasePoint d =>
      Function.update (Function.update previous owners.1 recorded.1) owners.2 recorded.2) pair.symm).trans
      (M.section14OriginalTreeActiveTop_restore uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations index base values draw.1 draw.2.1.2.1 draw.2.1.2.2))
    (congrArg (fun recorded : PhasePoint d × PhasePoint d =>
      definition73GrowingHistoryAppend index.val (past, (recorded, draw.2.1.1))) pair.symm)

/-- The finite reconstruction uses this exact complete continuation at
each successor; its weight multiplies the single original current flux. -/
theorem section14OriginalTreeAngularRealization_succ_continue (epsilon : ℝ)
    (count : ℕ) (bound : count + 1 ≤ M.data.incidence.atomCount) (base : Lines)
    (parameters : Fin (count + 1) → Parameters) :
    let index : Fin M.data.incidence.atomCount := ⟨count, Nat.lt_of_succ_le bound⟩
    let owners := actualBottomOwnerPair schedule presentations index
    let draw := M.section14OriginalTreeAngularDraw uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations index epsilon base (parameters (Fin.last count))
    let previous := M.section14OriginalTreeAngularRealization uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
      epsilon count (Nat.le_trans (Nat.le_succ count) bound)
      (Function.update (Function.update base owners.1 draw.2.1.2.1) owners.2 draw.2.1.2.2)
      (fun earlier => parameters earlier.castSucc)
    M.section14OriginalTreeAngularRealization uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
      epsilon (count + 1) bound base parameters =
      (M.section14OriginalTreeAngularContinue uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
        index epsilon base (parameters (Fin.last count)) previous.1, draw.2.2 * previous.2) := rfl

end

end Boltzmann.Molecule.LabeledMolecule
