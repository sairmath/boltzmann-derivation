module

public import Boltzmann.Molecule.Section14OriginalTreeSurfaceRealization

/-! # Section 14: unchanged original tree velocities, clocks and flux at zero radius -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical MeasureTheory BackwardPrefixSuccessor BackwardPrefixBase
open scoped ENNReal
noncomputable section

private theorem update_velocity {I : Type*} [DecidableEq I] {d : ℕ}
    (first second : I → PhasePoint d) (same : ∀ index, (first index).2 = (second index).2)
    (index : I) (a b : PhasePoint d) (equalVelocity : a.2 = b.2) :
    ∀ point, (Function.update first index a point).2 = (Function.update second index b point).2 := by
  intro point
  by_cases equal : point = index
  · subst point
    simpa only [Function.update_self] using equalVelocity
  · simpa only [Function.update_of_ne equal] using same point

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

/-- Changing the diameter and translating background positions leaves
EVERY original velocity and clock, and the complete flux product unchanged.
In particular the zero-radius expression has the same collision velocities
as the positive-radius expression; it does not set the normal to zero. -/
theorem section14OriginalTreeSurfaceRealization_velocity_clock_flux
    (first second : ℝ) (count : ℕ) (bound : count ≤ M.data.incidence.atomCount)
    (baseFirst baseSecond : Lines) (sameVelocity : ∀ line, (baseFirst line).2 = (baseSecond line).2)
    (parameters : Fin count → Parameters) :
    let a := M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations first count bound baseFirst parameters
    let b := M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations second count bound baseSecond parameters
    (∀ line, (a.1.1 line).2 = (b.1.1 line).2) ∧
      (∀ edge, (a.1.2.1 edge).2 = (b.1.2.1 edge).2) ∧
      (∀ earlier, ((a.1.2.2 earlier).1.1.2, (a.1.2.2 earlier).1.2.2, (a.1.2.2 earlier).2) =
        ((b.1.2.2 earlier).1.1.2, (b.1.2.2 earlier).1.2.2, (b.1.2.2 earlier).2)) ∧ a.2 = b.2 := by
  induction count generalizing baseFirst baseSecond with
  | zero =>
      refine ⟨sameVelocity, ?_, ?_, rfl⟩
      · intro edge
        exact sameVelocity ((B).wellFormed.linePathWellFormed.lineEnds.lineEquivBottomEnd.symm edge)
      · intro earlier
        exact Fin.elim0 earlier
  | succ count ih =>
      let index : Fin M.data.incidence.atomCount := ⟨count, Nat.lt_of_succ_le bound⟩
      let owners := actualBottomOwnerPair schedule presentations index
      let free := M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule index
      let anchor := M.section14OriginalTreeAnchorLine uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index
      let kind := (B).data.incidence.atomKind (schedule.atomAt index)
      let slot := M.section14OriginalTreeAnchorSlot uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index
      let drawA := section14AngularSurfaceDraw kind slot first (baseFirst anchor) (parameters (Fin.last count))
      let drawB := section14AngularSurfaceDraw kind slot second (baseSecond anchor) (parameters (Fin.last count))
      have draw : drawA.1.2 = drawB.1.2 ∧ drawA.2.1.1 = drawB.2.1.1 ∧
          drawA.2.1.2.1.2 = drawB.2.1.2.1.2 ∧ drawA.2.1.2.2.2 = drawB.2.1.2.2.2 ∧ drawA.2.2 = drawB.2.2 := by
        simpa only [Prod.mk.injEq] using section14AngularSurfaceDraw_velocity_clock_flux kind slot first second
          (baseFirst anchor) (baseSecond anchor) (sameVelocity anchor) (parameters (Fin.last count))
      let updatedA := Function.update (Function.update baseFirst owners.1 drawA.2.1.2.1) owners.2 drawA.2.1.2.2
      let updatedB := Function.update (Function.update baseSecond owners.1 drawB.2.1.2.1) owners.2 drawB.2.1.2.2
      have updated : ∀ line, (updatedA line).2 = (updatedB line).2 :=
        update_velocity _ _ (update_velocity _ _ sameVelocity owners.1 _ _ draw.2.2.1) owners.2 _ _ draw.2.2.2.1
      let currentA := Function.update baseFirst free drawA.1
      let currentB := Function.update baseSecond free drawB.1
      have current : ∀ line, (currentA line).2 = (currentB line).2 := update_velocity _ _ sameVelocity free _ _ draw.1
      let recordedA := actualTopOutputPair schedule presentations index currentA
      let recordedB := actualTopOutputPair schedule presentations index currentB
      let previousA := M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations first count (Nat.le_trans (Nat.le_succ count) bound) updatedA
        (fun earlier => parameters earlier.castSucc)
      let previousB := M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations second count (Nat.le_trans (Nat.le_succ count) bound) updatedB
        (fun earlier => parameters earlier.castSucc)
      have previous := ih (Nat.le_trans (Nat.le_succ count) bound) updatedA updatedB updated
        (fun earlier => parameters earlier.castSucc)
      change (∀ line,
        ((Function.update (Function.update previousA.1.1 owners.1 recordedA.1) owners.2 recordedA.2) line).2 =
        ((Function.update (Function.update previousB.1.1 owners.1 recordedB.1) owners.2 recordedB.2) line).2) ∧
        (∀ edge, (previousA.1.2.1 edge).2 = (previousB.1.2.1 edge).2) ∧
        (∀ earlier,
          (((definition73GrowingHistoryAppend count (previousA.1.2, (recordedA, drawA.2.1.1))).2 earlier).1.1.2,
            ((definition73GrowingHistoryAppend count (previousA.1.2, (recordedA, drawA.2.1.1))).2 earlier).1.2.2,
            ((definition73GrowingHistoryAppend count (previousA.1.2, (recordedA, drawA.2.1.1))).2 earlier).2) =
          (((definition73GrowingHistoryAppend count (previousB.1.2, (recordedB, drawB.2.1.1))).2 earlier).1.1.2,
            ((definition73GrowingHistoryAppend count (previousB.1.2, (recordedB, drawB.2.1.1))).2 earlier).1.2.2,
            ((definition73GrowingHistoryAppend count (previousB.1.2, (recordedB, drawB.2.1.1))).2 earlier).2)) ∧
        drawA.2.2 * previousA.2 = drawB.2.2 * previousB.2
      refine ⟨update_velocity _ _ (update_velocity _ _ previous.1 owners.1 _ _ (current owners.1))
        owners.2 _ _ (current owners.2), previous.2.1, ?_, congrArg₂ (· * ·) draw.2.2.2.2 previous.2.2.2⟩
      intro earlier
      refine Fin.lastCases ?_ (fun old => ?_) earlier
      · simp only [definition73GrowingHistoryAppend, Fin.snoc_last]
        exact Prod.ext (current owners.1) (Prod.ext (current owners.2) draw.2.1)
      · simpa only [definition73GrowingHistoryAppend, Fin.snoc_castSucc] using previous.2.2.1 old

end
end Boltzmann.Molecule.LabeledMolecule
