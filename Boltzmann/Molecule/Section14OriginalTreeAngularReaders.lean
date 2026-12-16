module

public import Boltzmann.Molecule.Section14OriginalTreeAngularRealization

/-!
# Section 14: literal clock and free-velocity readers of angular reconstruction

Every reconstructed prefix clock is its original kind-dependent signed
angular clock. Each selected original free velocity has the norm of its
own angular velocity variable; later restoration cannot change it because
actual earlier free owners are disjoint from current owner writes.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

open Classical MeasureTheory BackwardPrefixSuccessor
open scoped ENNReal BigOperators

noncomputable section

private theorem append_clock_last {M : RawIncidence} {d count : ℕ}
    (past : Definition73GrowingHistoryPrefix d M count) (pair : PhasePoint d × PhasePoint d) (time : ℝ) :
    ((definition73GrowingHistoryAppend count (past, (pair, time))).2 (Fin.last count)).2 = time := by
  simp only [definition73GrowingHistoryAppend, Fin.snoc_last]

private theorem append_clock_earlier {M : RawIncidence} {d count : ℕ}
    (past : Definition73GrowingHistoryPrefix d M count) (pair : PhasePoint d × PhasePoint d) (time : ℝ)
    (earlier : Fin count) :
    ((definition73GrowingHistoryAppend count (past, (pair, time))).2 earlier.castSucc).2 = (past.2 earlier).2 := by
  simp only [definition73GrowingHistoryAppend, Fin.snoc_castSucc]

private theorem write_recorded_free {ι X : Type*} [DecidableEq ι]
    (first second free : ι) (distinct : first ≠ second) (owner : free = first ∨ free = second)
    (previous current : ι → X) :
    Function.update (Function.update previous first (current first)) second (current second) free = current free := by
  rcases owner with rfl | rfl
  · exact (Function.update_of_ne distinct _ _).trans (Function.update_self _ _ _)
  · exact Function.update_self _ _ _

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

/-- Every stored original clock is read at the same actual schedule index. -/
theorem section14OriginalTreeAngularRealization_clock (epsilon : ℝ)
    (count : ℕ) (bound : count ≤ M.data.incidence.atomCount) (base : Lines) (parameters : Fin count → Parameters)
    (coordinate : Fin count) :
    (((M.section14OriginalTreeAngularRealization uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
      epsilon count bound base parameters).1.2.2 coordinate).2) =
      match (B).data.incidence.atomKind (schedule.atomAt ⟨coordinate.val, Nat.lt_of_lt_of_le coordinate.isLt bound⟩) with
      | .C => -(parameters coordinate).1 | .O => (parameters coordinate).1 := by
  induction count generalizing base with
  | zero => exact Fin.elim0 coordinate
  | succ count ih =>
      let index : Fin M.data.incidence.atomCount := ⟨count, Nat.lt_of_succ_le bound⟩
      let owners := actualBottomOwnerPair schedule presentations index
      let draw := M.section14OriginalTreeAngularDraw uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations index epsilon base (parameters (Fin.last count))
      let recorded := actualTopOutputPair schedule presentations index (Function.update base
        (M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule index) draw.1)
      let updated := Function.update (Function.update base owners.1 draw.2.1.2.1) owners.2 draw.2.1.2.2
      let previous := M.section14OriginalTreeAngularRealization uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations epsilon count (Nat.le_trans (Nat.le_succ count) bound) updated
        (fun earlier => parameters earlier.castSucc)
      refine Fin.lastCases ?_ (fun earlier => ?_) coordinate
      · exact (append_clock_last previous.1.2 recorded draw.2.1.1).trans
          (M.section14OriginalTreeAngularDraw_time uniqueRoot connected hasAtom allDescendants rhoZero
            schedule presentations index epsilon base (parameters (Fin.last count)))
      · exact (append_clock_earlier previous.1.2 recorded draw.2.1.1 earlier).trans
          (ih (Nat.le_trans (Nat.le_succ count) bound) updated (fun coordinate => parameters coordinate.castSucc) earlier)

/-- Every selected ORIGINAL free velocity has its own angular velocity
norm after the entire finite reconstruction, for every background. -/
theorem section14OriginalTreeAngularRealization_free_velocity_norm (epsilon : ℝ)
    (count : ℕ) (bound : count ≤ M.data.incidence.atomCount) (base : Lines) (parameters : Fin count → Parameters)
    (coordinate : Fin count) :
    ‖((M.section14OriginalTreeAngularRealization uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
      epsilon count bound base parameters).1.1
      (M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule
        ⟨coordinate.val, Nat.lt_of_lt_of_le coordinate.isLt bound⟩)).2‖ = ‖(parameters coordinate).2.2‖ := by
  induction count generalizing base with
  | zero => exact Fin.elim0 coordinate
  | succ count ih =>
      let index : Fin M.data.incidence.atomCount := ⟨count, Nat.lt_of_succ_le bound⟩
      let owners := actualBottomOwnerPair schedule presentations index
      let freeLine := M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule index
      let draw := M.section14OriginalTreeAngularDraw uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations index epsilon base (parameters (Fin.last count))
      let current := Function.update base freeLine draw.1
      let recorded := actualTopOutputPair schedule presentations index current
      let updated := Function.update (Function.update base owners.1 draw.2.1.2.1) owners.2 draw.2.1.2.2
      let previous := M.section14OriginalTreeAngularRealization uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations epsilon count (Nat.le_trans (Nat.le_succ count) bound) updated
        (fun earlier => parameters earlier.castSucc)
      refine Fin.lastCases ?_ (fun earlier => ?_) coordinate
      · have read := write_recorded_free owners.1 owners.2 freeLine
          (actualBottomOwnerPair_distinct schedule (B).wellFormed.linePathWellFormed presentations index)
          (M.section14OriginalTreeFreeOwner_is_owner uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index)
          previous.1.1 current
        exact (congrArg (fun phase : PhasePoint d => ‖phase.2‖)
          (read.trans (Function.update_self freeLine draw.1 base))).trans
          (M.section14OriginalTreeAngularDraw_free_velocity_norm uniqueRoot connected hasAtom allDescendants rhoZero
            schedule presentations index epsilon base (parameters (Fin.last count)))
      · have absent := M.section14OriginalTreeFreeOwner_ne_later uniqueRoot connected hasAtom allDescendants rhoZero
          schedule presentations ⟨earlier.val, Nat.lt_of_lt_of_le earlier.isLt (Nat.le_trans (Nat.le_succ count) bound)⟩
          index earlier.isLt
        have read := (Function.update_of_ne absent.2 recorded.2
          (Function.update previous.1.1 owners.1 recorded.1)).trans
          (Function.update_of_ne absent.1 recorded.1 previous.1.1)
        exact (congrArg (fun phase : PhasePoint d => ‖phase.2‖) read).trans
          (ih (Nat.le_trans (Nat.le_succ count) bound) updated (fun coordinate => parameters coordinate.castSucc) earlier)

/-- The entire original free-top Gaussian energy is the sum of the
independent angular velocity energies, at every finite reconstructed input. -/
theorem section14OriginalTreeAngularRealization_free_energy (epsilon : ℝ)
    (count : ℕ) (bound : count ≤ M.data.incidence.atomCount) (base : Lines) (parameters : Fin count → Parameters) :
    (∑ coordinate : Fin count,
      ‖((M.section14OriginalTreeAngularRealization uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
        epsilon count bound base parameters).1.1
        (M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule
          ⟨coordinate.val, Nat.lt_of_lt_of_le coordinate.isLt bound⟩)).2‖ ^ 2) =
      ∑ coordinate : Fin count, ‖(parameters coordinate).2.2‖ ^ 2 := by
  apply Finset.sum_congr rfl
  intro coordinate _
  exact congrArg (fun value : ℝ => value ^ 2)
    (M.section14OriginalTreeAngularRealization_free_velocity_norm uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations epsilon count bound base parameters coordinate)

end

end Boltzmann.Molecule.LabeledMolecule
