module

public import Boltzmann.Molecule.Section14OriginalTreeActiveInputs

/-!
# Section 14: actual prefix substitutions and retained original top readers

The phase inserted at the current original free owner disappears from
the preceding background because that very owner is written by the actual
step. Earlier free inputs commute with the two writes. Restoring the
recorded current pair recovers the complete current live tuple exactly.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

open Classical MeasureTheory BackwardPrefixSuccessor FixedTopSlotSurface

noncomputable section

private theorem erase_free {ι X : Type*} [DecidableEq ι]
    (first second free : ι) (distinct : first ≠ second) (owner : free = first ∨ free = second)
    (base : ι → X) (phase outFirst outSecond : X) :
    Function.update (Function.update (Function.update base free phase) first outFirst) second outSecond =
      Function.update (Function.update base first outFirst) second outSecond := by
  rcases owner with rfl | rfl
  · rw [Function.update_idem]
  · rw [Function.update_comm distinct.symm, Function.update_idem]

private theorem restore_pair {ι X : Type*} [DecidableEq ι]
    (first second : ι) (distinct : first ≠ second) (base : ι → X) (outFirst outSecond : X) :
    Function.update (Function.update
      (Function.update (Function.update base first outFirst) second outSecond) first (base first)) second (base second) = base := by
  rw [Function.update_comm distinct.symm, Function.update_idem, Function.update_idem,
    Function.update_eq_self, Function.update_eq_self]

private theorem read_chart {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)
    (pair : PhasePoint d × PhasePoint d)
    (spectators : FixedTopLiveLineSurface.Spectators d
      (actualBottomOwnerPair schedule presentations index).1
      (actualBottomOwnerPair schedule presentations index).2) :
    actualTopOutputPair schedule presentations index
      ((definition73TwoLinePhaseMeasurableEquiv (d := d)
        (actualBottomOwnerPair schedule presentations index).1
        (actualBottomOwnerPair schedule presentations index).2
        (actualBottomOwnerPair_distinct schedule path presentations index)).symm (pair, spectators)) = pair := by
  have readers := (definition73TwoLinePhaseMeasurableEquiv (d := d)
    (actualBottomOwnerPair schedule presentations index).1
    (actualBottomOwnerPair schedule presentations index).2
    (actualBottomOwnerPair_distinct schedule path presentations index)).apply_symm_apply (pair, spectators)
  rw [definition73TwoLinePhaseMeasurableEquiv_apply] at readers
  exact congrArg Prod.fst readers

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

/-- The actual ordered top pair after insertion has precisely the original
anchor slot and free phase, for every background live tuple. -/
theorem section14OriginalTree_free_update_pair {d : ℕ}
    (index : Fin M.data.incidence.atomCount)
    (base : Definition73LinePhaseConfiguration d M.data.incidence) (phase : PhasePoint d) :
    actualTopOutputPair schedule presentations index
      (Function.update base (M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule index) phase) =
      topAtSlot
        (M.section14OriginalTreeAnchorSlot uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index)
        (base (M.section14OriginalTreeAnchorLine uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index)) phase := by
  have chart := M.section14OriginalTree_free_update_chart uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations index base phase
  exact (congrArg (actualTopOutputPair schedule presentations index) chart).symm.trans
    (read_chart schedule (M.section14RootBoundary uniqueRoot connected hasAtom).wellFormed.linePathWellFormed
      presentations index _ _)

/-- Earlier original free inputs do not change the current ordered top
pair once the current free phase is inserted. -/
theorem section14OriginalTreeActiveTop_current_pair {d : ℕ}
    (index : Fin M.data.incidence.atomCount)
    (base : Definition73LinePhaseConfiguration d M.data.incidence) (values : Fin index.val → PhasePoint d)
    (phase : PhasePoint d) :
    actualTopOutputPair schedule presentations index
      (Function.update
        (M.section14OriginalTreeActiveTop uniqueRoot connected hasAtom allDescendants rhoZero schedule index.val
          (Nat.le_of_lt index.isLt) base values)
        (M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule index) phase) =
      actualTopOutputPair schedule presentations index
        (Function.update base
          (M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule index) phase) :=
  (M.section14OriginalTree_free_update_pair uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index _ phase).trans
    ((congrArg (fun anchor => topAtSlot
        (M.section14OriginalTreeAnchorSlot uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index)
        anchor phase)
      (M.section14OriginalTreeActiveTop_anchor uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index base values)).trans
      (M.section14OriginalTree_free_update_pair uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index base phase).symm)

/-- The actual recovered previous live tuple has the same earlier active
free inputs at the background obtained by the current two owner writes. -/
theorem section14OriginalTreeActiveTop_previous {d : ℕ}
    (index : Fin M.data.incidence.atomCount)
    (base : Definition73LinePhaseConfiguration d M.data.incidence) (values : Fin index.val → PhasePoint d)
    (phase first second : PhasePoint d) :
    let owners := actualBottomOwnerPair schedule presentations index
    Function.update (Function.update
      (Function.update
        (M.section14OriginalTreeActiveTop uniqueRoot connected hasAtom allDescendants rhoZero schedule index.val
          (Nat.le_of_lt index.isLt) base values)
        (M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule index) phase)
      owners.1 first) owners.2 second =
      M.section14OriginalTreeActiveTop uniqueRoot connected hasAtom allDescendants rhoZero schedule index.val
        (Nat.le_of_lt index.isLt) (Function.update (Function.update base owners.1 first) owners.2 second) values := by
  let B := M.section14RootBoundary uniqueRoot connected hasAtom
  exact (erase_free _ _ _
    (actualBottomOwnerPair_distinct schedule B.wellFormed.linePathWellFormed presentations index)
    (M.section14OriginalTreeFreeOwner_is_owner uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index)
    _ phase first second).trans
    (M.section14OriginalTreeActiveTop_owner_updates uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations index base values first second).symm

/-- Restoring the recorded current top pair to that actual preceding live
tuple recovers the entire current input, including every spectator. -/
theorem section14OriginalTreeActiveTop_restore {d : ℕ}
    (index : Fin M.data.incidence.atomCount)
    (base : Definition73LinePhaseConfiguration d M.data.incidence) (values : Fin index.val → PhasePoint d)
    (phase first second : PhasePoint d) :
    let owners := actualBottomOwnerPair schedule presentations index
    let current : Definition73LinePhaseConfiguration d M.data.incidence := Function.update
      (M.section14OriginalTreeActiveTop uniqueRoot connected hasAtom allDescendants rhoZero schedule index.val
        (Nat.le_of_lt index.isLt) base values)
      (M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule index) phase
    let previous := M.section14OriginalTreeActiveTop uniqueRoot connected hasAtom allDescendants rhoZero schedule index.val
      (Nat.le_of_lt index.isLt) (Function.update (Function.update base owners.1 first) owners.2 second) values
    let recorded := actualTopOutputPair schedule presentations index current
    Function.update (Function.update previous owners.1 recorded.1) owners.2 recorded.2 = current := by
  let B := M.section14RootBoundary uniqueRoot connected hasAtom
  let owners := actualBottomOwnerPair schedule presentations index
  let current : Definition73LinePhaseConfiguration d M.data.incidence := Function.update
    (M.section14OriginalTreeActiveTop uniqueRoot connected hasAtom allDescendants rhoZero schedule index.val
      (Nat.le_of_lt index.isLt) base values)
    (M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule index) phase
  exact (congrArg (fun previous : Definition73LinePhaseConfiguration d M.data.incidence => Function.update (Function.update previous owners.1 (current owners.1))
    owners.2 (current owners.2))
    (M.section14OriginalTreeActiveTop_previous uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations index base values phase first second).symm).trans
    (restore_pair owners.1 owners.2
      (actualBottomOwnerPair_distinct schedule B.wellFormed.linePathWellFormed presentations index) current first second)

end

end Boltzmann.Molecule.LabeledMolecule
