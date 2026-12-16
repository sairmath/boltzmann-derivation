module

public import Boltzmann.Molecule.Section14OriginalTreeSurfaceRealization

/-! # Proposition 14.4: actual reconstruction ignores unused initial free coordinates -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical BackwardPrefixSuccessor BackwardPrefixBase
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

/-- The current free top coordinate is distinct from its actual anchor. -/
theorem section14OriginalTreeAnchor_ne_current (index : Fin M.data.incidence.atomCount) :
    M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule index ≠
      M.section14OriginalTreeAnchorLine uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index := by
  have distinct := actualBottomOwnerPair_distinct schedule (B).wellFormed.linePathWellFormed presentations index
  unfold section14OriginalTreeAnchorLine
  split_ifs with first
  · exact fun equal => distinct (first.symm.trans equal)
  · exact first

/-- Initial values on the original free coordinates that the prefix itself
creates do not affect its bottom tuple or accumulated flux. This follows
from the actual anchor and owner geometry of the existing recursion. -/
theorem section14OriginalTreeSurfaceRealization_prefix_background (epsilon : ℝ)
    (count : ℕ) (bound : count ≤ M.data.incidence.atomCount)
    (first second : Lines) (parameters : Fin count → Parameters)
    (agree : ∀ line, (∀ index : Fin count,
      M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule
        ⟨index.val, Nat.lt_of_lt_of_le index.isLt bound⟩ ≠ line) → first line = second line) :
    let firstResult := M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations epsilon count bound first parameters
    let secondResult := M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations epsilon count bound second parameters
    (firstResult.1.2.1, firstResult.2) = (secondResult.1.2.1, secondResult.2) := by
  induction count generalizing first second with
  | zero =>
      have backgrounds : first = second := funext (fun line => agree line (fun index => Fin.elim0 index))
      subst second
      rfl
  | succ count ih =>
      let index : Fin M.data.incidence.atomCount := ⟨count, Nat.lt_of_succ_le bound⟩
      let owners := actualBottomOwnerPair schedule presentations index
      let anchor := M.section14OriginalTreeAnchorLine uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index
      let nativeDraw := fun phase => section14AngularSurfaceDraw ((B).data.incidence.atomKind (schedule.atomAt index))
        (M.section14OriginalTreeAnchorSlot uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index)
        epsilon phase (parameters (Fin.last count))
      have anchors : first anchor = second anchor := by
        apply agree anchor
        intro earlier
        by_cases last : earlier.val = count
        · have same : (⟨earlier.val, Nat.lt_of_lt_of_le earlier.isLt bound⟩ : Fin M.data.incidence.atomCount) = index := Fin.ext last
          rw [same]
          exact M.section14OriginalTreeAnchor_ne_current uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index
        · exact M.section14OriginalTreeAnchor_ne_earlier uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
            ⟨earlier.val, Nat.lt_of_lt_of_le earlier.isLt bound⟩ index (by have less := earlier.isLt; dsimp only [index]; omega)
      have draws : nativeDraw (first anchor) = nativeDraw (second anchor) := congrArg nativeDraw anchors
      let draw := nativeDraw (first anchor)
      let firstUpdated := Function.update (Function.update first owners.1 draw.2.1.2.1) owners.2 draw.2.1.2.2
      let secondUpdated := Function.update (Function.update second owners.1 draw.2.1.2.1) owners.2 draw.2.1.2.2
      have priorBound : count ≤ M.data.incidence.atomCount := (Nat.le_succ count).trans bound
      have updatedAgree : ∀ line, (∀ earlier : Fin count,
          M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule
            ⟨earlier.val, Nat.lt_of_lt_of_le earlier.isLt priorBound⟩ ≠ line) →
          firstUpdated line = secondUpdated line := by
        intro line untouched
        by_cases lastOwner : line = owners.2
        · simp only [firstUpdated, secondUpdated, lastOwner, Function.update_self]
        by_cases firstOwner : line = owners.1
        · have firstValue : firstUpdated line = draw.2.1.2.1 :=
            (Function.update_of_ne lastOwner _ _).trans
              ((congrArg (Function.update first owners.1 draw.2.1.2.1) firstOwner).trans
                (Function.update_self owners.1 draw.2.1.2.1 first))
          have secondValue : secondUpdated line = draw.2.1.2.1 :=
            (Function.update_of_ne lastOwner _ _).trans
              ((congrArg (Function.update second owners.1 draw.2.1.2.1) firstOwner).trans
                (Function.update_self owners.1 draw.2.1.2.1 second))
          exact firstValue.trans secondValue.symm
        have originalAgree : first line = second line := by
          apply agree line
          intro earlier
          by_cases last : earlier.val = count
          · have same : (⟨earlier.val, Nat.lt_of_lt_of_le earlier.isLt bound⟩ : Fin M.data.incidence.atomCount) = index := Fin.ext last
            rw [same]
            rcases M.section14OriginalTreeFreeOwner_is_owner uniqueRoot connected hasAtom allDescendants rhoZero
              schedule presentations index with owner | owner
            · exact fun equal => firstOwner (equal.symm.trans owner)
            · exact fun equal => lastOwner (equal.symm.trans owner)
          · have less : earlier.val < count := by have limit := earlier.isLt; omega
            exact untouched ⟨earlier.val, less⟩
        exact (Function.update_of_ne lastOwner _ _).trans
          ((Function.update_of_ne firstOwner _ _).trans
            (originalAgree.trans ((Function.update_of_ne firstOwner _ _).symm.trans
              (Function.update_of_ne lastOwner _ _).symm)))
      have previous := ih priorBound firstUpdated secondUpdated (fun earlier => parameters earlier.castSucc) updatedAgree
      change (((M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
          schedule presentations epsilon count priorBound firstUpdated (fun earlier => parameters earlier.castSucc)).1.2.1),
          draw.2.2 * (M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
            schedule presentations epsilon count priorBound firstUpdated (fun earlier => parameters earlier.castSucc)).2) =
        (((M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
          schedule presentations epsilon count priorBound
          (Function.update (Function.update second owners.1 (nativeDraw (second anchor)).2.1.2.1)
            owners.2 (nativeDraw (second anchor)).2.1.2.2) (fun earlier => parameters earlier.castSucc)).1.2.1),
          (nativeDraw (second anchor)).2.2 * (M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
            schedule presentations epsilon count priorBound
            (Function.update (Function.update second owners.1 (nativeDraw (second anchor)).2.1.2.1)
              owners.2 (nativeDraw (second anchor)).2.1.2.2) (fun earlier => parameters earlier.castSucc)).2)
      rw [← draws]
      exact congrArg (fun output => (output.1, draw.2.2 * output.2)) previous

end
end Boltzmann.Molecule.LabeledMolecule
