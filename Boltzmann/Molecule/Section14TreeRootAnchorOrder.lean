module

public import Boltzmann.Molecule.Section14TreeClassRootSplit
public import Boltzmann.Molecule.Section14OriginalTreeFreeUpdate
public import Boltzmann.Molecule.Section14RootBoundaryFiniteCoordinates

/-! # Proposition 14.4: the actual root anchor fixes the intrinsic branch order -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14DescendantTree
open Classical BackwardPrefixSuccessor
noncomputable section

variable {n : ℕ} {M : LabeledMolecule} (tree : Section14DescendantTree n M)

local notation "B" => M.section14RootBoundary tree.uniqueRoot tree.connected tree.hasAtom
local notation "R" => M.section14RootAtom tree.uniqueRoot tree.connected tree.hasAtom
local notation "rootLine" => M.section14RootLine tree.uniqueRoot

private theorem free_ne_root (schedule : (B).data.incidence.Definition73AtomLinearization) (index : Fin M.data.incidence.atomCount) :
    M.section14OriginalTreeFreeOwner tree.uniqueRoot tree.connected tree.hasAtom
      tree.allDescendants tree.rhoZero schedule index ≠ (rootLine) := by
  let freeLine := M.section14OriginalTreeFreeOwner tree.uniqueRoot tree.connected tree.hasAtom
    tree.allDescendants tree.rhoZero schedule index
  intro equal
  have notFixed := ((M.section14OriginalTreeFreeTopLineEquiv tree.uniqueRoot tree.connected tree.hasAtom
    tree.allDescendants tree.rhoZero) (schedule.atomAt index)).property
  apply notFixed
  change ((B).wellFormed.lineEndWellFormed.topEndOf freeLine).val ∈ (B).data.incidence.fixedEndEdges
  have fixedRoot : ((B).wellFormed.lineEndWellFormed.topEndOf (rootLine)).val ∈ (B).data.incidence.fixedEndEdges := by
    apply ((B).data.incidence.mem_fixedEndEdges _).mpr
    apply (M.section14RootBoundary_fixed_iff tree.uniqueRoot tree.connected tree.hasAtom _).mpr
    exact M.section14RootBoundary_root_top tree.uniqueRoot tree.connected tree.hasAtom
  exact (congrArg (fun line : (B).data.incidence.Line =>
    ((B).wellFormed.lineEndWellFormed.topEndOf line).val ∈ (B).data.incidence.fixedEndEdges) equal).mpr fixedRoot


/-- The actual inherited root presentation is either the intrinsic
root-particle order with anchor zero, or its simultaneous swap with
anchor one. Consumer: replacing the actual signed child recurrence by
the original ordered tree-class recurrence in P14.4, then P6.1/Theorem1.
No presentation or schedule independence is assumed. -/
theorem root_anchor_direct_or_swapped
    (schedule : (B).data.incidence.Definition73AtomLinearization)
    (presentations : (B).data.incidence.Definition73AtomBranchPresentationFamily) :
    let originalOrder := (M.section14RootBoundaryScheduleEquiv tree.uniqueRoot tree.connected tree.hasAtom).symm schedule
    let index := originalOrder.indexOf (R)
    let p := (M.section14RootBoundaryPresentationEquiv tree.uniqueRoot tree.connected tree.hasAtom (R)).symm (presentations (R))
    let anchor := M.section14OriginalTreeAnchorSlot tree.uniqueRoot tree.connected tree.hasAtom
      tree.allDescendants tree.rhoZero schedule presentations index
    (p.Direct tree.rootPresentation ∧ anchor = 0) ∨
      (p.SimultaneouslySwapped tree.rootPresentation ∧ anchor = 1) := by
  dsimp only
  let originalOrder := (M.section14RootBoundaryScheduleEquiv tree.uniqueRoot tree.connected tree.hasAtom).symm schedule
  let index := originalOrder.indexOf (R)
  let p := (M.section14RootBoundaryPresentationEquiv tree.uniqueRoot tree.connected tree.hasAtom (R)).symm (presentations (R))
  let freeLine := M.section14OriginalTreeFreeOwner tree.uniqueRoot tree.connected tree.hasAtom
    tree.allDescendants tree.rhoZero schedule index
  have atRoot : schedule.atomAt (index) = (R) := (originalOrder).atomAt_indexOf (R)
  rcases (p).direct_or_simultaneouslySwapped M.wellFormed.linePathWellFormed tree.rootPresentation with direct | swapped
  · left
    refine ⟨direct, ?_⟩
    have firstRoot : (actualBottomOwnerPair schedule presentations (index)).1 = (rootLine) := by
      change (B).data.incidence.lineOfEdge ((B).data.incidence.portEdge (presentations (schedule.atomAt (index))).bottomFirst) = _
      rw [atRoot]
      change M.data.incidence.lineOfEdge (M.data.incidence.portEdge (p).bottomFirst) = _
      exact (p).first_serial.2.2.trans ((congrArg (fun port => M.data.incidence.lineOfEdge
        (M.data.incidence.portEdge port)) direct.2.2.1).trans
          ((congrArg M.data.incidence.lineOfEdge tree.rootPresentation_topFirst).trans
            (M.wellFormed.lineEndWellFormed.lineOfEdge_topEndOf (rootLine))))
    have notFirst : (freeLine) ≠ (actualBottomOwnerPair schedule presentations (index)).1 :=
      fun equal => free_ne_root tree schedule index (equal.trans firstRoot)
    exact ite_eq_right notFirst
  · right
    refine ⟨swapped, ?_⟩
    have secondRoot : (actualBottomOwnerPair schedule presentations (index)).2 = (rootLine) := by
      change (B).data.incidence.lineOfEdge ((B).data.incidence.portEdge (presentations (schedule.atomAt (index))).bottomSecond) = _
      rw [atRoot]
      change M.data.incidence.lineOfEdge (M.data.incidence.portEdge (p).bottomSecond) = _
      exact (p).second_serial.2.2.trans ((congrArg (fun port => M.data.incidence.lineOfEdge
        (M.data.incidence.portEdge port)) swapped.2.2.2).trans
          ((congrArg M.data.incidence.lineOfEdge tree.rootPresentation_topFirst).trans
            (M.wellFormed.lineEndWellFormed.lineOfEdge_topEndOf (rootLine))))
    have notSecond : (freeLine) ≠ (actualBottomOwnerPair schedule presentations (index)).2 :=
      fun equal => free_ne_root tree schedule index (equal.trans secondRoot)
    have first := (M.section14OriginalTreeFreeOwner_is_owner tree.uniqueRoot tree.connected tree.hasAtom
      tree.allDescendants tree.rhoZero schedule presentations (index)).resolve_right notSecond
    exact ite_eq_left first

/-- Reading a root child through any actual port with the same intrinsic
bottom port gives precisely the already defined original child class.
This retains the entering bond and its original descendant molecule. -/
theorem rootBranchClass_of_bottomPort_eq
    (p : M.data.incidence.Definition73AtomBranchPresentation (R)) (slot intrinsic : Fin 2)
    (samePort : (if slot = 0 then p.bottomFirst else p.bottomSecond) =
      (if intrinsic = 0 then tree.rootPresentation.bottomFirst else tree.rootPresentation.bottomSecond)) :
    tree.rootBranchClass intrinsic =
      match occupied : M.section14OriginalChildAtSlot (R) p slot with
      | none => none
      | some child => some ⟨(M.data.incidence.descendantsOf child).card,
          tree.childClass (R) child
            (M.data.incidence.portEdge (if slot = 0 then p.bottomFirst else p.bottomSecond))
            ((M.section14OriginalChildAtSlot_some_iff (R) p slot child).mp occupied)⟩ := by
  have sameChild : M.section14OriginalChildAtSlot (R) p slot =
      M.section14OriginalChildAtSlot (R) tree.rootPresentation intrinsic := by
    unfold LabeledMolecule.section14OriginalChildAtSlot
    rw [samePort]
  split
  · rename_i absent
    unfold rootBranchClass
    split
    · rfl
    · rename_i child occupied
      have impossible := (absent.symm.trans sameChild).trans occupied
      cases impossible
  · rename_i child occupied
    unfold rootBranchClass
    split
    · rename_i absent
      have impossible := (occupied.symm.trans sameChild).trans absent
      cases impossible
    · rename_i other selected
      have equal : child = other := Option.some.inj ((occupied.symm.trans sameChild).trans selected)
      subst other
      congr 2
      congr 1
      exact congrArg M.data.incidence.portEdge samePort.symm


end
end Boltzmann.Molecule.Section14DescendantTree
