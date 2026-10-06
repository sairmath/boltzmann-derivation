module

public import Boltzmann.Molecule.Section14DescendantSurfaceUpdates
public import Boltzmann.Molecule.Section14DescendantPrefixSeparation
public import Boltzmann.Molecule.Section14DescendantPrefixParameters
public import Boltzmann.Molecule.Section14OriginalTreeSurfaceRealization

/-! # Proposition 14.4: exact original reconstruction on each actual child -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14DescendantNativeCoordinates
open Classical BackwardPrefixSuccessor
open Section14DescendantSubmolecule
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

local notation "B" => (M.section14RootBoundary uniqueRoot connected hasAtom)

variable (schedule : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomLinearization)
  (presentations : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)
  (parent child : M.data.incidence.Atom) (edge : M.data.incidence.Edge)
  (via : M.data.incidence.ParentVia edge parent child)

local notation "C" => Section14DescendantRootedMolecule.rooted M.data M.wellFormed parent child edge via
local notation "cu" => Section14DescendantRootedMolecule.uniqueRoot M.data M.wellFormed parent child edge via
local notation "cc" => Section14DescendantRootedMolecule.connectedRoot M.data M.wellFormed parent child edge via
local notation "ch" => Nonempty.intro (root M.data M.wellFormed child)
local notation "ca" => Section14DescendantRootedMolecule.intrinsicAllDescendants M.data M.wellFormed parent child edge via
local notation "CB" => LabeledMolecule.section14RootBoundary (C) (cu) (cc) (ch)

include allDescendants rhoZero in
private theorem childRho : (C).data.incidence.recollisionNumber (C).wellFormed.bondOrientation Finset.univ = 0 :=
  recollisionZero M.data M.wellFormed child (M.section14RootAtom uniqueRoot connected hasAtom) allDescendants rhoZero

local notation "originalOrder" => Equiv.symm (M.section14RootBoundaryScheduleEquiv uniqueRoot connected hasAtom) schedule
local notation "embedding" => childIndex M uniqueRoot connected hasAtom child schedule
local notation "selectedCount" => inheritedPrefixCount M.data M.wellFormed child (originalOrder)
local notation "childOrder" => childSchedule M uniqueRoot connected hasAtom parent child edge via schedule
local notation "childPorts" => childPresentations M uniqueRoot connected hasAtom parent child edge via presentations
local notation "decode" => (fun line : (C).data.incidence.Line => Subtype.val (Equiv.symm (lineEquiv M.data M.wellFormed child) line))
local notation "originalSurface" => M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
local notation "childSurface" => LabeledMolecule.section14OriginalTreeSurfaceRealization (C) (cu) (cc) (ch) (ca) (childRho M uniqueRoot connected hasAtom allDescendants rhoZero parent child edge via) (childOrder) (childPorts)

private theorem bottom_prefix_aux {d : ℕ}
    (parentIsRoot : parent = M.section14RootAtom uniqueRoot connected hasAtom)
    (epsilon : ℝ) (count : ℕ) (bound : count ≤ M.data.incidence.atomCount)
    (beforeRoot : count ≤ ((originalOrder).indexOf parent).val)
    (base : M.data.incidence.Line → PhasePoint d)
    (parameters : Fin count → ℝ × (HardSphere.CollisionNormal d × Velocity d))
    (localCount : ℕ) (localBound : localCount ≤ (molecule M.data M.wellFormed child).incidence.atomCount)
    (selected : (selectedCount) count = localCount)
    (localParameters : Fin localCount → ℝ × (HardSphere.CollisionNormal d × Velocity d))
    (readers : ∀ (index : Fin localCount) (sourceIndex : Fin count),
      ((embedding) ⟨index.val, Nat.lt_of_lt_of_le index.isLt localBound⟩).val = sourceIndex.val →
        localParameters index = parameters sourceIndex) :
    (fun line => ((originalSurface) epsilon count bound base parameters).1.2.1
      ((B).wellFormed.lineEndWellFormed.bottomEndOf ((decode) line))) =
    (fun line => ((childSurface) epsilon localCount localBound (fun line => base ((decode) line)) localParameters).1.2.1
      ((CB).wellFormed.lineEndWellFormed.bottomEndOf line)) := by
  induction count generalizing base localCount with
  | zero =>
      have empty : (selectedCount) 0 = 0 := by simp [inheritedPrefixCount]
      have localZero : localCount = 0 := selected.symm.trans empty
      clear selected
      subst localCount
      funext line
      exact (congrArg base ((B).wellFormed.linePathWellFormed.lineEnds.lineEquivBottomEnd.symm_apply_apply
        ((decode) line))).trans
        (congrArg (fun line => base ((decode) line))
          ((CB).wellFormed.linePathWellFormed.lineEnds.lineEquivBottomEnd.symm_apply_apply line)).symm
  | succ count ih =>
      let originalIndex : Fin M.data.incidence.atomCount := ⟨count, Nat.lt_of_succ_le bound⟩
      let owners := actualBottomOwnerPair schedule presentations originalIndex
      let draw := section14AngularSurfaceDraw ((B).data.incidence.atomKind (schedule.atomAt originalIndex))
        (M.section14OriginalTreeAnchorSlot uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations originalIndex)
        epsilon (base (M.section14OriginalTreeAnchorLine uniqueRoot connected hasAtom allDescendants rhoZero
          schedule presentations originalIndex)) (parameters (Fin.last count))
      let updated := Function.update (Function.update base owners.1 draw.2.1.2.1) owners.2 draw.2.1.2.2
      have priorBound : count ≤ M.data.incidence.atomCount := Nat.le_trans (Nat.le_succ count) bound
      have priorBefore : count ≤ ((originalOrder).indexOf parent).val := (Nat.le_succ count).trans beforeRoot
      by_cases inside : ∃ index, (embedding) index = originalIndex
      · obtain ⟨localIndex, atIndex⟩ := inside
        have beforeCount : (selectedCount) count = localIndex.val := by
          have exactCount := inheritedPrefixCount_at_index M.data M.wellFormed child (originalOrder) localIndex
          change (selectedCount) ((embedding) localIndex).val = localIndex.val at exactCount
          simpa only [atIndex] using exactCount
        have afterCount : (selectedCount) (count + 1) = localIndex.val + 1 := by
          have exactCount := inheritedPrefixCount_after_index M.data M.wellFormed child (originalOrder) localIndex
          change (selectedCount) (((embedding) localIndex).val + 1) = localIndex.val + 1 at exactCount
          simpa only [atIndex] using exactCount
        have countEqual : localCount = localIndex.val + 1 := selected.symm.trans afterCount
        clear selected
        subst localCount
        have localPriorBound : localIndex.val ≤ (molecule M.data M.wellFormed child).incidence.atomCount := localIndex.isLt.le
        have lastParameter : localParameters (Fin.last localIndex.val) = parameters (Fin.last count) :=
          readers (Fin.last localIndex.val) (Fin.last count) (congrArg Fin.val atIndex)
        have earlierReaders : ∀ (index : Fin localIndex.val) (sourceIndex : Fin count),
            ((embedding) ⟨index.val, Nat.lt_of_lt_of_le index.isLt localPriorBound⟩).val = sourceIndex.val →
            localParameters index.castSucc = parameters sourceIndex.castSucc := by
          intro index sourceIndex same
          exact readers index.castSucc sourceIndex.castSucc same
        have previous := ih priorBound priorBefore updated (fun earlier => parameters earlier.castSucc)
          localIndex.val localPriorBound beforeCount (fun earlier => localParameters earlier.castSucc) earlierReaders
        have writes := child_surface_update M uniqueRoot connected hasAtom allDescendants rhoZero
          schedule presentations parent child edge via localIndex epsilon base (parameters (Fin.last count))
        dsimp only at writes
        rw [atIndex] at writes
        funext line
        have previousLine := congrFun previous line
        change ((originalSurface) epsilon count priorBound updated (fun earlier => parameters earlier.castSucc)).1.2.1
          ((B).wellFormed.lineEndWellFormed.bottomEndOf ((decode) line)) = _
        rw [previousLine]
        rw [writes]
        change _ = ((childSurface) epsilon localIndex.val localPriorBound
          (Function.update (Function.update (fun line => base ((decode) line))
            (actualBottomOwnerPair (childOrder) (childPorts) localIndex).1
            (section14AngularSurfaceDraw ((CB).data.incidence.atomKind ((childOrder).atomAt localIndex))
              ((C).section14OriginalTreeAnchorSlot (cu) (cc) (ch) (ca)
                (childRho M uniqueRoot connected hasAtom allDescendants rhoZero parent child edge via)
                (childOrder) (childPorts) localIndex)
              epsilon (base ((decode) ((C).section14OriginalTreeAnchorLine (cu) (cc) (ch) (ca)
                (childRho M uniqueRoot connected hasAtom allDescendants rhoZero parent child edge via)
                (childOrder) (childPorts) localIndex))) (localParameters (Fin.last localIndex.val))).2.1.2.1)
            (actualBottomOwnerPair (childOrder) (childPorts) localIndex).2
            (section14AngularSurfaceDraw ((CB).data.incidence.atomKind ((childOrder).atomAt localIndex))
              ((C).section14OriginalTreeAnchorSlot (cu) (cc) (ch) (ca)
                (childRho M uniqueRoot connected hasAtom allDescendants rhoZero parent child edge via)
                (childOrder) (childPorts) localIndex)
              epsilon (base ((decode) ((C).section14OriginalTreeAnchorLine (cu) (cc) (ch) (ca)
                (childRho M uniqueRoot connected hasAtom allDescendants rhoZero parent child edge via)
                (childOrder) (childPorts) localIndex))) (localParameters (Fin.last localIndex.val))).2.1.2.2)
          (fun earlier => localParameters earlier.castSucc)).1.2.1
          ((CB).wellFormed.lineEndWellFormed.bottomEndOf line)
        rw [lastParameter]
      · have missing : ∀ index, ((embedding) index).val ≠ count := by
          intro index equal
          exact inside ⟨index, Fin.ext equal⟩
        have unchanged := inheritedPrefixCount_of_missing M.data M.wellFormed child (originalOrder) count missing
        have previousSelected : (selectedCount) count = localCount := unchanged.symm.trans selected
        have earlierReaders : ∀ (index : Fin localCount) (sourceIndex : Fin count),
            ((embedding) ⟨index.val, Nat.lt_of_lt_of_le index.isLt localBound⟩).val = sourceIndex.val →
              localParameters index = parameters sourceIndex.castSucc := by
          intro index sourceIndex same
          exact readers index sourceIndex.castSucc same
        have previous := ih priorBound priorBefore updated (fun earlier => parameters earlier.castSucc)
          localCount localBound previousSelected localParameters earlierReaders
        have outside : (originalOrder).atomAt originalIndex ∉ M.data.incidence.descendantsOf child := by
          intro member
          exact inside ((inheritedSchedule_range M.data M.wellFormed child (originalOrder) originalIndex).mpr member)
        have restricted : (fun line => updated ((decode) line)) = (fun line => base ((decode) line)) := by
          funext line
          let sourcePorts : M.data.incidence.Definition73AtomBranchPresentationFamily := fun atom =>
            (M.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom atom).symm (presentations atom)
          have separated := M.section14_original_prefix_outside_child parent
            (parentIsRoot.symm ▸ allDescendants) rhoZero (sourcePorts parent) (originalOrder) sourcePorts child
            ⟨edge, via⟩ originalIndex (Nat.lt_of_succ_le beforeRoot) outside ((decode) line)
            ((lineEquiv M.data M.wellFormed child).symm line).2
          exact (Function.update_of_ne separated.2 _ _).trans (Function.update_of_ne separated.1 _ _)
        funext line
        change ((originalSurface) epsilon count priorBound updated (fun earlier => parameters earlier.castSucc)).1.2.1
          ((B).wellFormed.lineEndWellFormed.bottomEndOf ((decode) line)) = _
        rw [congrFun previous line, restricted]

/-- Restricting the original reconstruction before its root gives exactly
the independently constructed child's reconstruction, at its actual
inherited prefix and with its actual original parameter entries. -/
theorem child_surface_bottom {d : ℕ}
    (parentIsRoot : parent = M.section14RootAtom uniqueRoot connected hasAtom)
    (epsilon : ℝ) (count : ℕ) (bound : count ≤ M.data.incidence.atomCount)
    (beforeRoot : count ≤ ((originalOrder).indexOf parent).val)
    (base : M.data.incidence.Line → PhasePoint d)
    (parameters : Fin count → ℝ × (HardSphere.CollisionNormal d × Velocity d)) :
    (fun line => ((originalSurface) epsilon count bound base parameters).1.2.1
      ((B).wellFormed.lineEndWellFormed.bottomEndOf ((decode) line))) =
    (fun line => ((childSurface) epsilon ((selectedCount) count)
      (inheritedPrefixCount_le M.data M.wellFormed child (originalOrder) count)
      (fun line => base ((decode) line))
      (inheritedPrefixParameters M.data M.wellFormed child (originalOrder) count parameters)).1.2.1
        ((CB).wellFormed.lineEndWellFormed.bottomEndOf line)) := by
  apply bottom_prefix_aux M uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
    parent child edge via parentIsRoot epsilon count bound beforeRoot base parameters _ _ rfl
  intro index sourceIndex same
  apply congrArg parameters
  exact Fin.ext same

end
end Boltzmann.Molecule.Section14DescendantNativeCoordinates
