module

public import Boltzmann.Molecule.Section14OriginalTreeSurfaceRealization
public import Boltzmann.Molecule.Section14OriginalBranchLines

/-!
# Proposition 14.4: original particle lines untouched by a prefix

The existing surface reconstruction preserves the bottom phase of any
line outside all visited owner pairs. In particular, a missing root child
is exactly the unchanged one-particle leaf before the root step.
-/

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

/-- A line outside every actually visited owner pair retains its exact
background phase in the original reconstructed bottom tuple. -/
theorem section14OriginalTreeSurfaceRealization_untouched_bottom (epsilon : ℝ)
    (count : ℕ) (bound : count ≤ M.data.incidence.atomCount)
    (base : Lines) (parameters : Fin count → Parameters) (line : M.data.incidence.Line)
    (untouched : ∀ index : Fin count,
      line ≠ (actualBottomOwnerPair schedule presentations ⟨index.val, Nat.lt_of_lt_of_le index.isLt bound⟩).1 ∧
      line ≠ (actualBottomOwnerPair schedule presentations ⟨index.val, Nat.lt_of_lt_of_le index.isLt bound⟩).2) :
    (M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations epsilon count bound base parameters).1.2.1
        ((B).wellFormed.lineEndWellFormed.bottomEndOf line) = base line := by
  induction count generalizing base with
  | zero =>
      exact congrArg base ((B).wellFormed.linePathWellFormed.lineEnds.lineEquivBottomEnd.symm_apply_apply line)
  | succ count ih =>
      let index : Fin M.data.incidence.atomCount := ⟨count, Nat.lt_of_succ_le bound⟩
      let owners := actualBottomOwnerPair schedule presentations index
      let draw := section14AngularSurfaceDraw ((B).data.incidence.atomKind (schedule.atomAt index))
        (M.section14OriginalTreeAnchorSlot uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index)
        epsilon (base (M.section14OriginalTreeAnchorLine uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index))
        (parameters (Fin.last count))
      let updated := Function.update (Function.update base owners.1 draw.2.1.2.1) owners.2 draw.2.1.2.2
      have previous := ih (Nat.le_trans (Nat.le_succ count) bound) updated
        (fun earlier => parameters earlier.castSucc) (fun earlier => untouched earlier.castSucc)
      change (M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations epsilon count (Nat.le_trans (Nat.le_succ count) bound) updated
        (fun earlier => parameters earlier.castSucc)).1.2.1
          ((B).wellFormed.lineEndWellFormed.bottomEndOf line) = base line
      rw [previous]
      exact (Function.update_of_ne (untouched (Fin.last count)).2 _ _).trans
        (Function.update_of_ne (untouched (Fin.last count)).1 _ _)

/-- Every original prefix before the root leaves an absent child at its
one original background particle phase. No atomless-branch input law is assumed. -/
theorem section14OriginalTreeSurfaceRealization_absent_child (epsilon : ℝ)
    (count : ℕ) (bound : count ≤ M.data.incidence.atomCount)
    (beforeRoot : count ≤ (schedule.indexOf (M.section14RootAtom uniqueRoot connected hasAtom)).val)
    (base : Lines) (parameters : Fin count → Parameters)
    (rootPresentation : M.data.incidence.Definition73AtomBranchPresentation
      (M.section14RootAtom uniqueRoot connected hasAtom))
    (slot : Fin 2)
    (absent : M.section14OriginalChildAtSlot (M.section14RootAtom uniqueRoot connected hasAtom) rootPresentation slot = none) :
    let line := M.data.incidence.lineOfEdge (M.data.incidence.portEdge
      (if slot = 0 then rootPresentation.bottomFirst else rootPresentation.bottomSecond))
    (M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations epsilon count bound base parameters).1.2.1
        ((B).wellFormed.lineEndWellFormed.bottomEndOf line) = base line := by
  apply M.section14OriginalTreeSurfaceRealization_untouched_bottom uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations epsilon count bound base parameters
  intro earlier
  let index : Fin M.data.incidence.atomCount := ⟨earlier.val, Nat.lt_of_lt_of_le earlier.isLt bound⟩
  let line := M.data.incidence.lineOfEdge (M.data.incidence.portEdge
    (if slot = 0 then rootPresentation.bottomFirst else rootPresentation.bottomSecond))
  have notOwner (port : (B).data.incidence.Port)
      (member : port ∈ (B).data.incidence.bottomPortsAt (schedule.atomAt index)) :
      line ≠ M.data.incidence.lineOfEdge (M.data.incidence.portEdge port) := by
    intro equal
    have atomEqual := M.section14_absent_child_line_only_root
      (M.section14RootAtom uniqueRoot connected hasAtom) allDescendants rootPresentation slot absent
      (schedule.atomAt index)
      ⟨port, (((B).data.incidence.mem_bottomPortsAt _ _).mp member).1, equal.symm⟩
    have positions := congrArg (fun atom => (schedule.indexOf atom).val) atomEqual
    have indexValue := congrArg Fin.val (schedule.indexOf_atomAt index)
    have impossible := indexValue.symm.trans positions
    change earlier.val = (schedule.indexOf (M.section14RootAtom uniqueRoot connected hasAtom)).val at impossible
    have less := earlier.isLt
    omega
  exact ⟨notOwner (presentations (schedule.atomAt index)).bottomFirst
      (presentations (schedule.atomAt index)).bottomFirst_mem,
    notOwner (presentations (schedule.atomAt index)).bottomSecond
      (presentations (schedule.atomAt index)).bottomSecond_mem⟩

end
end Boltzmann.Molecule.LabeledMolecule
