module

public import Boltzmann.Molecule.Section14NativeTreeParameterSplit
public import Boltzmann.Molecule.Section14DescendantNativeCoordinates

/-! # Proposition 14.4: exact actual child parameter families after the native split -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical BackwardPrefixSuccessor BackwardPrefixBase
open scoped ENNReal BigOperators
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

local notation "R" => M.section14RootAtom uniqueRoot connected hasAtom
local notation "originalOrder" => Equiv.symm (M.section14RootBoundaryScheduleEquiv uniqueRoot connected hasAtom) schedule
local notation "rootPorts" => Equiv.symm (M.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom (R)) (presentations (R))
local notation "childAt" => M.section14OriginalChildAtSlot (R) (rootPorts)
local notation "childAtoms" => M.section14OriginalChildDescendants (R) (rootPorts)

/-- After the actual native root/children parameter split, every actual
child schedule entry reads only its own original branch family. This
produces the parameter independence used in the child integrals. -/
theorem section14NativeTreeParameterSplit_child_readers
    (rootParameters : Parameters)
    (branches : ∀ slot : Fin 2,
      {atom : M.data.incidence.Atom // atom ∈ (childAtoms) slot} → Parameters)
    (slot : Fin 2) (child : M.data.incidence.Atom)
    (occupied : (childAt) slot = some child)
    (index : Fin (Section14DescendantSubmolecule.molecule M.data M.wellFormed child).incidence.atomCount) :
    let retained := (Section14DescendantSubmolecule.atomEquiv M.data M.wellFormed child).symm
      ((Section14DescendantSubmolecule.inheritedSchedule M.data M.wellFormed child (originalOrder)).atomAt index)
    let original := (M.section14NativeTreeParameterSplit (R) allDescendants rhoZero (rootPorts) (originalOrder) d).symm
      (rootParameters, (branches 0, branches 1))
    original (Section14DescendantNativeCoordinates.childIndex M uniqueRoot connected hasAtom child schedule index) =
      branches slot ⟨retained.val, by
        simpa only [section14OriginalChildDescendants, occupied] using retained.property⟩ := by
  let retained := (Section14DescendantSubmolecule.atomEquiv M.data M.wellFormed child).symm
    ((Section14DescendantSubmolecule.inheritedSchedule M.data M.wellFormed child (originalOrder)).atomAt index)
  let original := (M.section14NativeTreeParameterSplit (R) allDescendants rhoZero (rootPorts) (originalOrder) d).symm
    (rootParameters, (branches 0, branches 1))
  have position := congrArg (originalOrder).indexOf
    (Section14DescendantSubmolecule.inheritedSchedule_read M.data M.wellFormed child (originalOrder) index)
  rw [(originalOrder).indexOf_atomAt] at position
  change Section14DescendantNativeCoordinates.childIndex M uniqueRoot connected hasAtom child schedule index =
    (originalOrder).indexOf retained.val at position
  have readers := M.section14NativeTreeParameterSplit_inverse_readers (R) allDescendants rhoZero (rootPorts)
    (originalOrder) d (rootParameters, (branches 0, branches 1))
  fin_cases slot
  · change (childAt) 0 = some child at occupied
    let branchAtom : {atom : M.data.incidence.Atom // atom ∈ (childAtoms) 0} :=
      ⟨retained.val, by simpa only [section14OriginalChildDescendants, occupied] using retained.property⟩
    have entry := congrFun (congrArg (fun point => point.2.1) readers) branchAtom
    exact (congrArg original position).trans entry
  · change (childAt) 1 = some child at occupied
    let branchAtom : {atom : M.data.incidence.Atom // atom ∈ (childAtoms) 1} :=
      ⟨retained.val, by simpa only [section14OriginalChildDescendants, occupied] using retained.property⟩
    have entry := congrFun (congrArg (fun point => point.2.2) readers) branchAtom
    exact (congrArg original position).trans entry

end
end Boltzmann.Molecule.LabeledMolecule
