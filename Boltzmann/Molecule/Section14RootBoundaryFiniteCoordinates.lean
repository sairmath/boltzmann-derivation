module

public import Boltzmann.Molecule.Section14RootBoundaryGeometry
public import Boltzmann.Molecule.Definition73AtomLinearization

/-!
# Section 14: original finite coordinates under the paper's root convention

Changing end statuses to the one-fixed-root convention changes neither
the actual parent order nor the four ordered port coordinates. Explicit
equivalences transport these existing finite objects in both directions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical
noncomputable section

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)

local notation "B" => (M.section14RootBoundary uniqueRoot connected hasAtom)

/-- Retagging the ends keeps exactly the same atom enumeration and
parent-order certification, in both directions. -/
def section14RootBoundaryScheduleEquiv : M.data.incidence.Definition73AtomLinearization ≃
    (B).data.incidence.Definition73AtomLinearization where
  toFun schedule :=
    { atomAt := schedule.atomAt
      index_lt_of_precedes := by
        intro child parent before
        apply schedule.index_lt_of_precedes
        exact Relation.TransGen.mono (fun first second step =>
          (M.section14RootBoundary_parent_iff uniqueRoot connected hasAtom first second).mp step) _ _ before }
  invFun schedule :=
    { atomAt := schedule.atomAt
      index_lt_of_precedes := by
        intro child parent before
        apply schedule.index_lt_of_precedes
        exact Relation.TransGen.mono (fun first second step =>
          (M.section14RootBoundary_parent_iff uniqueRoot connected hasAtom first second).mpr step) _ _ before }
  left_inv schedule := by cases schedule; rfl
  right_inv schedule := by cases schedule; rfl

/-- The forward and inverse transports retain the literal atom reader. -/
theorem section14RootBoundaryScheduleEquiv_readers
    (original : M.data.incidence.Definition73AtomLinearization)
    (boundary : (B).data.incidence.Definition73AtomLinearization) :
    (M.section14RootBoundaryScheduleEquiv uniqueRoot connected hasAtom original).atomAt = original.atomAt ∧
      ((M.section14RootBoundaryScheduleEquiv uniqueRoot connected hasAtom).symm boundary).atomAt = boundary.atomAt :=
  ⟨rfl, rfl⟩

private def boundaryPresentation (atom : M.data.incidence.Atom)
    (p : M.data.incidence.Definition73AtomBranchPresentation atom) :
    (B).data.incidence.Definition73AtomBranchPresentation atom where
  bottomFirst := p.bottomFirst
  bottomSecond := p.bottomSecond
  topFirst := p.topFirst
  topSecond := p.topSecond
  bottomFirst_mem := p.bottomFirst_mem
  bottomSecond_mem := p.bottomSecond_mem
  topFirst_mem := p.topFirst_mem
  topSecond_mem := p.topSecond_mem
  bottomFirst_ne_second := p.bottomFirst_ne_second
  topFirst_ne_second := p.topFirst_ne_second
  first_serial := p.first_serial
  second_serial := p.second_serial
  bottom_exhaustive := p.bottom_exhaustive
  top_exhaustive := p.top_exhaustive

private def originalPresentation (atom : M.data.incidence.Atom)
    (p : (B).data.incidence.Definition73AtomBranchPresentation atom) :
    M.data.incidence.Definition73AtomBranchPresentation atom where
  bottomFirst := p.bottomFirst
  bottomSecond := p.bottomSecond
  topFirst := p.topFirst
  topSecond := p.topSecond
  bottomFirst_mem := p.bottomFirst_mem
  bottomSecond_mem := p.bottomSecond_mem
  topFirst_mem := p.topFirst_mem
  topSecond_mem := p.topSecond_mem
  bottomFirst_ne_second := p.bottomFirst_ne_second
  topFirst_ne_second := p.topFirst_ne_second
  first_serial := p.first_serial
  second_serial := p.second_serial
  bottom_exhaustive := p.bottom_exhaustive
  top_exhaustive := p.top_exhaustive

/-- Both transports keep the four literal ordered ports and all serial
incidences. End statuses do not enter an atom presentation. -/
def section14RootBoundaryPresentationEquiv (atom : M.data.incidence.Atom) :
    M.data.incidence.Definition73AtomBranchPresentation atom ≃
      (B).data.incidence.Definition73AtomBranchPresentation atom where
  toFun := boundaryPresentation M uniqueRoot connected hasAtom atom
  invFun := originalPresentation M uniqueRoot connected hasAtom atom
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl

/-- The ordered bottom-owner reader is unchanged by both actual finite
coordinate transports. This includes its original slot order. -/
theorem section14RootBoundaryPresentationEquiv_readers (atom : M.data.incidence.Atom)
    (original : M.data.incidence.Definition73AtomBranchPresentation atom) :
    let p := M.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom atom original
    p.bottomFirst = original.bottomFirst ∧ p.bottomSecond = original.bottomSecond ∧
      p.topFirst = original.topFirst ∧ p.topSecond = original.topSecond :=
  ⟨rfl, rfl, rfl, rfl⟩

end
end Boltzmann.Molecule.LabeledMolecule
