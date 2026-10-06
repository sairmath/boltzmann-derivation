module

public import Boltzmann.Molecule.Section14NativeTreeParameterSplit
public import Boltzmann.Molecule.Section14DescendantSchedule

/-!
# Proposition 14.4: original branch families have the actual child native law

The actual inherited child schedule and actual atom bijection reindex the
occupied original branch family into the native finite family of the
independently constructed child, with coefficient one.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical MeasureTheory
open scoped ENNReal
noncomputable section

variable (M : LabeledMolecule) (root : M.data.incidence.Atom)
    (presentation : M.data.incidence.Definition73AtomBranchPresentation root)
    (schedule : M.data.incidence.Definition73AtomLinearization)
    (slot : Fin 2) (child : M.data.incidence.Atom)
    (occupied : M.section14OriginalChildAtSlot root presentation slot = some child)

local notation "Branch" => {atom : M.data.incidence.Atom // atom ∈ M.section14OriginalChildDescendants root presentation slot}
local notation "childCount" => RawIncidence.atomCount (MoleculeData.incidence (Section14DescendantSubmolecule.molecule M.data M.wellFormed child))

private def branchAtomEquiv : Fin (childCount) ≃ Branch :=
  ((Section14DescendantSubmolecule.inheritedSchedule M.data M.wellFormed child schedule).atomAt.trans
    (Section14DescendantSubmolecule.atomEquiv M.data M.wellFormed child).symm).trans
    (Equiv.subtypeEquivRight (fun atom => by simp only [section14OriginalChildDescendants, occupied]))

variable (d : ℕ)
local notation "Parameters" => ℝ × (HardSphere.CollisionNormal d × Velocity d)
local notation "mu" => Measure.prod (volume : Measure ℝ) (Measure.prod (HardSphere.collisionSphereMeasure d) (volume : Measure (Velocity d)))

/-- The actual original occupied branch parameters in the independent
child's own inherited finite order. -/
def section14ActualBranchParameterEquiv : (Branch → Parameters) ≃ᵐ (Fin (childCount) → Parameters) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Branch => Parameters)
    (branchAtomEquiv M root presentation schedule slot child occupied)).symm

/-- Every native child entry reads its actual original retained atom. -/
theorem section14ActualBranchParameterEquiv_read
    (values : Branch → Parameters) (index : Fin (childCount)) :
    let retained := (Section14DescendantSubmolecule.atomEquiv M.data M.wellFormed child).symm
      ((Section14DescendantSubmolecule.inheritedSchedule M.data M.wellFormed child schedule).atomAt index)
    M.section14ActualBranchParameterEquiv root presentation schedule slot child occupied d values index =
      values ⟨retained.val, by
        simpa only [section14OriginalChildDescendants, occupied] using retained.property⟩ := rfl

/-- The original occupied branch product measure is exactly the actual
independent child's native angular product measure. -/
theorem measurePreserving_section14ActualBranchParameterEquiv :
    MeasurePreserving (M.section14ActualBranchParameterEquiv root presentation schedule slot child occupied d)
      (Measure.pi (fun _ : Branch => mu)) (Measure.pi (fun _ : Fin (childCount) => mu)) := by
  letI : SigmaFinite (mu) := inferInstance
  exact (measurePreserving_piCongrLeft (fun _ : Branch => mu)
    (branchAtomEquiv M root presentation schedule slot child occupied)).symm

/-- Reindexing an actual independent child signed integral introduces no
factor and retains its complete native parameter test. -/
theorem section14ActualBranchParameterEquiv_integral
    (Q : (Fin (childCount) → Parameters) → ℝ) :
    (∫ values, Q (M.section14ActualBranchParameterEquiv root presentation schedule slot child occupied d values)
      ∂Measure.pi (fun _ : Branch => mu)) =
      ∫ parameters, Q parameters ∂Measure.pi (fun _ : Fin (childCount) => mu) :=
  (M.measurePreserving_section14ActualBranchParameterEquiv root presentation schedule slot child occupied d).integral_comp' Q

end
end Boltzmann.Molecule.LabeledMolecule
