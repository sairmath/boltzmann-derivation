module

public import Boltzmann.Molecule.Section14TreeIsoChildIncidence
public import Boltzmann.Molecule.Section14RootChildClassEquality

/-! # Proposition 14.4: the original root/child descriptor is representative independent -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical
noncomputable section

private theorem sigma_class_eq_of_iso {n m : ℕ} {M N : LabeledMolecule}
    (source : Section14DescendantTree n M) (target : Section14DescendantTree m N)
    (iso : LabeledMoleculeIso M N) :
    (⟨n, Quotient.mk (representativeSetoid (Section14DescendantTree n)) ⟨M, source⟩⟩ :
      Σ k, Section14DescendantTreeClass k) =
      ⟨m, Quotient.mk (representativeSetoid (Section14DescendantTree m)) ⟨N, target⟩⟩ := by
  have counts : M.data.incidence.atomCount = N.data.incidence.atomCount := by
    simpa only [Identity.card] using Fintype.card_congr iso.dataIso.incidenceIso.atomEquiv
  have orders : n = m := source.atomCount.symm.trans (counts.trans target.atomCount)
  cases orders
  exact congrArg (Sigma.mk n) (Quotient.sound (show LabeledMoleculeEquivalent M N from ⟨iso⟩))

namespace Section14DescendantTree
variable {n m : ℕ} {M N : LabeledMolecule}
  (source : Section14DescendantTree n M) (target : Section14DescendantTree m N)
  (iso : LabeledMoleculeIso M N)

local notation "R" => M.section14RootAtom source.uniqueRoot source.connected source.hasAtom
local notation "Q" => N.section14RootAtom target.uniqueRoot target.connected target.hasAtom

include iso

/-- Original Definition 3.3 equivalence preserves each actual ordered
child class, by the induced complete original child isomorphism. -/
theorem rootBranchClass_iso (slot : Fin 2) : source.rootBranchClass slot = target.rootBranchClass slot := by
  cases occupied : M.section14OriginalChildAtSlot (R) source.rootPresentation slot with
  | none =>
      have mapped := source.root_child_map target iso slot
      rw [occupied] at mapped
      exact ((source.rootBranchClass_none_iff slot).mpr occupied).trans
        ((target.rootBranchClass_none_iff slot).mpr mapped.symm).symm
  | some child =>
      have otherOccupied := source.root_child_occupied_map target iso slot child occupied
      rw [source.rootBranchClass_some slot child occupied,
        target.rootBranchClass_some slot (iso.dataIso.incidenceIso.atomEquiv child) otherOccupied]
      exact congrArg some (sigma_class_eq_of_iso
        (source.rootChildMolecule_member slot child occupied)
        (target.rootChildMolecule_member slot (iso.dataIso.incidenceIso.atomEquiv child) otherOccupied)
        (Section14TreeIsoChildIncidence.labeledIso source target iso slot child occupied))

/-- The full original C/O root and ordered child-class descriptor is
unchanged by every original Definition 3.3 representative change. -/
theorem rootSplit_iso : source.rootSplit = target.rootSplit := by
  apply Prod.ext
  · have roots := iso.section14RootAtom_map source.uniqueRoot target.uniqueRoot source.connected target.connected
      source.hasAtom target.hasAtom
    exact ((congrArg N.data.incidence.atomKind roots).symm.trans
      (iso.dataIso.incidenceIso.atomKind_map (R))).symm
  · exact Prod.ext (source.rootBranchClass_iso target iso 0) (source.rootBranchClass_iso target iso 1)

end Section14DescendantTree

/-- The original quotient's selected representative has exactly the same
root data as any given original representative of that class. -/
theorem section14TreeClassRootSplit_mk {n : ℕ} {M : LabeledMolecule}
    (tree : Section14DescendantTree n M) :
    section14TreeClassRootSplit (Quotient.mk (representativeSetoid (Section14DescendantTree n)) ⟨M, tree⟩) =
      tree.rootSplit := by
  let q : Section14DescendantTreeClass n := Quotient.mk _ ⟨M, tree⟩
  have equivalent : LabeledMoleculeEquivalent q.out.1 M := Quotient.exact (Quotient.out_eq q)
  obtain ⟨iso⟩ := equivalent
  exact q.out.2.rootSplit_iso tree iso

end
end Boltzmann.Molecule
