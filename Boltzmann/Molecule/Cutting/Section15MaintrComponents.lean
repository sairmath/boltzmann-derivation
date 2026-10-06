module

public import Boltzmann.Molecule.Cutting.Section15Select2Connected

/-!
# Section 15: the actual connected components used in MAINTR step (2)

Locked source: arXiv:2408.07818v3, Definition 15.9 Option 2(2), page 184.
The components are the existing original bond-component fibers of the live
base, not a cardinality-based replacement carrier. Their chosen list has
no repetitions, covers the live base, and has no bonds between distinct
members. The list fixes an allowed processing order only; no equality of
independently chosen SELECT2 executions is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A fixed order of the actual original connected components of the live base. -/
def section15MaintrComponents (M : RawIncidence) (base : Finset M.Atom) :
    List (Finset M.Atom) := (M.section15Select2Initial base).toList

@[simp] theorem mem_section15MaintrComponents (M : RawIncidence)
    (base C : Finset M.Atom) :
    C ∈ M.section15MaintrComponents base ↔ C ∈ M.section15Select2Initial base := by
  simp only [section15MaintrComponents, Finset.mem_toList]

theorem section15MaintrComponents_nodup (M : RawIncidence) (base : Finset M.Atom) :
    (M.section15MaintrComponents base).Nodup := Finset.nodup_toList _

/-- Each listed component consists of literal surviving base atoms. -/
theorem section15MaintrComponent_subset (M : RawIncidence) {base C : Finset M.Atom}
    (member : C ∈ M.section15MaintrComponents base) : C ⊆ base := by
  rw [M.mem_section15MaintrComponents] at member
  have subset := M.section15Select2_member_subset_support member
  rwa [M.section15Select2Initial_support] at subset

/-- Each listed set is nonempty and connected inside its own original carrier. -/
theorem section15MaintrComponent_connected (M : RawIncidence) {base C : Finset M.Atom}
    (member : C ∈ M.section15MaintrComponents base) : M.Section15Select2Connected C :=
  M.section15Select2Initial_connected base ((M.mem_section15MaintrComponents base C).mp member)

/-- Distinct listed components are disjoint original atom sets. -/
theorem section15MaintrComponents_disjoint (M : RawIncidence) {base C D : Finset M.Atom}
    (first : C ∈ M.section15MaintrComponents base)
    (second : D ∈ M.section15MaintrComponents base) (different : C ≠ D) : Disjoint C D :=
  M.section15Select2Initial_pairwise_disjoint base
    ((M.mem_section15MaintrComponents base C).mp first)
    ((M.mem_section15MaintrComponents base D).mp second) different

/-- The listed components cover precisely the live base. -/
theorem section15MaintrComponents_cover (M : RawIncidence) (base : Finset M.Atom) :
    (M.section15MaintrComponents base).toFinset.biUnion id = base := by
  simpa only [section15MaintrComponents, Finset.toList_toFinset, section15Select2Support] using
    M.section15Select2Initial_support base

/-- No original bond joins different components of the live base. -/
theorem section15MaintrComponents_no_bond (M : RawIncidence) {base C D : Finset M.Atom}
    (first : C ∈ M.section15MaintrComponents base)
    (second : D ∈ M.section15MaintrComponents base) (different : C ≠ D)
    {a b : M.Atom} (inC : a ∈ C) (inD : b ∈ D) : ¬ M.BondAdjacent a b := by
  rw [M.mem_section15MaintrComponents] at first second
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp first
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp second
  obtain ⟨ha, _, ac⟩ := Finset.mem_filter.mp inC
  obtain ⟨hb, _, bd⟩ := Finset.mem_filter.mp inD
  intro adjacent
  have ab : M.atomBondComponent base ⟨a, ha⟩ = M.atomBondComponent base ⟨b, hb⟩ :=
    (M.bondComponentMk_eq_iff base _ _).mpr (Relation.EqvGen.rel _ _ adjacent)
  have same : M.atomBondComponent base c = M.atomBondComponent base d :=
    ac.symm.trans (ab.trans bd)
  apply different
  ext n
  simp only [section15Select2SeedComponent, Finset.mem_filter, same]

end
end Boltzmann.Molecule.RawIncidence
