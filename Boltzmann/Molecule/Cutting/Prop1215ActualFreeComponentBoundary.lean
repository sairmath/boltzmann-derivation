module

public import Boltzmann.Molecule.Cutting.Prop1215ActualFreeGCount

/-!
# A specified original component and its boundary in the actual free band

The exact component equivalence is used in the original-to-native
direction. The resulting component retains every literal atom reader and
the exact number of bonds to a retained target. This transports goodness
for the specified source component without choosing another source bond.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- Every specified original component has a native component with exact
literal member decoding and the same original boundary count. -/
theorem q1215_actual_free_component_boundary_reader
    (data : MoleculeData) (wf : data.WellFormed) (hbond : data.incidence.BondOrientationWellFormed)
    (A D W : Finset data.incidence.Atom) (insideD : D ⊆ A) (insideW : W ⊆ A)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen data.incidence.Parent a c → Relation.TransGen data.incidence.Parent c b → c ∈ A) :
    let free := generalCutOutputData data wf A true
    let native := (generalCutOutputData_wellFormed data wf A true).linePathWellFormed.bondOrientation
    let atoms := generalCutOutputAtomEquiv data wf A true
    let B := Finset.univ.filter (fun a => (atoms a).val ∈ D)
    let V := Finset.univ.filter (fun a => (atoms a).val ∈ W)
    ∀ c : data.incidence.BondComponent D, ∃ d : free.incidence.BondComponent B,
      (∀ a, a ∈ free.incidence.componentOfClass B d ↔
        (atoms a).val ∈ data.incidence.componentOfClass D c) ∧
      (free.incidence.udBondsBetween native (free.incidence.componentOfClass B d) V).card =
        (data.incidence.udBondsBetween hbond (data.incidence.componentOfClass D c) W).card := by
  intro free native atoms B V c
  let equiv := q1215_actual_free_convex_component_equiv data wf A D insideD convex
  let d := equiv.symm c
  have members (a : free.incidence.Atom) : a ∈ free.incidence.componentOfClass B d ↔
      (atoms a).val ∈ data.incidence.componentOfClass D c := by
    have reader := q1215_actual_free_convex_component_members data wf A D insideD convex d a
    change a ∈ free.incidence.componentOfClass B d ↔
      (atoms a).val ∈ data.incidence.componentOfClass D (equiv (equiv.symm c)) at reader
    simpa only [equiv.apply_symm_apply] using reader
  refine ⟨d, members, ?_⟩
  have componentEq : free.incidence.componentOfClass B d =
      Finset.univ.filter (fun a => (atoms a).val ∈ data.incidence.componentOfClass D c) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact members a
  rw [componentEq]
  exact q1215_actual_free_convex_boundary_count data wf hbond A (data.incidence.componentOfClass D c) W
    ((data.incidence.componentOfClass_subset D c).trans insideD) insideW convex

end Boltzmann.Molecule.RawIncidence
