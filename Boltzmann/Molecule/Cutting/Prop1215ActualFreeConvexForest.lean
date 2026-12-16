module

public import Boltzmann.Molecule.Cutting.Prop1215ActualFreeConvexRegions

/-!
# A source forest stays a forest in the actual convex free selection

Use the literal bond embedding for a parent-convex selection, the exact
retained-region atom equivalence, and the original-to-native component
surjection. They bound native bonds and components while preserving the
atom count. The original circuit-rank identity and nonnegativity then
prove the native forest property directly from the original region forest.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- Native internal bonds of a source region inject into its original
internal bonds, preserving their identities and both literal endpoints. -/
theorem q1215_actual_free_convex_region_bond_count_le
    (data : MoleculeData) (wf : data.WellFormed) (hbond : data.incidence.BondOrientationWellFormed)
    (A K : Finset data.incidence.Atom)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen data.incidence.Parent a c → Relation.TransGen data.incidence.Parent c b → c ∈ A) :
    let free := generalCutOutputData data wf A true
    let native := (generalCutOutputData_wellFormed data wf A true).linePathWellFormed.bondOrientation
    let atoms := generalCutOutputAtomEquiv data wf A true
    let region := Finset.univ.filter (fun a => (atoms a).val ∈ K)
    free.incidence.bondNumberWithin native region ≤ data.incidence.bondNumberWithin hbond K := by
  intro free native atoms region
  obtain ⟨bonds, parents, children, _ports⟩ := q1215_actual_free_convex_bond_embedding data wf hbond A convex
  unfold bondNumberWithin
  apply Finset.card_le_card_of_injOn bonds
  · intro b member
    obtain ⟨parent, child⟩ := (free.incidence.mem_bondsWithin native region b).mp member
    apply (data.incidence.mem_bondsWithin hbond K (bonds b)).mpr
    constructor
    · rw [← parents b]
      exact (Finset.mem_filter.mp parent).2
    · rw [← children b]
      exact (Finset.mem_filter.mp child).2
  · intro b _ c _ equal
    exact bonds.injective equal

/-- Original forests supply native forests on every retained region of
the actual convex free output, without a native forest premise. -/
theorem q1215_actual_free_convex_region_forest
    (data : MoleculeData) (wf : data.WellFormed) (hbond : data.incidence.BondOrientationWellFormed)
    (A K : Finset data.incidence.Atom) (inside : K ⊆ A)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen data.incidence.Parent a c → Relation.TransGen data.incidence.Parent c b → c ∈ A)
    (forest : data.incidence.IsForestIn hbond K) :
    let free := generalCutOutputData data wf A true
    let native := (generalCutOutputData_wellFormed data wf A true).linePathWellFormed.bondOrientation
    let atoms := generalCutOutputAtomEquiv data wf A true
    let region := Finset.univ.filter (fun a => (atoms a).val ∈ K)
    free.incidence.IsForestIn native region := by
  intro free native atoms region
  have bonds := q1215_actual_free_convex_region_bond_count_le data wf hbond A K convex
  have components := q1215_actual_free_region_component_count_le data wf A K inside
  have atomsEqual : region.card = K.card := by
    have count := Fintype.card_congr (q1215_actual_free_region_atom_equiv data wf A K inside)
    simpa only [Fintype.card_coe] using count
  have nonnegative := free.incidence.recollisionNumber_nonneg native region
  unfold IsForestIn at forest ⊢
  unfold recollisionNumber at forest nonnegative ⊢
  change free.incidence.bondNumberWithin native region ≤ data.incidence.bondNumberWithin hbond K at bonds
  change free.incidence.bondComponentNumber region ≤ data.incidence.bondComponentNumber K at components
  rw [atomsEqual] at nonnegative ⊢
  omega

end Boltzmann.Molecule.RawIncidence
