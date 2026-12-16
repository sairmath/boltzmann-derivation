module

public import Boltzmann.Estimates.Prop1217ActualOriginalForestUpShapes
public import Boltzmann.Molecule.Cutting.Prop1215ThreeB

/-!
# Original attachments pay the retained forest's full-component budget

The actual forest-UP budget counts original ambient components wholly
contained in the retained set. If that set lies in Y union the upper
fiber and each original Y component has a bond to the upper fiber, every
counted ambient component meets that original fiber. Distinct ambient
components cannot meet the same upper component. This is an actual
injection, without a supplied terminal-component count or no-splitting axiom.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private theorem carrier_iff {M : RawIncidence} (A : Finset M.Atom)
    (c : M.BondComponent A) (a : M.Atom) :
    a ∈ M.toyBondComponentAtoms A c ↔ a ∈ M.componentOfClass A c := by
  rw [M.mem_componentOfClass]
  simp only [toyBondComponentAtoms, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨b, equal, rfl⟩
    exact ⟨b.property, equal⟩
  · rintro ⟨alive, equal⟩
    exact ⟨⟨a, alive⟩, equal, rfl⟩

/-- Original Y-component attachments inject all retained ambient full
components into original base components. Subsets after arbitrary actual
sweeps are allowed; no claim that a sweep preserves base connectivity is needed. -/
theorem q1217_contained_full_components_le_attached_base
    {M : RawIncidence} (hbond : M.BondOrientationWellFormed)
    (Y U S : Finset M.Atom) (inside : S ⊆ Y ∪ U)
    (attached : ∀ a (member : a ∈ Y),
      (M.udBondsBetween hbond (M.componentOfAtomIn Y ⟨a, member⟩) U).Nonempty) :
    (Finset.univ.filter (fun c : M.BondComponent Finset.univ =>
      (∀ a ∈ M.toyBondComponentAtoms Finset.univ c, M.degreeIn Finset.univ a = 4) ∧
        M.toyBondComponentAtoms Finset.univ c ⊆ S)).card ≤ M.bondComponentNumber U := by
  apply M.tb15Card_le_bondComponentNumber
  · intro c selected
    let a := M.bondComponentRepresentative Finset.univ c
    have inClass : a.val ∈ M.componentOfClass Finset.univ c :=
      (M.mem_componentOfClass Finset.univ c a.val).mpr ⟨a.property, Quotient.out_eq c⟩
    have retained : a.val ∈ S := (Finset.mem_filter.mp selected).2.2
      ((carrier_iff Finset.univ c a.val).mpr inClass)
    rcases Finset.mem_union.mp (inside retained) with inY | inU
    · obtain ⟨bond, link⟩ := attached a.val inY
      obtain ⟨x, inComponent, u, inUpper, via⟩ := M.ud_bondBetween_of_mem_udBondsBetween hbond link
      obtain ⟨_inY, joined⟩ := (M.mem_componentOfAtomIn Y ⟨a.val, inY⟩ x).mp inComponent
      have original := M.forestUnion_sameBondComponentWithin_mono (Finset.subset_univ Y) joined
      have adjacent : M.BondAdjacent u x := by
        rcases via with parent | child
        · exact Or.inr ⟨bond.val, parent⟩
        · exact Or.inl ⟨bond.val, child⟩
      have path : M.SameBondComponentWithin Finset.univ ⟨u, Finset.mem_univ _⟩ a :=
        Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ adjacent) original
      refine ⟨u, inUpper, (M.mem_componentOfClass Finset.univ c u).mpr ⟨Finset.mem_univ _, ?_⟩⟩
      exact ((M.bondComponentMk_eq_iff Finset.univ _ _).mpr path).trans (Quotient.out_eq c)
    · exact ⟨a.val, inU, inClass⟩
  · intro c₁ _ c₂ _ a₁ a₂ h₁ h₂ first second joined
    obtain ⟨alive₁, class₁⟩ := (M.mem_componentOfClass Finset.univ c₁ a₁).mp first
    obtain ⟨alive₂, class₂⟩ := (M.mem_componentOfClass Finset.univ c₂ a₂).mp second
    rw [← class₁, ← class₂]
    exact (M.bondComponentMk_eq_iff Finset.univ ⟨a₁, alive₁⟩ ⟨a₂, alive₂⟩).mpr
      (M.forestUnion_sameBondComponentWithin_mono (Finset.subset_univ U) joined)

end Boltzmann.HardSphere
