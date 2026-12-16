module

public import Boltzmann.Molecule.Cutting.Prop1215ActualFreeConvexRegions
public import Boltzmann.Molecule.Cutting.LayerSelection

/-!
# The actual free band's isolated family charges to the original family

On a parent-convex free selection, the literal region atom equivalence
induces a genuine component equivalence, with an exact component-member
reader. If the target region is also retained, every original bond to it
lifts to a native bond. Consequently a native isolated component charges
to a distinct original isolated component of the same original regions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- Regional components of a convex actual free output correspond
through the exact literal atom equivalence. -/
noncomputable def q1215_actual_free_convex_component_equiv
    (data : MoleculeData) (wf : data.WellFormed)
    (A K : Finset data.incidence.Atom) (inside : K ⊆ A)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen data.incidence.Parent a c →
      Relation.TransGen data.incidence.Parent c b → c ∈ A) :
    let free := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let B := Finset.univ.filter (fun a => (atoms a).val ∈ K)
    free.incidence.BondComponent B ≃ data.incidence.BondComponent K := by
  intro free atoms B
  let equiv := q1215_actual_free_region_atom_equiv data wf A K inside
  let map : free.incidence.BondComponent B → data.incidence.BondComponent K :=
    Quotient.lift (fun a => data.incidence.atomBondComponent K (equiv a)) (by
      intro a b connected
      exact (data.incidence.bondComponentMk_eq_iff K _ _).mpr
        ((q1215_actual_free_convex_region_component_iff data wf A K inside convex a b).mp connected))
  apply Equiv.ofBijective map
  constructor
  · intro c d
    refine Quotient.inductionOn₂ c d ?_
    intro a b equal
    apply (free.incidence.bondComponentMk_eq_iff B a b).mpr
    apply (q1215_actual_free_convex_region_component_iff data wf A K inside convex a b).mpr
    exact (data.incidence.bondComponentMk_eq_iff K (equiv a) (equiv b)).mp equal
  · intro c
    refine Quotient.inductionOn c ?_
    intro a
    refine ⟨free.incidence.atomBondComponent B (equiv.symm a), ?_⟩
    change data.incidence.atomBondComponent K (equiv (equiv.symm a)) = _
    rw [equiv.apply_symm_apply]
    rfl

/-- The component equivalence preserves exact decoded member atoms,
not just component cardinalities. -/
theorem q1215_actual_free_convex_component_members
    (data : MoleculeData) (wf : data.WellFormed)
    (A K : Finset data.incidence.Atom) (inside : K ⊆ A)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen data.incidence.Parent a c →
      Relation.TransGen data.incidence.Parent c b → c ∈ A) :
    let free := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let B := Finset.univ.filter (fun a => (atoms a).val ∈ K)
    let equiv := q1215_actual_free_convex_component_equiv data wf A K inside convex
    ∀ (c : free.incidence.BondComponent B) (a : free.incidence.Atom),
      a ∈ free.incidence.componentOfClass B c ↔
        (atoms a).val ∈ data.incidence.componentOfClass K (equiv c) := by
  intro free atoms B equiv c a
  constructor
  · intro member
    obtain ⟨inB, equal⟩ := (free.incidence.mem_componentOfClass B c a).mp member
    exact (data.incidence.mem_componentOfClass K (equiv c) (atoms a).val).mpr
      ⟨(Finset.mem_filter.mp inB).2, congrArg equiv equal⟩
  · intro member
    obtain ⟨inK, equal⟩ := (data.incidence.mem_componentOfClass K (equiv c) (atoms a).val).mp member
    have inB : a ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, inK⟩
    apply (free.incidence.mem_componentOfClass B c a).mpr
    refine ⟨inB, equiv.injective ?_⟩
    exact equal

/-- The filtered isolated-family count inside the convex actual free
band is paid by the original isolated family on the same source regions. -/
theorem q1215_actual_free_convex_isolated_family_le
    (data : MoleculeData) (wf : data.WellFormed)
    (A K Z : Finset data.incidence.Atom) (regionInside : K ⊆ A) (targetInside : Z ⊆ A)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen data.incidence.Parent a c →
      Relation.TransGen data.incidence.Parent c b → c ∈ A) :
    let free := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let B := Finset.univ.filter (fun a => (atoms a).val ∈ K)
    let W := Finset.univ.filter (fun a => (atoms a).val ∈ Z)
    free.incidence.layerSelectionIsolatedComponentNumber B W ≤
      data.incidence.layerSelectionIsolatedComponentNumber K Z := by
  intro free atoms B W
  let equiv := q1215_actual_free_convex_component_equiv data wf A K regionInside convex
  unfold layerSelectionIsolatedComponentNumber
  apply Finset.card_le_card_of_injOn equiv
  · intro c member
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro x xMember y yMember adjacent
    have xInside := data.incidence.componentOfClass_subset K (equiv c) xMember
    let a := atoms.symm ⟨x, decide_eq_true (regionInside xInside)⟩
    let b := atoms.symm ⟨y, decide_eq_true (targetInside yMember)⟩
    have aEq : (atoms a).val = x := congrArg Subtype.val (atoms.apply_symm_apply _)
    have bEq : (atoms b).val = y := congrArg Subtype.val (atoms.apply_symm_apply _)
    have aMember : a ∈ free.incidence.componentOfClass B c :=
      (q1215_actual_free_convex_component_members data wf A K regionInside convex c a).mpr
        (aEq.symm ▸ xMember)
    have bMember : b ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, bEq.symm ▸ yMember⟩
    have original : data.incidence.BondAdjacent (atoms a).val (atoms b).val := by
      rw [aEq, bEq]
      exact adjacent
    have native : free.incidence.BondAdjacent a b := original.elim
      (fun h => Or.inl (q1215_actual_free_parent_lift data wf A a b h))
      (fun h => Or.inr (q1215_actual_free_parent_lift data wf A b a h))
    exact (Finset.mem_filter.mp member).2 a aMember b bMember native
  · intro c _ d _ equal
    exact equiv.injective equal

end Boltzmann.Molecule.RawIncidence
