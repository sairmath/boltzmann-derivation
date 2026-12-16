module

public import Boltzmann.Molecule.Cutting.Prop1215ActualFreeConvexRegions
public import Boltzmann.Molecule.Cutting.Prop1215ActualFreeVTransport
public import Boltzmann.Molecule.Cutting.ForestUnion

/-!
# Original component attachments transfer to the actual free band

The original-to-native V transport gives existence of a joining bond for
every decoded component. For uniqueness, reflect each native crossing bond
through the literal convex bond embedding and reflect the component path.
Original unique attachment then identifies the two original bonds, hence
the same two native bonds. No native attachment certificate is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- Original component attachments lift to the exact native regions. -/
theorem q1215_actual_free_component_attachments
    (data : MoleculeData) (wf : data.WellFormed) (hbond : data.incidence.BondOrientationWellFormed)
    (A K Z : Finset data.incidence.Atom) (insideK : K ⊆ A) (insideZ : Z ⊆ A)
    (attached : ∀ y (hy : y ∈ K),
      (data.incidence.udBondsBetween hbond (data.incidence.componentOfAtomIn K ⟨y, hy⟩) Z).Nonempty) :
    let free := generalCutOutputData data wf A true
    let native := (generalCutOutputData_wellFormed data wf A true).linePathWellFormed.bondOrientation
    let atoms := generalCutOutputAtomEquiv data wf A true
    let B := Finset.univ.filter (fun a => (atoms a).val ∈ K)
    let W := Finset.univ.filter (fun a => (atoms a).val ∈ Z)
    ∀ y (hy : y ∈ B),
      (free.incidence.udBondsBetween native (free.incidence.componentOfAtomIn B ⟨y, hy⟩) W).Nonempty := by
  intro free native atoms B W y hy
  have original := (Finset.mem_filter.mp hy).2
  have inV : (atoms y).val ∈ data.incidence.definition1214V hbond K Z :=
    (data.incidence.ud_mem_definition1214V hbond K Z (atoms y).val).mpr
      ⟨original, attached (atoms y).val original⟩
  have nativeV := q1215_actual_free_definition1214V_forward data wf hbond A K Z insideK insideZ y inV
  exact ((free.incidence.ud_mem_definition1214V native B W y).mp nativeV).2

/-- Original unique attachment reflects through the same actual convex
bond embedding and component readers; native crossing bonds stay unique. -/
theorem q1215_actual_free_convex_unique_attachment
    (data : MoleculeData) (wf : data.WellFormed) (hbond : data.incidence.BondOrientationWellFormed)
    (A K Z : Finset data.incidence.Atom) (insideK : K ⊆ A) (apart : Disjoint K Z)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen data.incidence.Parent a c → Relation.TransGen data.incidence.Parent c b → c ∈ A)
    (unique : data.incidence.ForestUnionUniqueAttachment hbond K Z) :
    let free := generalCutOutputData data wf A true
    let native := (generalCutOutputData_wellFormed data wf A true).linePathWellFormed.bondOrientation
    let atoms := generalCutOutputAtomEquiv data wf A true
    let B := Finset.univ.filter (fun a => (atoms a).val ∈ K)
    let W := Finset.univ.filter (fun a => (atoms a).val ∈ Z)
    free.incidence.ForestUnionUniqueAttachment native B W := by
  intro free native atoms B W
  let M := data.incidence
  obtain ⟨bonds, parents, children, _ports⟩ := q1215_actual_free_convex_bond_embedding data wf hbond A convex
  have nativeApart : Disjoint B W := by
    apply Finset.disjoint_left.mpr
    intro a first last
    exact Finset.disjoint_left.mp apart (Finset.mem_filter.mp first).2 (Finset.mem_filter.mp last).2
  have lift (e : free.incidence.BondEdge) (member : e ∈ free.incidence.forestUnionCrossing native B W) :
      bonds e ∈ M.forestUnionCrossing hbond K Z ∧
        (atoms (free.incidence.forestUnionSideAtom native B e)).val = M.forestUnionSideAtom hbond K (bonds e) := by
    rcases (free.incidence.forestUnion_mem_crossing_iff native nativeApart e).mp member with
      ⟨parent, child⟩ | ⟨parent, child⟩
    · have originalParent : hbond.parentAtom (bonds e) ∈ K :=
        parents e ▸ (Finset.mem_filter.mp parent).2
      have originalChild : hbond.childAtom (bonds e) ∈ Z :=
        children e ▸ (Finset.mem_filter.mp child).2
      refine ⟨(M.forestUnion_mem_crossing_iff hbond apart (bonds e)).mpr
        (Or.inl ⟨originalParent, originalChild⟩), ?_⟩
      rw [free.incidence.forestUnion_sideAtom_of_mem native B parent,
        M.forestUnion_sideAtom_of_mem hbond K originalParent]
      exact parents e
    · have originalParent : hbond.parentAtom (bonds e) ∈ Z :=
        parents e ▸ (Finset.mem_filter.mp parent).2
      have originalChild : hbond.childAtom (bonds e) ∈ K :=
        children e ▸ (Finset.mem_filter.mp child).2
      refine ⟨(M.forestUnion_mem_crossing_iff hbond apart (bonds e)).mpr
        (Or.inr ⟨originalParent, originalChild⟩), ?_⟩
      rw [free.incidence.forestUnion_sideAtom_of_not_mem native B
        (Finset.disjoint_right.mp nativeApart parent),
        M.forestUnion_sideAtom_of_not_mem hbond K (Finset.disjoint_right.mp apart originalParent)]
      exact children e
  intro e₁ member₁ e₂ member₂ h₁ h₂ connected
  obtain ⟨original₁, equal₁⟩ := lift e₁ member₁
  obtain ⟨original₂, equal₂⟩ := lift e₂ member₂
  have present₁ : M.forestUnionSideAtom hbond K (bonds e₁) ∈ K :=
    equal₁ ▸ (Finset.mem_filter.mp h₁).2
  have present₂ : M.forestUnionSideAtom hbond K (bonds e₂) ∈ K :=
    equal₂ ▸ (Finset.mem_filter.mp h₂).2
  apply bonds.injective
  apply unique (bonds e₁) original₁ (bonds e₂) original₂ present₁ present₂
  have originalPath := (q1215_actual_free_convex_region_component_iff data wf A K insideK convex
    ⟨_, h₁⟩ ⟨_, h₂⟩).mp connected
  change M.SameBondComponentWithin K
    ⟨(atoms (free.incidence.forestUnionSideAtom native B e₁)).val, _⟩
    ⟨(atoms (free.incidence.forestUnionSideAtom native B e₂)).val, _⟩ at originalPath
  simpa only [equal₁, equal₂] using originalPath

end Boltzmann.Molecule.RawIncidence
