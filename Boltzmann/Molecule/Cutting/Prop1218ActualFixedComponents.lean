module

public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedBondRange
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedPartition
public import Boltzmann.Molecule.Cutting.Prop1218PostCutComponents

/-!
# Actual retained connectivity is original post-cut connectivity

Use exactly the original bonds whose segments remain intact. Native
component paths correspond to original post-cut paths on the literal
retained atom equivalence; ambient paths through already broken segments
are not silently reused.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- A native parent edge is exactly an original parent edge with its
whole maximal segment still intact in the retained state. -/
theorem p1218_actual_fixed_parent_intact_iff
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (hbond : data.incidence.BondOrientationWellFormed) (S : Finset data.incidence.Atom) :
    let F := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    ∀ a b : F.incidence.Atom, F.incidence.Parent a b ↔
      ∃ e : data.incidence.Edge, data.incidence.SegmentIntact S e ∧
        data.incidence.ParentVia e (atoms a).val (atoms b).val := by
  intro F atoms a b
  let native := (generalCutOutputData_wellFormed data wf Sᶜ false).linePathWellFormed.bondOrientation
  obtain ⟨bonds, parents, children, _, range⟩ :=
    p1218_actual_fixed_bond_embedding_range data wf regular hbond S
  constructor
  · rintro ⟨e, via⟩
    let edge : F.incidence.BondEdge := ⟨e, via.1⟩
    have parent : a = native.parentAtom edge := native.eq_parentAtom_of_parentVia via
    have child : b = native.childAtom edge := native.eq_childAtom_of_parentVia via
    rw [parent, child, parents, children]
    exact ⟨(bonds edge).val, (range _).mp ⟨edge, rfl⟩, hbond.parentVia_endpoints _⟩
  · rintro ⟨e, intact, via⟩
    let original : data.incidence.BondEdge := ⟨e, via.1⟩
    obtain ⟨edge, equal⟩ := (range original).mpr intact
    have parent : (atoms a).val = hbond.parentAtom original := hbond.eq_parentAtom_of_parentVia via
    have child : (atoms b).val = hbond.childAtom original := hbond.eq_childAtom_of_parentVia via
    have first : a = native.parentAtom edge :=
      atoms.injective (Subtype.ext (parent.trans (equal ▸ parents edge).symm))
    have last : b = native.childAtom edge :=
      atoms.injective (Subtype.ext (child.trans (equal ▸ children edge).symm))
    rw [first, last]
    exact ⟨edge.val, native.parentVia_endpoints edge⟩

/-- Literal decoding is an equivalence on every entirely retained atom
subset of an actual retained fixed output. -/
noncomputable def p1218_actual_fixed_atomIn_equiv
    (data : MoleculeData) (wf : data.WellFormed)
    (S L : Finset data.incidence.Atom) (inside : L ⊆ S) :
    let fixed := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    fixed.incidence.AtomIn (Finset.univ.filter (fun a => (atoms a).val ∈ L)) ≃ data.incidence.AtomIn L := by
  classical
  intro fixed atoms
  let decode : fixed.incidence.AtomIn (Finset.univ.filter (fun a => (atoms a).val ∈ L)) →
      data.incidence.AtomIn L := fun a => ⟨(atoms a.val).val, (Finset.mem_filter.mp a.property).2⟩
  apply Equiv.ofBijective decode
  constructor
  · intro a b equal
    apply Subtype.ext
    apply atoms.injective
    apply Subtype.ext
    exact congrArg (fun c : data.incidence.AtomIn L => c.val) equal
  · intro b
    have selected : decide (b.val ∈ Sᶜ) = false := by simp only [Finset.mem_compl, inside b.property, not_true_eq_false, decide_false]
    let a := atoms.symm ⟨b.val, selected⟩
    have same : (atoms a).val = b.val := congrArg Subtype.val (atoms.apply_symm_apply _)
    exact ⟨⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, same.symm ▸ b.property⟩⟩, Subtype.ext same⟩

/-- Exact induced connectivity, with every intermediate atom decoded by
the same literal equivalence on the retained subset. -/
theorem p1218_actual_fixed_postCut_component_iff
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (hbond : data.incidence.BondOrientationWellFormed)
    (S L : Finset data.incidence.Atom) (inside : L ⊆ S) :
    let fixed := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let B := Finset.univ.filter (fun a => (atoms a).val ∈ L)
    let equiv := p1218_actual_fixed_atomIn_equiv data wf S L inside
    ∀ a b : fixed.incidence.AtomIn B,
      fixed.incidence.SameBondComponentWithin B a b ↔
        data.incidence.PostCutSameComponentWithin S L (equiv a) (equiv b) := by
  classical
  intro fixed atoms B equiv a b
  have adjacent (a b : fixed.incidence.AtomIn B) :
      fixed.incidence.BondAdjacent a.val b.val ↔
        data.incidence.PostCutBondAdjacent S (equiv a).val (equiv b).val := by
    change (fixed.incidence.Parent a.val b.val ∨ fixed.incidence.Parent b.val a.val) ↔ _
    rw [p1218_actual_fixed_parent_intact_iff data wf regular hbond S,
      p1218_actual_fixed_parent_intact_iff data wf regular hbond S]
    constructor
    · rintro (⟨e, intact, via⟩ | ⟨e, intact, via⟩)
      · exact ⟨e, intact, Or.inl via⟩
      · exact ⟨e, intact, Or.inr via⟩
    · rintro ⟨e, intact, via | via⟩
      · exact Or.inl ⟨e, intact, via⟩
      · exact Or.inr ⟨e, intact, via⟩
  constructor
  · intro connected
    induction connected with
    | rel a b edge => exact Relation.EqvGen.rel _ _ ((adjacent a b).mp edge)
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ first last => exact Relation.EqvGen.trans _ _ _ first last
  · have reverse : ∀ c d : data.incidence.AtomIn L,
        data.incidence.PostCutSameComponentWithin S L c d →
          fixed.incidence.SameBondComponentWithin B (equiv.symm c) (equiv.symm d) := by
      intro c d connected
      induction connected with
      | rel c d edge =>
          apply Relation.EqvGen.rel
          apply (adjacent (equiv.symm c) (equiv.symm d)).mpr
          simpa only [Equiv.apply_symm_apply] using edge
      | refl c => exact Relation.EqvGen.refl _
      | symm c d _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans c d f _ _ first last => exact Relation.EqvGen.trans _ _ _ first last
    intro connected
    simpa only [Equiv.symm_apply_apply] using reverse (equiv a) (equiv b) connected

/-- The actual retained lower-component relation is exactly the original
post-cut relation, using only bonds still intact in the current state. -/
theorem p1218_actual_fixed_sameLowerComponent_iff
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) :
    let fixed := generalCutOutputData data wf U.stateᶜ false
    let atoms := generalCutOutputAtomEquiv data wf U.stateᶜ false
    let W := p1218_actual_fixed_partition data wf U
    ∀ a b : fixed.incidence.Atom,
      fixed.incidence.proposition1217SameLowerComponent W a b ↔
        data.incidence.proposition1218PostCutSameLowerComponent U (atoms a).val (atoms b).val := by
  classical
  intro fixed atoms W a b
  have retained : U.lower ⊆ U.state := proposition1217_lower_subset_state U
  constructor
  · rintro ⟨first, last, connected⟩
    exact ⟨(Finset.mem_filter.mp first).2, (Finset.mem_filter.mp last).2,
      (p1218_actual_fixed_postCut_component_iff data wf regular hbond U.state U.lower retained
        ⟨a, first⟩ ⟨b, last⟩).mp connected⟩
  · rintro ⟨first, last, connected⟩
    have firstNative : a ∈ W.lower := Finset.mem_filter.mpr ⟨Finset.mem_univ _, first⟩
    have lastNative : b ∈ W.lower := Finset.mem_filter.mpr ⟨Finset.mem_univ _, last⟩
    exact ⟨firstNative, lastNative,
      (p1218_actual_fixed_postCut_component_iff data wf regular hbond U.state U.lower retained
        ⟨a, firstNative⟩ ⟨b, lastNative⟩).mpr connected⟩

end Boltzmann.Molecule.RawIncidence
