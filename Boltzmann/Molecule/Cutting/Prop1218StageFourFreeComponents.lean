module

public import Boltzmann.Molecule.Cutting.Prop1218ActualFreeSelectedBonds
public import Boltzmann.Molecule.Cutting.Prop1218StageFourFreePartition

/-!
# Exact retained bond connectivity on the Stage 4 free carrier

Native parenthood is the original parenthood between the decoded atoms:
the literal bond embedding gives one direction, and lifting an original
bond with both endpoints retained gives the other. Any entirely retained
atom subset therefore has the same induced bond components. In particular
the lower layer keeps its exact connectivity after an upper fixed cut.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open MoleculeData.GeneralCutComponents

/-- A unique-boundary cut neither creates nor loses a parent relation
between the retained actual atoms. -/
theorem p1218_stageFour_free_parent_iff
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (A : Finset data.incidence.Atom) {e : data.incidence.BondEdge}
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e}) :
    let free := generalCutOutputData data wf Aᶜ true
    let atoms := generalCutOutputAtomEquiv data wf Aᶜ true
    ∀ a b : free.incidence.Atom,
      free.incidence.Parent a b ↔ data.incidence.Parent (atoms a).val (atoms b).val := by
  classical
  intro free atoms a b
  let native := (generalCutOutputData_wellFormed data wf Aᶜ true).linePathWellFormed.bondOrientation
  obtain ⟨bonds, parents, children, _⟩ := p1218_stageFour_free_bond_embedding data wf hbond A boundary
  constructor
  · rintro ⟨edge, via⟩
    let bond : free.incidence.BondEdge := ⟨edge, via.1⟩
    have parent : a = native.parentAtom bond := native.eq_parentAtom_of_parentVia via
    have child : b = native.childAtom bond := native.eq_childAtom_of_parentVia via
    rw [parent, child, parents, children]
    exact ⟨(bonds bond).val, hbond.parentVia_endpoints (bonds bond)⟩
  · rintro ⟨edge, via⟩
    let original : data.incidence.BondEdge := ⟨edge, via.1⟩
    have parent : (atoms a).val = hbond.parentAtom original := hbond.eq_parentAtom_of_parentVia via
    have child : (atoms b).val = hbond.childAtom original := hbond.eq_childAtom_of_parentVia via
    obtain ⟨bond, _, _, p, q⟩ := p1218_actual_free_selected_bond data wf hbond Aᶜ original
      (parent ▸ of_decide_eq_true (atoms a).property) (child ▸ of_decide_eq_true (atoms b).property)
    have first : a = native.parentAtom bond := atoms.injective (Subtype.ext (parent.trans p.symm))
    have last : b = native.childAtom bond := atoms.injective (Subtype.ext (child.trans q.symm))
    rw [first, last]
    exact ⟨bond.val, native.parentVia_endpoints bond⟩

/-- Literal decoding is an equivalence on every entirely retained atom
subset of an actual free output. -/
noncomputable def p1218_actual_free_atomIn_equiv
    (data : MoleculeData) (wf : data.WellFormed)
    (selection S : Finset data.incidence.Atom) (inside : S ⊆ selection) :
    let free := generalCutOutputData data wf selection true
    let atoms := generalCutOutputAtomEquiv data wf selection true
    free.incidence.AtomIn (Finset.univ.filter (fun a => (atoms a).val ∈ S)) ≃ data.incidence.AtomIn S := by
  classical
  intro free atoms
  let decode : free.incidence.AtomIn (Finset.univ.filter (fun a => (atoms a).val ∈ S)) →
      data.incidence.AtomIn S := fun a => ⟨(atoms a.val).val, (Finset.mem_filter.mp a.property).2⟩
  apply Equiv.ofBijective decode
  constructor
  · intro a b equal
    apply Subtype.ext
    apply atoms.injective
    apply Subtype.ext
    exact congrArg (fun c : data.incidence.AtomIn S => c.val) equal
  · intro b
    let a := atoms.symm ⟨b.val, decide_eq_true (inside b.property)⟩
    have same : (atoms a).val = b.val := congrArg Subtype.val (atoms.apply_symm_apply _)
    exact ⟨⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, same.symm ▸ b.property⟩⟩, Subtype.ext same⟩

/-- Exact induced connectivity, with every intermediate atom decoded by
the same literal equivalence on the retained subset. -/
theorem p1218_stageFour_free_sameBondComponent_iff
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (A : Finset data.incidence.Atom) {e : data.incidence.BondEdge}
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e})
    (S : Finset data.incidence.Atom) (inside : S ⊆ Aᶜ) :
    let free := generalCutOutputData data wf Aᶜ true
    let atoms := generalCutOutputAtomEquiv data wf Aᶜ true
    let B := Finset.univ.filter (fun a => (atoms a).val ∈ S)
    let equiv := p1218_actual_free_atomIn_equiv data wf Aᶜ S inside
    ∀ a b : free.incidence.AtomIn B,
      free.incidence.SameBondComponentWithin B a b ↔
        data.incidence.SameBondComponentWithin S (equiv a) (equiv b) := by
  classical
  intro free atoms B equiv a b
  have adjacent (a b : free.incidence.AtomIn B) :
      free.incidence.BondAdjacent a.val b.val ↔ data.incidence.BondAdjacent (equiv a).val (equiv b).val := by
    change (free.incidence.Parent a.val b.val ∨ free.incidence.Parent b.val a.val) ↔
      (data.incidence.Parent (atoms a.val).val (atoms b.val).val ∨
        data.incidence.Parent (atoms b.val).val (atoms a.val).val)
    rw [p1218_stageFour_free_parent_iff data wf hbond A boundary,
      p1218_stageFour_free_parent_iff data wf hbond A boundary]
  constructor
  · intro connected
    induction connected with
    | rel a b edge => exact Relation.EqvGen.rel _ _ ((adjacent a b).mp edge)
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ first last => exact Relation.EqvGen.trans _ _ _ first last
  · have reverse : ∀ c d : data.incidence.AtomIn S,
        data.incidence.SameBondComponentWithin S c d →
          free.incidence.SameBondComponentWithin B (equiv.symm c) (equiv.symm d) := by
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

/-- Upper fixed removal preserves exactly the lower-component relation
of the actual native UD partition. -/
theorem p1218_stageFour_free_sameLowerComponent_iff
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (A : Finset data.incidence.Atom) (inside : A ⊆ U.upper) {e : data.incidence.BondEdge}
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e}) :
    let free := generalCutOutputData data wf Aᶜ true
    let atoms := generalCutOutputAtomEquiv data wf Aᶜ true
    let W := p1218_stageFour_free_partition data wf U whole A
    ∀ a b : free.incidence.Atom,
      free.incidence.proposition1217SameLowerComponent W a b ↔
        data.incidence.proposition1217SameLowerComponent U (atoms a).val (atoms b).val := by
  classical
  intro free atoms W a b
  have retained : U.lower ⊆ Aᶜ := fun q member => Finset.mem_compl.mpr
    (fun removed => Finset.disjoint_left.mp U.disjoint_parts (inside removed) member)
  constructor
  · rintro ⟨first, last, connected⟩
    exact ⟨(Finset.mem_filter.mp first).2, (Finset.mem_filter.mp last).2,
      (p1218_stageFour_free_sameBondComponent_iff data wf hbond A boundary U.lower retained
        ⟨a, first⟩ ⟨b, last⟩).mp connected⟩
  · rintro ⟨first, last, connected⟩
    have firstNative : a ∈ W.lower := Finset.mem_filter.mpr ⟨Finset.mem_univ _, first⟩
    have lastNative : b ∈ W.lower := Finset.mem_filter.mpr ⟨Finset.mem_univ _, last⟩
    exact ⟨firstNative, lastNative,
      (p1218_stageFour_free_sameBondComponent_iff data wf hbond A boundary U.lower retained
        ⟨a, firstNative⟩ ⟨b, lastNative⟩).mpr connected⟩

end Boltzmann.Molecule.RawIncidence
