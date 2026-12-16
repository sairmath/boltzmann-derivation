module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourRetainedLayerComponents

/-!
# Original identities of native retained layer components

The actual free carrier retains precisely the original layer atoms outside
the removed set. Exact parenthood and restricted connectivity transport its
component relation in both directions, yielding a literal component
injection into the original layer components.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- Exact connectivity in an actual retained layer, with the original
comparison constrained to the same original layer. -/
theorem p1218_stageFour_free_layer_component_iff
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (S A : Finset data.incidence.Atom) {e : data.incidence.BondEdge}
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e}) :
    let free := generalCutOutputData data wf Aᶜ true
    let atoms := generalCutOutputAtomEquiv data wf Aᶜ true
    let B := Finset.univ.filter (fun a => (atoms a).val ∈ S)
    ∀ a b : free.incidence.AtomIn B,
      free.incidence.SameBondComponentWithin B a b ↔
        data.incidence.SameBondComponentWithin S
          ⟨(atoms a.val).val, (Finset.mem_filter.mp a.property).2⟩
          ⟨(atoms b.val).val, (Finset.mem_filter.mp b.property).2⟩ := by
  classical
  intro free atoms B a b
  let M := data.incidence
  let lift (q : M.AtomIn (S \ A)) : free.incidence.Atom :=
    atoms.symm ⟨q.val, decide_eq_true (Finset.mem_compl.mpr (Finset.mem_sdiff.mp q.property).2)⟩
  have decode (q : M.AtomIn (S \ A)) : (atoms (lift q)).val = q.val :=
    congrArg Subtype.val (atoms.apply_symm_apply _)
  have lifted (q : M.AtomIn (S \ A)) : lift q ∈ B :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (decode q).symm ▸ (Finset.mem_sdiff.mp q.property).1⟩
  constructor
  · intro path
    induction path with
    | rel a b edge =>
        apply Relation.EqvGen.rel
        rcases edge with forward | backward
        · exact Or.inl ((p1218_stageFour_free_parent_iff data wf hbond A boundary a.val b.val).mp forward)
        · exact Or.inr ((p1218_stageFour_free_parent_iff data wf hbond A boundary b.val a.val).mp backward)
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ first last => exact Relation.EqvGen.trans _ _ _ first last
  · have backward : ∀ q r : M.AtomIn (S \ A), M.SameBondComponentWithin (S \ A) q r →
        free.incidence.SameBondComponentWithin B ⟨lift q, lifted q⟩ ⟨lift r, lifted r⟩ := by
      intro q r path
      induction path with
      | rel q r edge =>
          apply Relation.EqvGen.rel
          have parent (p s : M.AtomIn (S \ A)) (step : M.Parent p.val s.val) :
              free.incidence.Parent (lift p) (lift s) := by
            apply (p1218_stageFour_free_parent_iff data wf hbond A boundary (lift p) (lift s)).mpr
            change M.Parent (atoms (lift p)).val (atoms (lift s)).val
            rw [decode, decode]
            exact step
          exact edge.elim (fun step => Or.inl (parent q r step)) (fun step => Or.inr (parent r q step))
      | refl q => exact Relation.EqvGen.refl _
      | symm q r _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans q r s _ _ first last => exact Relation.EqvGen.trans _ _ _ first last
    intro path
    let original (q : free.incidence.AtomIn B) : M.AtomIn (S \ A) :=
      ⟨(atoms q.val).val, Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp q.property).2,
        Finset.mem_compl.mp (of_decide_eq_true (atoms q.val).property)⟩⟩
    have firstEq : lift (original a) = a.val := atoms.injective (Subtype.ext (decode (original a)))
    have lastEq : lift (original b) = b.val := atoms.injective (Subtype.ext (decode (original b)))
    have connected := backward (original a) (original b)
      ((p1218_stageFour_retained_layer_component_iff M hbond S A boundary (original a) (original b)).mpr path)
    simpa only [firstEq, lastEq] using connected

/-- The native layer-component injection is induced by the literal atom
decoder, so distinct actual upper components retain distinct original
upper-component identities. -/
noncomputable def p1218_stageFour_free_layer_component_original
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (S A : Finset data.incidence.Atom) {e : data.incidence.BondEdge}
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e}) :
    let free := generalCutOutputData data wf Aᶜ true
    let atoms := generalCutOutputAtomEquiv data wf Aᶜ true
    free.incidence.BondComponent (Finset.univ.filter (fun a => (atoms a).val ∈ S)) ↪
      data.incidence.BondComponent S := by
  classical
  intro free atoms
  let B := Finset.univ.filter (fun a => (atoms a).val ∈ S)
  let map : free.incidence.BondComponent B → data.incidence.BondComponent S :=
    Quotient.lift (fun a => data.incidence.atomBondComponent S
      ⟨(atoms a.val).val, (Finset.mem_filter.mp a.property).2⟩)
      (by
        intro a b connected
        exact (data.incidence.bondComponentMk_eq_iff S _ _).mpr
          ((p1218_stageFour_free_layer_component_iff data wf hbond S A boundary a b).mp connected))
  refine ⟨map, ?_⟩
  intro c d
  refine Quotient.inductionOn₂ c d ?_
  intro a b equal
  apply (free.incidence.bondComponentMk_eq_iff B a b).mpr
  apply (p1218_stageFour_free_layer_component_iff data wf hbond S A boundary a b).mpr
  exact (data.incidence.bondComponentMk_eq_iff S _ _).mp equal

end Boltzmann.Molecule.RawIncidence
