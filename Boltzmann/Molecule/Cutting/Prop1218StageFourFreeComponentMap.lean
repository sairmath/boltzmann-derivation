module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourComplementComponents

/-!
# Literal original component identities for the actual Stage 4 remainder

Unique-boundary deletion does not split a retained original component.
The actual free-output parent relation therefore gives an equivalence of
whole-state connectivity between native atoms and their literal originals.
Quotienting the decoder constructs an injection of native components into
the original components, retaining their identities for cumulative budgets.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open MoleculeData.GeneralCutComponents

/-- Two actual remaining atoms lie in the same native whole component
exactly when their literal originals lie in the same original component. -/
theorem p1218_stageFour_free_whole_component_iff
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (A : Finset data.incidence.Atom) {e : data.incidence.BondEdge}
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e}) :
    let free := generalCutOutputData data wf Aᶜ true
    let atoms := generalCutOutputAtomEquiv data wf Aᶜ true
    ∀ a b : free.incidence.AtomIn Finset.univ,
      free.incidence.SameBondComponentWithin Finset.univ a b ↔
        data.incidence.SameBondComponentWithin Finset.univ
          ⟨(atoms a.val).val, Finset.mem_univ _⟩ ⟨(atoms b.val).val, Finset.mem_univ _⟩ := by
  classical
  intro free atoms a b
  let M := data.incidence
  let lift (q : M.AtomIn Aᶜ) : free.incidence.Atom := atoms.symm ⟨q.val, decide_eq_true q.property⟩
  have decode (q : M.AtomIn Aᶜ) : (atoms (lift q)).val = q.val :=
    congrArg Subtype.val (atoms.apply_symm_apply _)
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
  · have backward : ∀ q r : M.AtomIn Aᶜ, M.SameBondComponentWithin Aᶜ q r →
        free.incidence.SameBondComponentWithin Finset.univ
          ⟨lift q, Finset.mem_univ _⟩ ⟨lift r, Finset.mem_univ _⟩ := by
      intro q r path
      induction path with
      | rel q r edge =>
          apply Relation.EqvGen.rel
          have parent (p s : M.AtomIn Aᶜ) (step : M.Parent p.val s.val) : free.incidence.Parent (lift p) (lift s) := by
            apply (p1218_stageFour_free_parent_iff data wf hbond A boundary (lift p) (lift s)).mpr
            change M.Parent (atoms (lift p)).val (atoms (lift s)).val
            rw [decode, decode]
            exact step
          exact edge.elim (fun step => Or.inl (parent q r step)) (fun step => Or.inr (parent r q step))
      | refl q => exact Relation.EqvGen.refl _
      | symm q r _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans q r s _ _ first last => exact Relation.EqvGen.trans _ _ _ first last
    intro path
    let first : M.AtomIn Aᶜ := ⟨(atoms a.val).val, of_decide_eq_true (atoms a.val).property⟩
    let last : M.AtomIn Aᶜ := ⟨(atoms b.val).val, of_decide_eq_true (atoms b.val).property⟩
    have firstEq : lift first = a.val := atoms.injective (Subtype.ext (decode first))
    have lastEq : lift last = b.val := atoms.injective (Subtype.ext (decode last))
    have connected := backward first last
      ((p1218_stageFour_complement_component_iff M hbond A boundary first last).mpr path)
    simpa only [firstEq, lastEq] using connected

/-- Native whole components embed into original whole components by the
literal atom decoder. A unique-boundary cut cannot duplicate an original
component identity among its retained components. -/
noncomputable def p1218_stageFour_free_component_original
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (A : Finset data.incidence.Atom) {e : data.incidence.BondEdge}
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e}) :
    (generalCutOutputData data wf Aᶜ true).incidence.BondComponent Finset.univ ↪
      data.incidence.BondComponent Finset.univ := by
  let free := generalCutOutputData data wf Aᶜ true
  let atoms := generalCutOutputAtomEquiv data wf Aᶜ true
  let map : free.incidence.BondComponent Finset.univ → data.incidence.BondComponent Finset.univ :=
    Quotient.lift (fun a => data.incidence.atomBondComponent Finset.univ
      ⟨(atoms a.val).val, Finset.mem_univ _⟩)
      (by
        intro a b connected
        exact (data.incidence.bondComponentMk_eq_iff Finset.univ _ _).mpr
          ((p1218_stageFour_free_whole_component_iff data wf hbond A boundary a b).mp connected))
  refine ⟨map, ?_⟩
  intro c d
  refine Quotient.inductionOn₂ c d ?_
  intro a b equal
  apply (free.incidence.bondComponentMk_eq_iff Finset.univ a b).mpr
  apply (p1218_stageFour_free_whole_component_iff data wf hbond A boundary a b).mpr
  exact (data.incidence.bondComponentMk_eq_iff Finset.univ _ _).mp equal

end Boltzmann.Molecule.RawIncidence
