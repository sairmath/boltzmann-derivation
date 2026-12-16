module

public import Boltzmann.Molecule.Cutting.Prop1218ActualFreeSelectedBonds
public import Boltzmann.Molecule.Cutting.Definition128

/-!
# An actual free output has no more components than its selected carrier

Lift every original selected bond through the literal native port and atom
maps. Original carrier paths therefore induce native paths, and the induced
map on components is surjective. This pays the component count for actual
Option 1 free pieces without a grouped output-count assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- Literal actual free cutting cannot increase the component count of
its selected carrier; no convexity, forest or boundary hypothesis is used. -/
theorem q1215_actual_free_component_count_le
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed) (A : Finset data.incidence.Atom) :
    (generalCutOutputData data wf A true).incidence.bondComponentNumber Finset.univ ≤
      data.incidence.bondComponentNumber A := by
  let M := data.incidence
  let free := generalCutOutputData data wf A true
  let native := (generalCutOutputData_wellFormed data wf A true).linePathWellFormed.bondOrientation
  let atoms := generalCutOutputAtomEquiv data wf A true
  let lift (q : M.AtomIn A) : free.incidence.AtomIn Finset.univ :=
    ⟨atoms.symm ⟨q.val, decide_eq_true q.property⟩, Finset.mem_univ _⟩
  have decode (q : M.AtomIn A) : (atoms (lift q).val).val = q.val :=
    congrArg Subtype.val (atoms.apply_symm_apply _)
  have parent (q r : M.AtomIn A) (edge : M.Parent q.val r.val) :
      free.incidence.Parent (lift q).val (lift r).val := by
    obtain ⟨e, via⟩ := edge
    let original : M.BondEdge := ⟨e, via.1⟩
    have first : hbond.parentAtom original = q.val := (hbond.eq_parentAtom_of_parentVia via).symm
    have last : hbond.childAtom original = r.val := (hbond.eq_childAtom_of_parentVia via).symm
    obtain ⟨bond, _, _, p, s⟩ := p1218_actual_free_selected_bond data wf hbond A original
      (first.symm ▸ q.property) (last.symm ▸ r.property)
    have pEq : native.parentAtom bond = (lift q).val := by
      apply atoms.injective
      exact Subtype.ext (p.trans (first.trans (decode q).symm))
    have sEq : native.childAtom bond = (lift r).val := by
      apply atoms.injective
      exact Subtype.ext (s.trans (last.trans (decode r).symm))
    rw [← pEq, ← sEq]
    exact ⟨bond.val, native.parentVia_endpoints bond⟩
  have paths (q r : M.AtomIn A) (connected : M.SameBondComponentWithin A q r) :
      free.incidence.SameBondComponentWithin Finset.univ (lift q) (lift r) := by
    induction connected with
    | rel q r edge =>
        exact Relation.EqvGen.rel _ _
          (edge.elim (fun h => Or.inl (parent q r h)) (fun h => Or.inr (parent r q h)))
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ first last => exact Relation.EqvGen.trans _ _ _ first last
  let map : M.BondComponent A → free.incidence.BondComponent Finset.univ :=
    Quotient.lift (fun a => free.incidence.atomBondComponent Finset.univ (lift a)) (by
      intro a b connected
      exact (free.incidence.bondComponentMk_eq_iff Finset.univ _ _).mpr (paths a b connected))
  have onto : Function.Surjective map := by
    intro c
    refine Quotient.inductionOn c ?_
    intro a
    let original : M.AtomIn A := ⟨(atoms a.val).val, of_decide_eq_true (atoms a.val).property⟩
    have same : lift original = a := by
      apply Subtype.ext
      apply atoms.injective
      exact Subtype.ext (decode original)
    refine ⟨M.atomBondComponent A original, ?_⟩
    change free.incidence.atomBondComponent Finset.univ (lift original) = _
    rw [same]
    rfl
  have count := Fintype.card_le_of_surjective map onto
  rwa [M.def128_card_bondComponent A, free.incidence.def128_card_bondComponent Finset.univ] at count

end Boltzmann.Molecule.RawIncidence
