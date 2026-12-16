module

public import Boltzmann.Molecule.Cutting.Prop1215ActualFreeComponentCount

/-!
# Original regions inside an actual free output

For K contained in the free selection A, the literal atom decoder gives
an equivalence between native atoms in K and original K atoms. Every
original K bond lifts to a native bond, so original K paths lift and the
map of original K components onto native K components is surjective.
Thus inner native region component counts charge to the original region,
without requiring equality of component relations or induced subgraphs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- Each original selected parent bond lifts between the exact native
atoms in the actual free output. -/
theorem q1215_actual_free_parent_lift
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom) :
    let free := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    ∀ a b : free.incidence.Atom,
      data.incidence.Parent (atoms a).val (atoms b).val → free.incidence.Parent a b := by
  intro free atoms a b parent
  let hbond := wf.linePathWellFormed.bondOrientation
  let native := (generalCutOutputData_wellFormed data wf A true).linePathWellFormed.bondOrientation
  obtain ⟨e, via⟩ := parent
  let original : data.incidence.BondEdge := ⟨e, via.1⟩
  have first := hbond.eq_parentAtom_of_parentVia via
  have last := hbond.eq_childAtom_of_parentVia via
  obtain ⟨bond, _, _, p, q⟩ := p1218_actual_free_selected_bond data wf hbond A original
    (first ▸ of_decide_eq_true (atoms a).property) (last ▸ of_decide_eq_true (atoms b).property)
  have pEq : native.parentAtom bond = a := atoms.injective (Subtype.ext (p.trans first.symm))
  have qEq : native.childAtom bond = b := atoms.injective (Subtype.ext (q.trans last.symm))
  rw [← pEq, ← qEq]
  exact ⟨bond.val, native.parentVia_endpoints bond⟩

/-- The actual free region carrier is equivalent to the exact original
region by literal atom decoding. -/
noncomputable def q1215_actual_free_region_atom_equiv
    (data : MoleculeData) (wf : data.WellFormed)
    (A K : Finset data.incidence.Atom) (inside : K ⊆ A) :
    let free := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    free.incidence.AtomIn (Finset.univ.filter (fun a => (atoms a).val ∈ K)) ≃
      data.incidence.AtomIn K := by
  intro free atoms
  let B := Finset.univ.filter (fun a => (atoms a).val ∈ K)
  apply Equiv.ofBijective
    (fun a : free.incidence.AtomIn B =>
      (⟨(atoms a.val).val, (Finset.mem_filter.mp a.property).2⟩ : data.incidence.AtomIn K))
  constructor
  · intro a b equal
    apply Subtype.ext
    apply atoms.injective
    exact Subtype.ext (congrArg (fun x : data.incidence.AtomIn K => x.val) equal)
  · intro a
    let b := atoms.symm ⟨a.val, decide_eq_true (inside a.property)⟩
    have decode : (atoms b).val = a.val := congrArg Subtype.val (atoms.apply_symm_apply _)
    refine ⟨⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, decode.symm ▸ a.property⟩⟩, ?_⟩
    exact Subtype.ext decode

/-- Every original region path lifts through the same literal region
equivalence to a path on the actual free output. -/
theorem q1215_actual_free_region_paths
    (data : MoleculeData) (wf : data.WellFormed)
    (A K : Finset data.incidence.Atom) (inside : K ⊆ A) :
    let free := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let B := Finset.univ.filter (fun a => (atoms a).val ∈ K)
    let equiv := q1215_actual_free_region_atom_equiv data wf A K inside
    ∀ q r : data.incidence.AtomIn K, data.incidence.SameBondComponentWithin K q r →
      free.incidence.SameBondComponentWithin B (equiv.symm q) (equiv.symm r) := by
  intro free atoms B equiv q r connected
  have decode (a : data.incidence.AtomIn K) : (atoms (equiv.symm a).val).val = a.val :=
    congrArg Subtype.val (equiv.apply_symm_apply a)
  have parent (a b : data.incidence.AtomIn K) (edge : data.incidence.Parent a.val b.val) :
      free.incidence.Parent (equiv.symm a).val (equiv.symm b).val := by
    apply q1215_actual_free_parent_lift data wf A
    rw [decode, decode]
    exact edge
  induction connected with
  | rel a b edge =>
      exact Relation.EqvGen.rel _ _
        (edge.elim (fun h => Or.inl (parent a b h)) (fun h => Or.inr (parent b a h)))
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ first last => exact Relation.EqvGen.trans _ _ _ first last

/-- Native component counts of a retained inner region are bounded by
that region's original component count before the actual free cut. -/
theorem q1215_actual_free_region_component_count_le
    (data : MoleculeData) (wf : data.WellFormed)
    (A K : Finset data.incidence.Atom) (inside : K ⊆ A) :
    let free := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let B := Finset.univ.filter (fun a => (atoms a).val ∈ K)
    free.incidence.bondComponentNumber B ≤ data.incidence.bondComponentNumber K := by
  intro free atoms B
  let equiv := q1215_actual_free_region_atom_equiv data wf A K inside
  let map : data.incidence.BondComponent K → free.incidence.BondComponent B :=
    Quotient.lift (fun a => free.incidence.atomBondComponent B (equiv.symm a)) (by
      intro a b connected
      exact (free.incidence.bondComponentMk_eq_iff B _ _).mpr
        (q1215_actual_free_region_paths data wf A K inside a b connected))
  have onto : Function.Surjective map := by
    intro c
    refine Quotient.inductionOn c ?_
    intro a
    refine ⟨data.incidence.atomBondComponent K (equiv a), ?_⟩
    change free.incidence.atomBondComponent B (equiv.symm (equiv a)) = _
    rw [equiv.symm_apply_apply]
    rfl
  have count := Fintype.card_le_of_surjective map onto
  rwa [data.incidence.def128_card_bondComponent K, free.incidence.def128_card_bondComponent B] at count

end Boltzmann.Molecule.RawIncidence
