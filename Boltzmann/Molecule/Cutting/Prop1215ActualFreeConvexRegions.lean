module

public import Boltzmann.Molecule.Cutting.Prop1215ActualFreeRegionComponents
public import Boltzmann.Molecule.Cutting.Prop1218StageFourFreeProper

/-!
# Exact original bonds and regional paths on a convex actual free band

Parent convexity prevents a newly joined bond from skipping an unselected
intermediate atom. The physical port reader therefore embeds native bonds
in original bonds with both endpoint identities. Together with original
selected-bond lifting, this gives exact regional component connectivity
under the literal atom equivalence, without treating arbitrary cuts as
induced subgraphs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

private theorem convex_bond_ports
    (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen data.incidence.Parent a c → Relation.TransGen data.incidence.Parent c b → c ∈ A) :
    let free := generalCutOutputData data wf A true
    let ports := generalCutOutputPortEquiv data wf A true
    ∀ p q : free.incidence.Port,
      free.incidence.edgeForm (free.incidence.portEdge p) = .bond →
      free.incidence.portEdge p = free.incidence.portEdge q →
      free.incidence.portSide p = .bottom → free.incidence.portSide q = .top →
      data.incidence.portEdge (ports p).val = data.incidence.portEdge (ports q).val ∧
        data.incidence.edgeForm (data.incidence.portEdge (ports p).val) = .bond := by
  intro free ports p q form same bottom top
  let R := generalCutOutputRealization data wf A true
  have incident (r : free.incidence.Port) :
      free.incidence.portEdge r = R.edgeEquiv (R.portEquiv.symm r).edge := by
    simpa only [Equiv.apply_symm_apply] using R.portEdge_map (R.portEquiv.symm r)
  have rawSame := congrArg Subtype.val (R.edgeEquiv.injective
    ((incident p).symm.trans (same.trans (incident q))))
  obtain ⟨_, _, forms, sides, _⟩ := p1218_actual_output_literal_decoders data wf A true
  exact p1218_generalCut_convex_bond_original_ports wf.linePathWellFormed wf.parentAcyclic A
    convex (ports p).val (ports q).val ((forms p).symm.trans form) rawSame
    ((sides p).symm.trans bottom) ((sides q).symm.trans top)

/-- The actual free bonds of a parent-convex selection inject into the literal original bonds, with both endpoints and the original port-edge reader preserved. -/
theorem q1215_actual_free_convex_bond_embedding
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (A : Finset data.incidence.Atom)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen data.incidence.Parent a c → Relation.TransGen data.incidence.Parent c b → c ∈ A) :
    let free := generalCutOutputData data wf A true
    let wfFree := generalCutOutputData_wellFormed data wf A true
    let native := wfFree.linePathWellFormed.bondOrientation
    let atoms := generalCutOutputAtomEquiv data wf A true
    let ports := generalCutOutputPortEquiv data wf A true
    ∃ bonds : free.incidence.BondEdge ↪ data.incidence.BondEdge,
      (∀ b, (atoms (native.parentAtom b)).val = hbond.parentAtom (bonds b)) ∧
      (∀ b, (atoms (native.childAtom b)).val = hbond.childAtom (bonds b)) ∧
      (∀ b, (bonds b).val =
        data.incidence.portEdge (ports (native.portOnSide b .bottom)).val) := by
  classical
  intro free wfFree native atoms ports
  let M := data.incidence
  obtain ⟨_, owner, _, sides, _⟩ := p1218_actual_output_literal_decoders data wf A true
  have portFacts (b : free.incidence.BondEdge) :
      M.portEdge (ports (native.portOnSide b .bottom)).val =
        M.portEdge (ports (native.portOnSide b .top)).val ∧
      M.edgeForm (M.portEdge (ports (native.portOnSide b .bottom)).val) = .bond := by
    apply convex_bond_ports data wf A convex
    · rw [native.portEdge_portOnSide]
      exact b.property
    · rw [native.portEdge_portOnSide, native.portEdge_portOnSide]
    · exact native.portSide_portOnSide b .bottom
    · exact native.portSide_portOnSide b .top
  let original : free.incidence.BondEdge → M.BondEdge := fun b =>
    ⟨M.portEdge (ports (native.portOnSide b .bottom)).val, (portFacts b).2⟩
  have originalBottom (b : free.incidence.BondEdge) :
      M.portSide (ports (native.portOnSide b .bottom)).val = .bottom :=
    (sides _).symm.trans (native.portSide_portOnSide b .bottom)
  have originalTop (b : free.incidence.BondEdge) :
      M.portSide (ports (native.portOnSide b .top)).val = .top :=
    (sides _).symm.trans (native.portSide_portOnSide b .top)
  have via (b : free.incidence.BondEdge) : M.ParentVia (original b).val
      (atoms (native.parentAtom b)).val (atoms (native.childAtom b)).val := by
    refine ⟨(original b).property, ?_, ?_⟩
    · apply (M.edgeAtAtomOnSide_iff _ _ _).mpr
      exact ⟨(ports (native.portOnSide b .bottom)).val,
        owner _, originalBottom b, rfl⟩
    · apply (M.edgeAtAtomOnSide_iff _ _ _).mpr
      exact ⟨(ports (native.portOnSide b .top)).val,
        owner _, originalTop b, (portFacts b).1.symm⟩
  have injective : Function.Injective original := by
    intro b c equal
    have sameEdge : M.portEdge (ports (native.portOnSide b .bottom)).val =
        M.portEdge (ports (native.portOnSide c .bottom)).val := congrArg Subtype.val equal
    have samePort : (ports (native.portOnSide b .bottom)).val =
        (ports (native.portOnSide c .bottom)).val :=
      (hbond.eq_portOnSide (original b) .bottom rfl (originalBottom b)).trans
        (hbond.eq_portOnSide (original b) .bottom sameEdge.symm (originalBottom c)).symm
    have nativePort := ports.injective (Subtype.ext samePort)
    apply Subtype.ext
    exact (native.portEdge_portOnSide b .bottom).symm.trans
      ((congrArg free.incidence.portEdge nativePort).trans (native.portEdge_portOnSide c .bottom))
  exact ⟨⟨original, injective⟩, fun b => hbond.eq_parentAtom_of_parentVia (via b),
    fun b => hbond.eq_childAtom_of_parentVia (via b), fun _ => rfl⟩


/-- Native parent bonds on a convex actual free selection are exactly
original parent bonds between the decoded retained endpoints. -/
theorem q1215_actual_free_convex_parent_iff
    (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen data.incidence.Parent a c →
      Relation.TransGen data.incidence.Parent c b → c ∈ A) :
    let free := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    ∀ a b : free.incidence.Atom, free.incidence.Parent a b ↔
      data.incidence.Parent (atoms a).val (atoms b).val := by
  intro free atoms a b
  let hbond := wf.linePathWellFormed.bondOrientation
  let native := (generalCutOutputData_wellFormed data wf A true).linePathWellFormed.bondOrientation
  obtain ⟨bonds, parents, children, _⟩ := q1215_actual_free_convex_bond_embedding data wf hbond A convex
  constructor
  · rintro ⟨e, via⟩
    let bond : free.incidence.BondEdge := ⟨e, via.1⟩
    have first : native.parentAtom bond = a := (native.eq_parentAtom_of_parentVia via).symm
    have last : native.childAtom bond = b := (native.eq_childAtom_of_parentVia via).symm
    have original : data.incidence.Parent (atoms (native.parentAtom bond)).val
        (atoms (native.childAtom bond)).val := by
      rw [parents bond, children bond]
      exact ⟨(bonds bond).val, hbond.parentVia_endpoints (bonds bond)⟩
    rwa [first, last] at original
  · exact q1215_actual_free_parent_lift data wf A a b

/-- For any inner region of the convex band, component connectivity is
exactly reflected as well as lifted through its literal atom equivalence. -/
theorem q1215_actual_free_convex_region_component_iff
    (data : MoleculeData) (wf : data.WellFormed)
    (A K : Finset data.incidence.Atom) (inside : K ⊆ A)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen data.incidence.Parent a c →
      Relation.TransGen data.incidence.Parent c b → c ∈ A) :
    let free := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let B := Finset.univ.filter (fun a => (atoms a).val ∈ K)
    let equiv := q1215_actual_free_region_atom_equiv data wf A K inside
    ∀ a b : free.incidence.AtomIn B, free.incidence.SameBondComponentWithin B a b ↔
      data.incidence.SameBondComponentWithin K (equiv a) (equiv b) := by
  intro free atoms B equiv a b
  constructor
  · intro connected
    induction connected with
    | rel a b edge =>
        exact Relation.EqvGen.rel _ _ (edge.elim
          (fun h => Or.inl ((q1215_actual_free_convex_parent_iff data wf A convex a.val b.val).mp h))
          (fun h => Or.inr ((q1215_actual_free_convex_parent_iff data wf A convex b.val a.val).mp h)))
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ first last => exact Relation.EqvGen.trans _ _ _ first last
  · intro connected
    have same := q1215_actual_free_region_paths data wf A K inside (equiv a) (equiv b) connected
    change free.incidence.SameBondComponentWithin B (equiv.symm (equiv a)) (equiv.symm (equiv b)) at same
    simpa only [equiv.symm_apply_apply] using same

end Boltzmann.Molecule.RawIncidence
