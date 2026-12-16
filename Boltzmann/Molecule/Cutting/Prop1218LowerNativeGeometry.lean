module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourFreeProper

/-!
# Properness of the actual standalone free lower molecule

The UD direction condition makes the original lower carrier parent-closed
and hence parent-convex. Literal decoded bonds of its actual free output
are original bonds, so the lower forest and short marked-path exclusion
pass to that output. Its degree is the original whole-state degree.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Boltzmann.Combinatorics MoleculeData.GeneralCutComponents

/-- The original lower carrier is parent-convex by the UD direction
condition; the actual free-cut physical reader may therefore be used. -/
theorem p1218_lower_parent_convex
    {M : RawIncidence} (U : M.proposition1217UD) (whole : U.state = Finset.univ)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b) :
    ∀ a ∈ U.lower, ∀ b ∈ U.lower, ∀ c,
      Relation.TransGen M.Parent a c → Relation.TransGen M.Parent c b → c ∈ U.lower := by
  have closed : ∀ a ∈ U.lower, ∀ b, M.Parent a b → b ∈ U.lower := by
    intro a member b parent
    have all : b ∈ U.upper ∪ U.lower := by rw [U.union_eq, whole]; exact Finset.mem_univ b
    exact (Finset.mem_union.mp all).resolve_left (fun upper => noReverse a member b upper parent)
  have reached {a b : M.Atom} (path : Relation.TransGen M.Parent a b) : a ∈ U.lower → b ∈ U.lower := by
    induction path with
    | single edge => exact fun member => closed _ member _ edge
    | tail _ edge ih => exact fun member => closed _ (ih member) _ edge
  intro a ha _ _ c first _
  exact reached first ha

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

private theorem convex_bond_embedding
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


private theorem convex_forest
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (A : Finset data.incidence.Atom)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen data.incidence.Parent a c → Relation.TransGen data.incidence.Parent c b → c ∈ A)
    (S : Finset data.incidence.Atom) (forest : data.incidence.IsForestIn hbond S) :
    let free := generalCutOutputData data wf A true
    let native := (generalCutOutputData_wellFormed data wf A true).linePathWellFormed.bondOrientation
    let atoms := generalCutOutputAtomEquiv data wf A true
    free.incidence.IsForestIn native (Finset.univ.filter (fun a => (atoms a).val ∈ S)) := by
  classical
  intro free native atoms
  let M := data.incidence
  let B : Finset free.incidence.Atom := Finset.univ.filter (fun a => (atoms a).val ∈ S)
  obtain ⟨bonds, parents, children, _⟩ := convex_bond_embedding data wf hbond A convex
  let vertices : free.incidence.AtomIn B ↪ M.AtomIn S := {
    toFun := fun a => ⟨(atoms a.val).val, (Finset.mem_filter.mp a.property).2⟩
    inj' := by
      intro a b equal
      apply Subtype.ext
      apply atoms.injective
      apply Subtype.ext
      exact congrArg (fun c : M.AtomIn S => c.val) equal }
  have retained (b : free.incidence.BondIn native B) : bonds b.val ∈ M.bondsWithin hbond S := by
    obtain ⟨parent, child⟩ := (free.incidence.mem_bondsWithin native B b.val).mp b.property
    apply (M.mem_bondsWithin hbond S (bonds b.val)).mpr
    constructor
    · rw [← parents]
      exact (Finset.mem_filter.mp parent).2
    · rw [← children]
      exact (Finset.mem_filter.mp child).2
  let edges : free.incidence.BondIn native B ↪ M.BondIn hbond S := {
    toFun := fun b => ⟨bonds b.val, retained b⟩
    inj' := by
      intro a b equal
      apply Subtype.ext
      apply bonds.injective
      exact congrArg Subtype.val equal }
  have endpoints (b : free.incidence.BondIn native B) :
      (M.inducedBondMultigraph hbond S).endpoints (edges b) =
        Sym2.map vertices ((free.incidence.inducedBondMultigraph native B).endpoints b) := by
    change Sym2.mk ⟨hbond.parentAtom (bonds b.val), _⟩ ⟨hbond.childAtom (bonds b.val), _⟩ =
      Sym2.map vertices (Sym2.mk ⟨native.parentAtom b.val, _⟩ ⟨native.childAtom b.val, _⟩)
    rw [Sym2.map_mk]
    apply congrArg₂ Sym2.mk
    · exact Subtype.ext (parents b.val).symm
    · exact Subtype.ext (children b.val).symm
  have sourceForest : (M.inducedBondMultigraph hbond S).IsForest := by
    apply (M.inducedBondMultigraph hbond S).circuitRank_eq_zero_iff_isForest.mp
    exact (M.inducedBondMultigraph_circuitRank_eq_recollisionNumber hbond S).trans forest
  have nativeForest := p1218_forest_of_embeddings
    (free.incidence.inducedBondMultigraph native B) (M.inducedBondMultigraph hbond S)
    vertices edges endpoints sourceForest
  exact (free.incidence.inducedBondMultigraph_circuitRank_eq_recollisionNumber native B).symm.trans
    ((free.incidence.inducedBondMultigraph native B).circuitRank_eq_zero_iff_isForest.mpr nativeForest)

/-- The actual Stage 5 free MD satisfies the proper input geometry for
Definition 13.12(8), derived from the original UD lower geometry. -/
theorem p1218_lower_actual_free_proper
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ data.incidence.Parent a b)
    (proper : data.incidence.proposition1218StageThreeOvProper hbond U.state U.lower) :
    let free := generalCutOutputData data wf U.lower true
    let native := (generalCutOutputData_wellFormed data wf U.lower true).linePathWellFormed.bondOrientation
    free.incidence.proposition1218StageThreeOvProper native Finset.univ Finset.univ := by
  classical
  intro free native
  let atoms := generalCutOutputAtomEquiv data wf U.lower true
  have selected (a : free.incidence.Atom) : (atoms a).val ∈ U.lower :=
    of_decide_eq_true (atoms a).property
  have degree (a : free.incidence.Atom) :
      free.incidence.degreeIn Finset.univ a = data.incidence.degreeIn U.state (atoms a).val := by
    have same := p1218_actual_free_output_degree_sdiff data wf U.lower ∅ (Finset.empty_subset _) a
    rw [whole]
    simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true, Finset.sdiff_empty] using same
  have adjacent (a b : free.incidence.Atom)
      (near : free.incidence.proposition1218OvAdjacentIn Finset.univ a b) :
      data.incidence.proposition1218OvAdjacentIn U.state (atoms a).val (atoms b).val := by
    rw [whole]
    rcases near with forward | backward
    · exact Or.inl ((p1218_actual_free_ovParent_iff data wf U.lower a b).mp forward)
    · exact Or.inr ((p1218_actual_free_ovParent_iff data wf U.lower b a).mp backward)
  have forest := convex_forest data wf hbond U.lower
    (p1218_lower_parent_convex U whole noReverse) U.lower proper.1
  have all : (Finset.univ.filter (fun a : free.incidence.Atom => (atoms a).val ∈ U.lower)) =
      Finset.univ := by ext a; simp only [Finset.mem_filter, Finset.mem_univ, selected, and_self]
  change free.incidence.IsForestIn native
    (Finset.univ.filter (fun a => (atoms a).val ∈ U.lower)) at forest
  rw [all] at forest
  refine ⟨forest, ?_, ?_⟩
  · intro a _
    rw [degree]
    exact proper.2.1 _ (selected a)
  · intro a _ b _ aThree bThree near
    have originalNear : data.incidence.proposition1218StageThreeSelectNear U.state U.lower
        (atoms a).val (atoms b).val := by
      rcases near with same | edge | ⟨middle, _, first, last⟩
      · exact Or.inl (congrArg (fun a => (atoms a).val) same)
      · exact Or.inr (Or.inl (adjacent a b edge))
      · exact Or.inr (Or.inr ⟨(atoms middle).val, selected middle,
          adjacent a middle first, adjacent middle b last⟩)
    apply atoms.injective
    apply Subtype.ext
    exact proper.2.2 _ (selected a) _ (selected b)
      ((degree a).symm.trans aThree) ((degree b).symm.trans bThree) originalNear

end Boltzmann.Molecule.RawIncidence
