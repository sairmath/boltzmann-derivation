module

public import Boltzmann.Molecule.Cutting.Prop1218LowerNativeGeometry
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedFullComponents
public import Boltzmann.Molecule.Cutting.Prop1218ActualFreeSelectedBonds

/-!
# Original lower full-component identities on the actual free MD

Every actual free-output bond decodes to an original parent path entirely
inside MD. Every original bond inside MD remains an actual selected bond.
Thus the literal atom decoder identifies connectivity in both directions.
The native full-component injection lands in original full components,
because the free MD preserves each original whole-state degree.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- Connectivity in the actual free MD is exactly original connectivity
inside the lower carrier, under its literal atom decoder. -/
theorem p1218_lower_actual_free_component_iff
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ data.incidence.Parent a b) :
    let free := generalCutOutputData data wf U.lower true
    let atoms := generalCutOutputAtomEquiv data wf U.lower true
    ∀ a b : free.incidence.AtomIn Finset.univ,
      free.incidence.SameBondComponentWithin Finset.univ a b ↔
        data.incidence.SameBondComponentWithin U.lower
          ⟨(atoms a.val).val, of_decide_eq_true (atoms a.val).property⟩
          ⟨(atoms b.val).val, of_decide_eq_true (atoms b.val).property⟩ := by
  intro free atoms a b
  let M := data.incidence
  let native := (generalCutOutputData_wellFormed data wf U.lower true).linePathWellFormed.bondOrientation
  have closed : ∀ x ∈ U.lower, ∀ y, M.Parent x y → y ∈ U.lower := by
    intro x member y parent
    have all : y ∈ U.upper ∪ U.lower := by rw [U.union_eq, whole]; exact Finset.mem_univ y
    exact (Finset.mem_union.mp all).resolve_left (fun upper => noReverse x member y upper parent)
  have reached {x y : M.Atom} (walk : Relation.TransGen M.Parent x y) : x ∈ U.lower → y ∈ U.lower := by
    induction walk with
    | single edge => exact fun member => closed _ member _ edge
    | tail _ edge ih => exact fun member => closed _ (ih member) _ edge
  have path {x y : M.Atom} (walk : Relation.TransGen M.Parent x y) :
      ∀ hx : x ∈ U.lower, ∀ hy : y ∈ U.lower,
        M.SameBondComponentWithin U.lower ⟨x, hx⟩ ⟨y, hy⟩ := by
    induction walk with
    | single edge => exact fun _ _ => Relation.EqvGen.rel _ _ (Or.inl edge)
    | tail first edge ih =>
        intro hx hy
        exact Relation.EqvGen.trans _ _ _ (ih hx (reached first hx))
          (Relation.EqvGen.rel _ _ (Or.inl edge))
  let lift (q : M.AtomIn U.lower) : free.incidence.Atom :=
    atoms.symm ⟨q.val, decide_eq_true q.property⟩
  have decode (q : M.AtomIn U.lower) : (atoms (lift q)).val = q.val :=
    congrArg Subtype.val (atoms.apply_symm_apply _)
  have parent (q r : M.AtomIn U.lower) (edge : M.Parent q.val r.val) :
      free.incidence.Parent (lift q) (lift r) := by
    obtain ⟨e, via⟩ := edge
    let original : M.BondEdge := ⟨e, via.1⟩
    have first : hbond.parentAtom original = q.val := (hbond.eq_parentAtom_of_parentVia via).symm
    have last : hbond.childAtom original = r.val := (hbond.eq_childAtom_of_parentVia via).symm
    obtain ⟨bond, _, _, p, s⟩ := p1218_actual_free_selected_bond data wf hbond U.lower original
      (first.symm ▸ q.property) (last.symm ▸ r.property)
    have pEq : native.parentAtom bond = lift q := by
      apply atoms.injective
      exact Subtype.ext (p.trans (first.trans (decode q).symm))
    have sEq : native.childAtom bond = lift r := by
      apply atoms.injective
      exact Subtype.ext (s.trans (last.trans (decode r).symm))
    rw [← pEq, ← sEq]
    exact ⟨bond.val, native.parentVia_endpoints bond⟩
  constructor
  · intro connected
    induction connected with
    | rel a b edge =>
        rcases edge with forward | backward
        · exact path (p1218_actual_output_parent_original_path data wf U.lower true a.val b.val forward) _ _
        · exact Relation.EqvGen.symm _ _
            (path (p1218_actual_output_parent_original_path data wf U.lower true b.val a.val backward) _ _)
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ first last => exact Relation.EqvGen.trans _ _ _ first last
  · have mapped : ∀ q r : M.AtomIn U.lower, M.SameBondComponentWithin U.lower q r →
        free.incidence.SameBondComponentWithin Finset.univ
          ⟨lift q, Finset.mem_univ _⟩ ⟨lift r, Finset.mem_univ _⟩ := by
      intro q r connected
      induction connected with
      | rel q r edge =>
          exact Relation.EqvGen.rel _ _
            (edge.elim (fun h => Or.inl (parent q r h)) (fun h => Or.inr (parent r q h)))
      | refl => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ first last => exact Relation.EqvGen.trans _ _ _ first last
    intro connected
    let original (q : free.incidence.AtomIn Finset.univ) : M.AtomIn U.lower :=
      ⟨(atoms q.val).val, of_decide_eq_true (atoms q.val).property⟩
    have same (q : free.incidence.AtomIn Finset.univ) : lift (original q) = q.val :=
      atoms.injective (Subtype.ext (decode (original q)))
    simpa only [same] using mapped (original a) (original b) connected

/-- Actual native components embed in original lower components, with
literal atom representatives defining the map. -/
noncomputable def p1218_lower_actual_free_component_original
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ data.incidence.Parent a b) :
    (generalCutOutputData data wf U.lower true).incidence.BondComponent Finset.univ ↪
      data.incidence.BondComponent U.lower := by
  let free := generalCutOutputData data wf U.lower true
  let atoms := generalCutOutputAtomEquiv data wf U.lower true
  let map : free.incidence.BondComponent Finset.univ → data.incidence.BondComponent U.lower :=
    Quotient.lift (fun a => data.incidence.atomBondComponent U.lower
      ⟨(atoms a.val).val, of_decide_eq_true (atoms a.val).property⟩)
      (by
        intro a b connected
        exact (data.incidence.bondComponentMk_eq_iff U.lower _ _).mpr
          ((p1218_lower_actual_free_component_iff data wf hbond U whole noReverse a b).mp connected))
  refine ⟨map, ?_⟩
  intro c d
  refine Quotient.inductionOn₂ c d ?_
  intro a b equal
  apply (free.incidence.bondComponentMk_eq_iff Finset.univ a b).mpr
  apply (p1218_lower_actual_free_component_iff data wf hbond U whole noReverse a b).mpr
  exact (data.incidence.bondComponentMk_eq_iff U.lower _ _).mp equal

/-- The actual free MD full count is bounded by its original lower full
count measured at the original whole UD state. -/
theorem p1218_lower_actual_free_full_budget
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ data.incidence.Parent a b) :
    let free := generalCutOutputData data wf U.lower true
    Nat.card {c : free.incidence.BondComponent Finset.univ //
      free.incidence.r106IsFullIn Finset.univ (free.incidence.componentOfClass Finset.univ c)} ≤
    Nat.card {c : data.incidence.BondComponent U.lower //
      data.incidence.r106IsFullIn U.state (data.incidence.componentOfClass U.lower c)} := by
  intro free
  let M := data.incidence
  let atoms := generalCutOutputAtomEquiv data wf U.lower true
  let components := p1218_lower_actual_free_component_original data wf hbond U whole noReverse
  have commutes (q : free.incidence.AtomIn Finset.univ) :
      components (free.incidence.atomBondComponent Finset.univ q) =
        M.atomBondComponent U.lower ⟨(atoms q.val).val, of_decide_eq_true (atoms q.val).property⟩ := rfl
  let source := {c : free.incidence.BondComponent Finset.univ //
    free.incidence.r106IsFullIn Finset.univ (free.incidence.componentOfClass Finset.univ c)}
  let target := {c : M.BondComponent U.lower //
    M.r106IsFullIn U.state (M.componentOfClass U.lower c)}
  have originalFull (c : source) : M.r106IsFullIn U.state (M.componentOfClass U.lower (components c.val)) := by
    intro a member
    obtain ⟨alive, original⟩ := (M.mem_componentOfClass U.lower (components c.val) a).mp member
    let b := atoms.symm ⟨a, decide_eq_true alive⟩
    have decoded : (atoms b).val = a := congrArg Subtype.val (atoms.apply_symm_apply _)
    have nativeComp : free.incidence.atomBondComponent Finset.univ ⟨b, Finset.mem_univ _⟩ = c.val := by
      apply components.injective
      rw [commutes]
      simpa only [decoded] using original
    have nativeMember : b ∈ free.incidence.componentOfClass Finset.univ c.val :=
      (free.incidence.mem_componentOfClass Finset.univ c.val b).mpr ⟨Finset.mem_univ _, nativeComp⟩
    have same := p1218_actual_free_output_degree_sdiff data wf U.lower ∅ (Finset.empty_subset _) b
    have degree : free.incidence.degreeIn Finset.univ b = M.degreeIn Finset.univ (atoms b).val := by
      simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true, Finset.sdiff_empty] using same
    rw [whole, ← decoded]
    exact degree.symm.trans (c.property b nativeMember)
  let map : source ↪ target := ⟨fun c => ⟨components c.val, originalFull c⟩,
    fun c d equal => Subtype.ext (components.injective (congrArg Subtype.val equal))⟩
  exact Nat.card_le_card_of_injective map map.injective

end Boltzmann.Molecule.RawIncidence
