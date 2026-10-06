module

public import Boltzmann.Estimates.Prop97ActualRecLargeMarkedFreePortGeometry
public import Boltzmann.Molecule.Cutting.Prop1218ActualFreeCutPortForm
public import Boltzmann.Molecule.Cutting.Prop1218ActualFreeSelectedBonds
public import Boltzmann.Molecule.Cutting.ToyCutLayerPortBounds
public import Boltzmann.Molecule.Cutting.ToyCutOutputGraph

/-!
# Literal marked free ports on the actual general-cut carrier

The SAME marked thin union is parent convex. An actual selected bond then
has its two original adjacent ports, so its complete original port fiber
is selected. This gives exactly the toy free-cut form and edge-sharing
relation on retained ports, including O atoms and inherited ends.

This is a port correspondence, not an identification of whole molecules
or a transport of the marked tally. Atom-free edge and subsequent cut
history transport remain separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open OvSegment.GeneralCutRaw OvSegment.GeneralCutLinePath OvSegment.GeneralCutSelection
open MoleculeData.GeneralCutComponents

noncomputable section

private theorem convex_cut_bond_original_pair
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (A : Finset M.Atom)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen M.Parent a c → Relation.TransGen M.Parent c b → c ∈ A)
    (p q : M.Port)
    (bond : (generalCutIncidence path acyclic A).edgeForm
      ((generalCutIncidence path acyclic A).portEdge p) = .bond)
    (same : (generalCutIncidence path acyclic A).portEdge q =
      (generalCutIncidence path acyclic A).portEdge p)
    (opposite : M.portSide q ≠ M.portSide p) :
    M.portEdge q = M.portEdge p ∧ M.edgeForm (M.portEdge p) = .bond := by
  cases side : M.portSide p with
  | bottom =>
      have other : M.portSide q = .top := by
        cases hq : M.portSide q with
        | bottom => exact False.elim (opposite (hq.trans side.symm))
        | top => rfl
      obtain ⟨edge, form⟩ := p1218_generalCut_convex_bond_original_ports
        path acyclic A convex p q bond same.symm side other
      exact ⟨edge.symm, form⟩
  | top =>
      have other : M.portSide q = .bottom := by
        cases hq : M.portSide q with
        | bottom => rfl
        | top => exact False.elim (opposite (hq.trans side.symm))
      have qBond : (generalCutIncidence path acyclic A).edgeForm
          ((generalCutIncidence path acyclic A).portEdge q) = .bond := by
        rw [same]
        exact bond
      obtain ⟨edge, form⟩ := p1218_generalCut_convex_bond_original_ports
        path acyclic A convex q p qBond same other side
      exact ⟨edge, (congrArg M.edgeForm edge).symm.trans form⟩

private theorem convex_cut_bond_all_ports_selected
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (A : Finset M.Atom)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen M.Parent a c → Relation.TransGen M.Parent c b → c ∈ A)
    (p : M.Port) (selected : M.portAtom p ∈ A)
    (bond : (generalCutIncidence path acyclic A).edgeForm
      ((generalCutIncidence path acyclic A).portEdge p) = .bond) :
    ∀ r : M.Port, M.portEdge r = M.portEdge p → M.portAtom r ∈ A := by
  let N := generalCutIncidence path acyclic A
  obtain ⟨q, same, opposite⟩ := N.exists_other_port_of_bond
    (generalCutIncidence_linePathWellFormed path acyclic A) bond
  have originalOpposite : M.portSide q ≠ M.portSide p := opposite
  have original := convex_cut_bond_original_pair path acyclic A convex
    p q bond same originalOpposite
  have qSelected : M.portAtom q ∈ A :=
    (generalCutIncidence_bond_port_selection_iff path acyclic A
      (N.portEdge p) bond p q rfl same).mp selected
  intro r edge
  by_cases side : M.portSide r = M.portSide p
  · have equal : r = p := M.eq_of_portEdge_eq_of_portSide_eq path edge side
    simpa only [equal] using selected
  · have qSide : M.portSide r = M.portSide q := by
      cases hp : M.portSide p <;> cases hq : M.portSide q <;>
        cases hr : M.portSide r <;> simp_all
    have equal : r = q := M.eq_of_portEdge_eq_of_portSide_eq path
      (edge.trans original.1.symm) qSide
    simpa only [equal] using qSelected

open scoped Classical in
private theorem convex_selected_cut_form
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (A : Finset M.Atom)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen M.Parent a c → Relation.TransGen M.Parent c b → c ∈ A)
    (p : M.Port) (selected : M.portAtom p ∈ A) :
    (generalCutIncidence path acyclic A).edgeForm
        ((generalCutIncidence path acyclic A).portEdge p) =
      if M.ToyCutCrosses A (M.portEdge p) then .nonemptyEnd .free
      else M.edgeForm (M.portEdge p) := by
  classical
  let N := generalCutIncidence path acyclic A
  cases original : M.edgeForm (M.portEdge p) with
  | emptyEnd => exact False.elim (M.edgeForm_portEdge_ne_emptyEnd path p original)
  | nonemptyEnd status =>
      have noCross : ¬ M.ToyCutCrosses A (M.portEdge p) := by
        rintro ⟨_, q, same, outside⟩
        have equal : q = p := M.nonemptyEnd_unique_port path original same rfl
        exact outside (by simpa only [equal] using selected)
      rw [ite_eq_right noCross]
      simpa only [original] using generalCutRaw_inherited_portForm path acyclic A p
        (by rw [original]; intro impossible; cases impossible)
  | bond =>
      by_cases cross : M.ToyCutCrosses A (M.portEdge p)
      · rw [ite_eq_left cross]
        have notBond : N.edgeForm (N.portEdge p) ≠ .bond := by
          intro actualBond
          obtain ⟨_, q, same, outside⟩ := cross
          exact outside (convex_cut_bond_all_ports_selected
            path acyclic A convex p selected actualBond q same)
        have notFixed : N.edgeForm (N.portEdge p) ≠ .nonemptyEnd .fixed := by
          intro fixed
          have originalFixed := (p1218_selectedCut_fixed_iff path acyclic A selected).mp
            ((p1218_selectedCut_portForm path acyclic A selected).trans fixed)
          rw [original] at originalFixed
          cases originalFixed
        have notEmpty : N.edgeForm (N.portEdge p) ≠ .emptyEnd :=
          N.edgeForm_portEdge_ne_emptyEnd
            (generalCutIncidence_linePathWellFormed path acyclic A) p
        cases current : N.edgeForm (N.portEdge p) with
        | bond => exact False.elim (notBond current)
        | emptyEnd => exact False.elim (notEmpty current)
        | nonemptyEnd status =>
            cases status with
            | fixed => exact False.elim (notFixed current)
            | free => rfl
      · rw [ite_eq_right cross]
        let C := (CutComponent.whole M).piece A
        obtain ⟨q, same, opposite⟩ := M.exists_other_port_of_bond path original
        have qSelected : M.portAtom q ∈ A := by
          by_contra outside
          exact cross ⟨⟨p, rfl, selected⟩, q, same, outside⟩
        have preserved : ¬ C.dead (M.portEdge p) := by
          change ¬ ¬ M.SegmentIntact Finset.univ (M.portEdge p)
          exact fun broken => broken (M.segmentIntact_univ _)
        have continues : C.Continues p :=
          ⟨M.portAtom q, qSelected,
            M.portAtom_ne_of_bond_ports acyclic original same opposite,
            M.seesAtom_of_bond_ports same opposite⟩
        exact (p1218_selectedCut_actual_port_form M path acyclic A selected).trans
          (C.portForm_of_continues preserved continues)

private theorem convex_selected_cut_port_fiber
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (A : Finset M.Atom)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen M.Parent a c → Relation.TransGen M.Parent c b → c ∈ A)
    (p q : M.Port) (pSelected : M.portAtom p ∈ A) (qSelected : M.portAtom q ∈ A) :
    (generalCutIncidence path acyclic A).portEdge p =
      (generalCutIncidence path acyclic A).portEdge q ↔ M.portEdge p = M.portEdge q := by
  let N := generalCutIncidence path acyclic A
  have nPath := generalCutIncidence_linePathWellFormed path acyclic A
  constructor
  · intro same
    by_cases sides : M.portSide p = M.portSide q
    · have equal : p = q := N.eq_of_portEdge_eq_of_portSide_eq nPath same sides
      exact congrArg M.portEdge equal
    · have actualBond : N.edgeForm (N.portEdge p) = .bond := by
        cases form : N.edgeForm (N.portEdge p) with
        | emptyEnd => exact False.elim (N.edgeForm_portEdge_ne_emptyEnd nPath p form)
        | nonemptyEnd status =>
            have equal : p = q := N.nonemptyEnd_unique_port nPath form rfl same.symm
            exact False.elim (sides (congrArg M.portSide equal))
        | bond => rfl
      exact (convex_cut_bond_original_pair path acyclic A convex
        p q actualBond same.symm (Ne.symm sides)).1.symm
  · intro same
    by_cases sides : M.portSide p = M.portSide q
    · have equal : p = q := M.eq_of_portEdge_eq_of_portSide_eq path same sides
      exact congrArg N.portEdge equal
    · cases hp : M.portSide p with
      | bottom =>
          have hq : M.portSide q = .top := by
            cases hq : M.portSide q with
            | bottom => exact False.elim (sides (hp.trans hq.symm))
            | top => rfl
          exact p1218_generalCut_selected_original_edge path acyclic A
            p q hp hq pSelected qSelected same
      | top =>
          have hq : M.portSide q = .bottom := by
            cases hq : M.portSide q with
            | bottom => rfl
            | top => exact False.elim (sides (hp.trans hq.symm))
          exact (p1218_generalCut_selected_original_edge path acyclic A
            q p hq hp qSelected pSelected same.symm).symm

/-- Corresponding free ports decode to exactly the same selected original
port. The map is independent of phase data or the marked UP run. -/
def q97ActualMarkedFreePortEquiv (data : MoleculeData) (wf : data.WellFormed)
    (Y : Finset data.incidence.Atom) :
    (data.toyCutOutput wf Y true).incidence.Port ≃
      (generalCutOutputData data wf Y true).incidence.Port :=
  (data.toyCutOutputPorts wf Y true).trans
    (generalCutOutputPortEquiv data wf Y true).symm

/-- On the SAME marked thin union, corresponding actual general and toy
free ports have identical forms and identical edge-sharing fibers. This
includes inherited ends and serial O atoms; no IsCMolecule is assumed. -/
theorem q97_actual_marked_thin_free_port_forms
    (data : MoleculeData) (wf : data.WellFormed) (R : data.layers.Refinement)
    (empty : R.deleted = ∅)
    (ordered : ∀ a b : data.incidence.Atom, data.incidence.Parent a b →
      (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer data.layers.bounds) {J : Type*}
    (X : J → Finset data.incidence.Atom) :
    let Y := data.incidence.p1211MarkedUnion (R.atomsThinIcc lower upper) X
    let toy := data.toyCutOutput wf Y true
    let actual := generalCutOutputData data wf Y true
    let ports := q97ActualMarkedFreePortEquiv data wf Y
    (∀ p : toy.incidence.Port,
      actual.incidence.edgeForm (actual.incidence.portEdge (ports p)) =
        toy.incidence.edgeForm (toy.incidence.portEdge p)) ∧
    (∀ p q : toy.incidence.Port,
      actual.incidence.portEdge (ports p) = actual.incidence.portEdge (ports q) ↔
        toy.incidence.portEdge p = toy.incidence.portEdge q) := by
  classical
  intro Y toy actual ports
  let toyDecode := data.toyCutOutputPorts wf Y true
  let actualDecode := generalCutOutputPortEquiv data wf Y true
  have decode (p : toy.incidence.Port) : actualDecode (ports p) = toyDecode p :=
    actualDecode.apply_symm_apply (toyDecode p)
  have selected (p : toy.incidence.Port) :
      data.incidence.portAtom (toyDecode p).val ∈ Y :=
    of_decide_eq_true (toyDecode p).property
  have convex := q97_actual_marked_thin_union_parent_convex
    data.incidence data.layers R empty ordered lower upper X
  constructor
  · intro p
    have actualForm := (p1218_actual_output_literal_decoders data wf Y true).2.2.1 (ports p)
    rw [decode] at actualForm
    have rawForm := convex_selected_cut_form wf.linePathWellFormed wf.parentAcyclic
      Y convex (toyDecode p).val (selected p)
    have toyForm := data.toyCutOutput_port_edgeForm wf Y true p
    exact actualForm.trans (rawForm.trans toyForm.symm)
  · intro p q
    let realization := generalCutOutputRealization data wf Y true
    have incident (r : actual.incidence.Port) : actual.incidence.portEdge r =
        realization.edgeEquiv (realization.portEquiv.symm r).edge := by
      simpa only [Equiv.apply_symm_apply] using
        realization.portEdge_map (realization.portEquiv.symm r)
    have actualFiber : actual.incidence.portEdge (ports p) =
        actual.incidence.portEdge (ports q) ↔
        (generalCutIncidence wf.linePathWellFormed wf.parentAcyclic Y).portEdge
          (toyDecode p).val =
        (generalCutIncidence wf.linePathWellFormed wf.parentAcyclic Y).portEdge
          (toyDecode q).val := by
      rw [incident (ports p), incident (ports q), realization.edgeEquiv.apply_eq_iff_eq]
      constructor
      · intro same
        have values := congrArg Subtype.val same
        change (generalCutIncidence wf.linePathWellFormed wf.parentAcyclic Y).portEdge
          (actualDecode (ports p)).val =
          (generalCutIncidence wf.linePathWellFormed wf.parentAcyclic Y).portEdge
          (actualDecode (ports q)).val at values
        simpa only [decode] using values
      · intro same
        apply Subtype.ext
        change (generalCutIncidence wf.linePathWellFormed wf.parentAcyclic Y).portEdge
          (actualDecode (ports p)).val =
          (generalCutIncidence wf.linePathWellFormed wf.parentAcyclic Y).portEdge
          (actualDecode (ports q)).val
        simpa only [decode] using same
    exact actualFiber.trans
      ((convex_selected_cut_port_fiber wf.linePathWellFormed wf.parentAcyclic
        Y convex (toyDecode p).val (toyDecode q).val (selected p) (selected q)).trans
        (data.toyCutOutput_portEdge_eq_iff wf Y true p q).symm)

end
end Boltzmann.Molecule.RawIncidence
