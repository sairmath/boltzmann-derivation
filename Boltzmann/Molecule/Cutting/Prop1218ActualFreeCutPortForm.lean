module

public import Boltzmann.Molecule.Cutting.Prop1218StageThreeFreeCutInitial

/-!
# Actual selected free-cut port forms

On the selected atoms, the actual relined general cut has exactly the
whole-input free-piece port form. The proof connects original indexed
serial chains to directional visibility and reads the actual ordered
selected-port incidence. Inherited ends keep their native status.

The input can itself be an actual earlier cut output: its inherited ends
already carry that history. This result does not identify standalone
atom-free edges or transport a whole later operation sequence.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open OvSegment OvSegment.OriginalPortBridge OvSegment.OriginalCutIncidence
open OvSegment.OriginalCutArity OvSegment.AffectedSegmentPorts
open OvSegment.GeneralCutRaw OvSegment.GeneralCutLinePath OvSegment.GeneralCutSelection
open Definition812OrderedCut Definition812OrderedCut.PortIndex

noncomputable section

variable {M : RawIncidence}

private theorem freeCut_indexed_chain
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (nonemptyAtoms : (M.segmentAtoms segment.firstEdge).Nonempty)
    (first last : Fin (bondEdgesHighToLow segment).length)
    (ordered : first.val ≤ last.val) :
    Relation.ReflTransGen M.OSerialNext
      (bondIndexEquiv segment last).val.val
      (bondIndexEquiv segment first).val.val := by
  by_cases equal : first = last
  · subst last
    exact Relation.ReflTransGen.refl
  have strict : first.val < last.val := by
    have different : first.val ≠ last.val := fun same => equal (Fin.ext same)
    omega
  have firstSame := segment.sameMaximalOvSegment_firstEdge_of_mem
    ((OvSegment.mem_bondsInSegment segment (bondIndexEquiv segment first).val).mp
      (bondIndexEquiv segment first).property)
  have lastSame := segment.sameMaximalOvSegment_firstEdge_of_mem
    ((OvSegment.mem_bondsInSegment segment (bondIndexEquiv segment last).val).mp
      (bondIndexEquiv segment last).property)
  have same := M.sameMaximalOvSegment_trans
    (M.sameMaximalOvSegment_symm lastSame) firstSame
  rcases M.reflTransGen_oSerialNext_total hpath same with forward | reverse
  · exact forward
  · exfalso
    have lower := (AtomAncestor.parentVia_atomBondCountIndex_adjacent
      hpath hacyclic segment hmax nonemptyAtoms first).2.2
    have upper := (AtomAncestor.parentVia_atomBondCountIndex_adjacent
      hpath hacyclic segment hmax nonemptyAtoms last).2.1
    have wrong := M.precedes_of_chain hpath lower reverse upper
    have impossible := (AtomAncestor.precedes_atomBondCountIndex_iff
      hpath hacyclic segment hmax nonemptyAtoms first.succ last.castSucc).mp wrong
    change last.val < first.val + 1 at impossible
    omega

private theorem freeCut_indexed_sees_iff
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (nonemptyAtoms : (M.segmentAtoms segment.firstEdge).Nonempty)
    (port : Incidence.OrderedPort (bondEdgesHighToLow segment).length)
    (target : Fin ((bondEdgesHighToLow segment).length + 1)) :
    M.SeesAtom (orderedOriginalBondPortEquiv hpath segment port).val
      (atomBondCountIndexEquiv hpath hacyclic segment hmax nonemptyAtoms target).val ↔
      ((port.val.2 = .bottom ∧ port.val.1.val < target.val) ∨
        (port.val.2 = .top ∧ target.val < port.val.1.val)) := by
  obtain ⟨⟨index, side⟩, rfl⟩ :=
    (bondPortIndexEquiv (bondEdgesHighToLow segment).length).surjective port
  cases side with
  | bottom =>
      let port := bondPortIndexEquiv (bondEdgesHighToLow segment).length (index, .bottom)
      have side : M.portSide (orderedOriginalBondPortEquiv hpath segment port).val =
          .bottom := orderedOriginalBondPortEquiv_side hpath segment port
      have owner := orderedOriginalBondPortEquiv_atom
        hpath hacyclic segment hmax nonemptyAtoms port
      change M.portAtom (orderedOriginalBondPortEquiv hpath segment port).val =
        (atomBondCountIndexEquiv hpath hacyclic segment hmax nonemptyAtoms
          index.castSucc).val at owner
      have edge := orderedOriginalBondPortEquiv_edge hpath segment index .bottom
      change M.SeesAtom (orderedOriginalBondPortEquiv hpath segment port).val _ ↔
        ((Side.bottom = .bottom ∧ index.val < target.val) ∨
          (Side.bottom = .top ∧ target.val < index.val))
      simp only [reduceCtorEq, true_and, false_and, or_false]
      constructor
      · intro sees
        have order := M.precedes_of_ovParent hpath
          (M.ovParent_of_seesAtom_bottom side sees)
        rw [owner] at order
        exact (AtomAncestor.precedes_atomBondCountIndex_iff
          hpath hacyclic segment hmax nonemptyAtoms target index.castSucc).mp order
      · intro below
        have targetPositive : 0 < target.val := by omega
        have targetBound := target.isLt
        let lower : Fin (bondEdgesHighToLow segment).length :=
          ⟨target.val - 1, by omega⟩
        have lowerNext : lower.succ = target := by
          apply Fin.ext
          change target.val - 1 + 1 = target.val
          omega
        have lowerIncidence := (AtomAncestor.parentVia_atomBondCountIndex_adjacent
          hpath hacyclic segment hmax nonemptyAtoms lower).2.2
        rw [lowerNext] at lowerIncidence
        have chain := freeCut_indexed_chain hpath hacyclic segment hmax nonemptyAtoms
          index lower (by change index.val ≤ target.val - 1; omega)
        refine Or.inl ⟨side, (bondIndexEquiv segment lower).val.val, lowerIncidence, ?_⟩
        simpa only [port, edge] using chain
  | top =>
      let port := bondPortIndexEquiv (bondEdgesHighToLow segment).length (index, .top)
      have side : M.portSide (orderedOriginalBondPortEquiv hpath segment port).val =
          .top := orderedOriginalBondPortEquiv_side hpath segment port
      have owner := orderedOriginalBondPortEquiv_atom
        hpath hacyclic segment hmax nonemptyAtoms port
      change M.portAtom (orderedOriginalBondPortEquiv hpath segment port).val =
        (atomBondCountIndexEquiv hpath hacyclic segment hmax nonemptyAtoms
          index.succ).val at owner
      have edge := orderedOriginalBondPortEquiv_edge hpath segment index .top
      change M.SeesAtom (orderedOriginalBondPortEquiv hpath segment port).val _ ↔
        ((Side.top = .bottom ∧ index.val + 1 < target.val) ∨
          (Side.top = .top ∧ target.val < index.val + 1))
      simp only [reduceCtorEq, true_and, false_and, false_or]
      constructor
      · intro sees
        have order := M.precedes_of_ovParent hpath
          (M.ovParent_of_seesAtom_top side sees)
        rw [owner] at order
        exact (AtomAncestor.precedes_atomBondCountIndex_iff
          hpath hacyclic segment hmax nonemptyAtoms index.succ target).mp order
      · intro above
        have indexBound := index.isLt
        let upper : Fin (bondEdgesHighToLow segment).length := ⟨target.val, by omega⟩
        have upperCurrent : upper.castSucc = target := Fin.ext rfl
        have upperIncidence := (AtomAncestor.parentVia_atomBondCountIndex_adjacent
          hpath hacyclic segment hmax nonemptyAtoms upper).2.1
        rw [upperCurrent] at upperIncidence
        have chain := freeCut_indexed_chain hpath hacyclic segment hmax nonemptyAtoms
          upper index (by change target.val ≤ index.val; omega)
        refine Or.inr ⟨side, (bondIndexEquiv segment upper).val.val, upperIncidence, ?_⟩
        simpa only [port, edge] using chain

private theorem freeCut_ordered_bond_iff {q : ℕ}
    (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (port : Incidence.OrderedPort q) (selected : port.val.1 ∈ A) :
    EdgeFormData.edgeForm A nonempty (Incidence.portEdge A nonempty port) = .bond ↔
      ∃ target ∈ A,
        (port.val.2 = .bottom ∧ port.val.1.val < target.val) ∨
        (port.val.2 = .top ∧ target.val < port.val.1.val) := by
  classical
  rcases port with ⟨⟨atom, side⟩, valid⟩
  cases side with
  | bottom =>
      have forms : EdgeFormData.edgeForm A nonempty
          (Incidence.portEdge A nonempty (Incidence.bottomPort atom valid)) = .bond ↔
          (Arity.selectedBelow A atom).Nonempty := by
        rw [Incidence.portEdge_selected_bottom A nonempty atom selected valid]
        exact Arity.selectedDownForm_bond_iff A ⟨atom, selected, valid⟩
      constructor
      · intro bond
        obtain ⟨target, member⟩ := forms.mp bond
        obtain ⟨chosen, later⟩ := Finset.mem_filter.mp member
        exact ⟨target, chosen, Or.inl ⟨rfl, later⟩⟩
      · rintro ⟨target, chosen, direction⟩
        rcases direction with ⟨_, later⟩ | ⟨impossible, _⟩
        · exact forms.mpr ⟨target, Finset.mem_filter.mpr ⟨chosen, later⟩⟩
        · cases impossible
  | top =>
      by_cases atAnchor : atom = anchor A nonempty
      · subst atom
        constructor
        · intro bond
          change EdgeFormData.edgeForm A nonempty
            (Incidence.portEdge A nonempty (Incidence.topPort (anchor A nonempty) valid)) =
              .bond at bond
          rw [Incidence.portEdge_anchor_top A nonempty valid] at bond
          cases bond
        · rintro ⟨target, chosen, direction⟩
          rcases direction with ⟨impossible, _⟩ | ⟨_, earlier⟩
          · cases impossible
          · have minimum := anchor_le A nonempty chosen
            change target.val < (anchor A nonempty).val at earlier
            change (anchor A nonempty).val ≤ target.val at minimum
            omega
      · let previous := Incidence.selectedPredecessor A nonempty atom selected atAnchor
        have previousData :=
          Incidence.selectedPredecessor_mem_lt A nonempty atom selected atAnchor
        have newBond : EdgeFormData.edgeForm A nonempty
            (Incidence.portEdge A nonempty (Incidence.topPort atom valid)) = .bond := by
          rw [Incidence.portEdge_selected_top A nonempty atom selected valid atAnchor]
          apply (Arity.selectedDownForm_bond_iff A _).mpr
          exact ⟨atom, Finset.mem_filter.mpr ⟨selected, previousData.2⟩⟩
        constructor
        · intro _
          exact ⟨previous, previousData.1, Or.inr ⟨rfl, previousData.2⟩⟩
        · intro _
          exact newBond

private theorem freeCut_original_bond_iff
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (nonemptyAtoms : (M.segmentAtoms segment.firstEdge).Nonempty)
    (A : Finset M.Atom)
    (selected : (A ∩ M.segmentAtoms segment.firstEdge).Nonempty)
    (port : OriginalBondPort segment) (owned : M.portAtom port.val ∈ A) :
    originalBondCutEdgeForm hpath hacyclic segment hmax nonemptyAtoms A selected
      (originalBondCutPortEdge hpath hacyclic segment hmax nonemptyAtoms A selected port) =
        .bond ↔
      ∃ b ∈ A, b ≠ M.portAtom port.val ∧ M.SeesAtom port.val b := by
  classical
  let ordered := (orderedOriginalBondPortEquiv hpath segment).symm port
  let indices := originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms A
  let indicesNonempty :=
    originalSelectedIndices_nonempty hpath hacyclic segment hmax nonemptyAtoms A selected
  let atoms := atomBondCountIndexEquiv hpath hacyclic segment hmax nonemptyAtoms
  have owner : (atoms ordered.val.1).val = M.portAtom port.val :=
    orderedOriginalBondPortEquiv_symm_atom hpath hacyclic segment hmax nonemptyAtoms port
  have selectedIndex : ordered.val.1 ∈ indices := by
    apply (mem_originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms
      A ordered.val.1).mpr
    change (atoms ordered.val.1).val ∈ A
    rw [owner]
    exact owned
  change EdgeFormData.edgeForm indices indicesNonempty
    (Incidence.portEdge indices indicesNonempty ordered) = .bond ↔ _
  rw [freeCut_ordered_bond_iff indices indicesNonempty ordered selectedIndex]
  constructor
  · rintro ⟨target, targetSelected, direction⟩
    let b := (atoms target).val
    have bSelected : b ∈ A :=
      (mem_originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms A target).mp
        targetSelected
    have sees : M.SeesAtom port.val b := by
      have inCoordinates :=
        (freeCut_indexed_sees_iff hpath hacyclic segment hmax nonemptyAtoms
          ordered target).mpr direction
      simpa only [ordered, Equiv.apply_symm_apply] using inCoordinates
    have different : b ≠ M.portAtom port.val := by
      intro same
      have equalValues : (atoms target).val = (atoms ordered.val.1).val :=
        same.trans owner.symm
      have equalIndex : target = ordered.val.1 :=
        atoms.injective (Subtype.ext equalValues)
      rcases direction with ⟨_, later⟩ | ⟨_, earlier⟩
      · rw [equalIndex] at later
        exact Nat.lt_irrefl _ later
      · rw [equalIndex] at earlier
        exact Nat.lt_irrefl _ earlier
    exact ⟨b, bSelected, different, sees⟩
  · rintro ⟨b, bSelected, _, sees⟩
    have portMember : M.portEdge port.val ∈ segment.edges := by
      obtain ⟨bond, incident⟩ := port.property
      rw [incident]
      exact (OvSegment.mem_bondsInSegment segment bond.val).mp bond.property
    have bMember : b ∈ M.segmentAtoms segment.firstEdge := by
      rw [M.segmentAtoms_congr (segment.sameMaximalOvSegment_firstEdge_of_mem portMember)]
      exact M.mem_segmentAtoms_of_seesAtom sees
    let target := atoms.symm ⟨b, bMember⟩
    have targetAtom : (atoms target).val = b :=
      congrArg Subtype.val (atoms.apply_symm_apply ⟨b, bMember⟩)
    have targetSelected : target ∈ indices := by
      apply (mem_originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms
        A target).mpr
      change (atoms target).val ∈ A
      rw [targetAtom]
      exact bSelected
    refine ⟨target, targetSelected, ?_⟩
    apply (freeCut_indexed_sees_iff hpath hacyclic segment hmax nonemptyAtoms
      ordered target).mp
    change M.SeesAtom
      (orderedOriginalBondPortEquiv hpath segment
        ((orderedOriginalBondPortEquiv hpath segment).symm port)).val
      (atoms target).val
    rw [Equiv.apply_symm_apply, targetAtom]
    exact sees

/-- The actual free cut realizes the complete component port form at each
selected literal input port, including inherited fixed and free ends. -/
theorem p1218_selectedCut_actual_port_form
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic)
    (A : Finset M.Atom) {p : M.Port} (hp : M.portAtom p ∈ A) :
    let N := generalCutIncidence hpath hacyclic A
    N.edgeForm (N.portEdge p) = ((CutComponent.whole M).piece A).portForm p := by
  classical
  let N := generalCutIncidence hpath hacyclic A
  let C := (CutComponent.whole M).piece A
  change N.edgeForm (N.portEdge p) = C.portForm p
  have preserved : ¬ C.dead (M.portEdge p) := by
    change ¬ ¬ M.SegmentIntact Finset.univ (M.portEdge p)
    exact fun broken => broken (M.segmentIntact_univ _)
  cases original : M.edgeForm (M.portEdge p) with
  | emptyEnd =>
      exact False.elim (M.edgeForm_portEdge_ne_emptyEnd hpath p original)
  | nonemptyEnd status =>
      have nonbond : M.edgeForm (M.portEdge p) ≠ .bond := by
        intro impossible
        rw [original] at impossible
        cases impossible
      have noContinuation : ¬ C.Continues p := by
        rintro ⟨b, _, _, sees⟩
        exact M.not_seesAtom_of_nonemptyEnd hpath original b sees
      calc
        N.edgeForm (N.portEdge p) = M.edgeForm (M.portEdge p) :=
          generalCutRaw_inherited_portForm hpath hacyclic A p nonbond
        _ = CutComponent.outerForm M p := by
          simp only [CutComponent.outerForm, original]
        _ = C.portForm p := (C.portForm_of_outer preserved noContinuation).symm
  | bond =>
      have bond_iff : N.edgeForm (N.portEdge p) = .bond ↔ C.Continues p := by
        by_cases affected : OriginalPortAffected hpath A p
        · let edgeClass : AffectedOriginalClass hpath A :=
            ⟨M.maximalOvSegmentOf (M.portEdge p), affected.2⟩
          let localPort := affectedPortInCanonicalSegment hpath A p affected
          have localIff := freeCut_original_bond_iff hpath hacyclic
            (canonicalOriginalSegment hpath edgeClass.val)
            (canonicalOriginalSegment_isMaximal hpath edgeClass.val)
            (affectedClass_atoms_nonempty hpath A edgeClass)
            A (affectedClass_selected_nonempty hpath A edgeClass) localPort hp
          change (generalCutRaw hpath hacyclic A).edgeForm
              ((generalCutRaw hpath hacyclic A).portEdge localPort.val) = .bond ↔
            C.Continues p
          rw [generalCutRaw_portEdge_affected hpath hacyclic A ⟨edgeClass, localPort⟩,
            generalCutRaw_edgeForm_named]
          exact localIff
        · let edge : UntouchedOriginalEdge hpath A := ⟨M.portEdge p, affected⟩
          have currentBond : N.edgeForm (N.portEdge p) = .bond := by
            change (generalCutRaw hpath hacyclic A).edgeForm
              ((generalCutRaw hpath hacyclic A).portEdge p) = .bond
            rw [generalCutRaw_portEdge_untouched hpath hacyclic A p affected,
              generalCutRaw_untouched_edgeForm]
            exact original
          obtain ⟨q, sameEdge, opposite⟩ := M.exists_other_port_of_bond hpath original
          have selectedQ : M.portAtom q ∈ A :=
            (untouchedOriginalBond_port_selection_iff hpath A edge original
              p q rfl sameEdge).mp hp
          have continuation : C.Continues p :=
            ⟨M.portAtom q, selectedQ,
              M.portAtom_ne_of_bond_ports hacyclic original sameEdge opposite,
              M.seesAtom_of_bond_ports sameEdge opposite⟩
          exact ⟨fun _ => continuation, fun _ => currentBond⟩
      by_cases continuation : C.Continues p
      · exact (bond_iff.mpr continuation).trans
          (C.portForm_of_continues preserved continuation).symm
      · have notBond : N.edgeForm (N.portEdge p) ≠ .bond :=
          fun bond => continuation (bond_iff.mp bond)
        have notFixed : N.edgeForm (N.portEdge p) ≠ .nonemptyEnd .fixed := by
          intro fixedForm
          have originalFixed := (p1218_selectedCut_fixed_iff hpath hacyclic A hp).mp
            ((p1218_selectedCut_portForm hpath hacyclic A hp).trans fixedForm)
          rw [original] at originalFixed
          cases originalFixed
        have notEmpty : N.edgeForm (N.portEdge p) ≠ .emptyEnd :=
          N.edgeForm_portEdge_ne_emptyEnd
            (generalCutIncidence_linePathWellFormed hpath hacyclic A) p
        have freeForm : N.edgeForm (N.portEdge p) = .nonemptyEnd .free := by
          cases current : N.edgeForm (N.portEdge p) with
          | bond => exact False.elim (notBond current)
          | emptyEnd => exact False.elim (notEmpty current)
          | nonemptyEnd status =>
              cases status with
              | fixed => exact False.elim (notFixed current)
              | free => rfl
        calc
          N.edgeForm (N.portEdge p) = .nonemptyEnd .free := freeForm
          _ = CutComponent.outerForm M p := by
            simp only [CutComponent.outerForm, original]
          _ = C.portForm p := (C.portForm_of_outer preserved continuation).symm

end
end Boltzmann.Molecule.RawIncidence
