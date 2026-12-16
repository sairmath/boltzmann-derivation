module

public import Boltzmann.Molecule.ActualCutCopyStarCoverage
public import Boltzmann.Molecule.ActualCutClassReflection
public import Boltzmann.Molecule.ActualNestedConsumedMask

/-!
# Same-class nonempty STARs in the actual free child

Two literal original nonempty STARs in the same maximal O-class, both
allocated to the actual free child, remain in one native child class.
The selected-chain proof uses the actual ordered port incidence, including
the top free boundary, the last selected downward free end, and inherited
free ends. No bond-preservation, output-class, or regularity premise occurs.

Ignored draft: no compilation by this agent; root owns the only compiler.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFreeChildClassPreservation

open Classical Definition812OrderedCut
open RawIncidence.OvSegment AffectedSegmentPorts GeneralCutRaw GeneralCutLinePath
open GeneralCutStarData GeneralCutAnchors OriginalPortBridge OriginalCutIncidence
open GeneralCutRegular GeneralCutArity
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers ActualCutStarVectorSplit

noncomputable section

private theorem canonical_bond_class {M : RawIncidence} (hp : M.LinePathWellFormed)
    (c : M.MaximalOvSegment) (b : OriginalBond (canonicalOriginalSegment hp c)) :
    M.maximalOvSegmentOf b.val.val = c := by
  apply (M.existsUnique_maximalOvSegment b.val.val).unique
    (M.mem_maximalOvSegmentOf b.val.val)
  rw [← canonicalOriginalSegment_edges hp c]
  exact List.mem_toFinset.mpr ((mem_bondsInSegment _ _).mp b.property)

private theorem opposite_impossible_at_end {M : RawIncidence}
    (hp : M.LinePathWellFormed) {e : M.Edge} {status : EndStatus}
    (form : M.edgeForm e = .nonemptyEnd status) {a b : M.Atom}
    (bottom : M.EdgeAtAtomOnSide a .bottom e)
    (top : M.EdgeAtAtomOnSide b .top e) : False := by
  obtain ⟨p, _, ps, pe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp bottom
  obtain ⟨q, _, qs, qe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp top
  have equal := M.nonemptyEnd_unique_port hp form pe qe
  have sides := congrArg M.portSide equal
  rw [ps, qs] at sides
  cases sides

private theorem adjacent_unique_at_end {M : RawIncidence}
    (hp : M.LinePathWellFormed) {e a b : M.Edge} {status : EndStatus}
    (form : M.edgeForm e = .nonemptyEnd status)
    (first : M.OSerialAdjacent e a) (second : M.OSerialAdjacent e b) : a = b := by
  rcases first with first | first <;> rcases second with second | second
  · exact hp.oSerialNext_right_unique first second
  · exact False.elim (opposite_impossible_at_end hp form
      (M.serialAt_oSerialAtom first).1 (M.serialAt_oSerialAtom second).2.1)
  · exact False.elim (opposite_impossible_at_end hp form
      (M.serialAt_oSerialAtom second).1 (M.serialAt_oSerialAtom first).2.1)
  · exact hp.oSerialNext_left_unique first second

private theorem adjacent_not_empty {M : RawIncidence} (hp : M.LinePathWellFormed)
    {e a : M.Edge} (adjacent : M.OSerialAdjacent e a) : M.edgeForm a ≠ .emptyEnd := by
  intro empty
  have incident : ∃ atom side, M.EdgeAtAtomOnSide atom side a := by
    rcases adjacent with next | next
    · exact ⟨_, .top, (M.serialAt_oSerialAtom next).2.1⟩
    · exact ⟨_, .bottom, (M.serialAt_oSerialAtom next).1⟩
  obtain ⟨atom, side, atSide⟩ := incident
  obtain ⟨p, _, _, pe⟩ := (M.edgeAtAtomOnSide_iff atom side a).mp atSide
  have member := (M.mem_portsOfEdge a p).mpr pe
  rw [M.portsOfEdge_eq_empty_of_emptyEnd hp.emptyEndArity empty] at member
  exact Finset.notMem_empty p member

/-- An end in a class containing a bond has a genuine adjacent bond.
Two end neighbors cannot hide a further bond: their unique port closes
the O-class after those two edges. -/
private theorem end_has_adjacent_bond {M : RawIncidence}
    (hp : M.LinePathWellFormed) {e root : M.Edge} {status : EndStatus}
    (form : M.edgeForm e = .nonemptyEnd status) (rootBond : M.edgeForm root = .bond)
    (same : M.SameMaximalOvSegment e root) :
    ∃ neighbor : M.Edge, M.edgeForm neighbor = .bond ∧ M.OSerialAdjacent e neighbor := by
  rcases Relation.ReflTransGen.cases_head same with equal | ⟨neighbor, step, _rest⟩
  · rw [equal, rootBond] at form
    cases form
  · cases neighborForm : M.edgeForm neighbor with
    | bond => exact ⟨neighbor, neighborForm, step⟩
    | emptyEnd => exact False.elim (adjacent_not_empty hp step neighborForm)
    | nonemptyEnd neighborStatus =>
        have within : ∀ x, M.SameMaximalOvSegment e x → x = e ∨ x = neighbor := by
          intro x path
          induction path with
          | refl => exact Or.inl rfl
          | @tail x y before next ih =>
              rcases ih with rfl | rfl
              · exact Or.inr (adjacent_unique_at_end hp form next step)
              · exact Or.inl (adjacent_unique_at_end hp neighborForm next
                  (step.elim Or.inr Or.inl))
        rcases within root same with equal | equal
        · rw [equal, form] at rootBond
          cases rootBond
        · rw [equal, neighborForm] at rootBond
          cases rootBond

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "M" => data.incidence
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wf selection)
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wf selection true)

private theorem ordered_port_readback
    (c : AffectedOriginalClass (hp) selection)
    (p : Incidence.OrderedPort (bondEdgesHighToLow (canonicalOriginalSegment (hp) c.val)).length) :
    (Whole).portEdge (orderedOriginalBondPortEquiv (hp) (canonicalOriginalSegment (hp) c.val) p).val =
      generalCutEdgeNaming (hp) (ha) selection
        (Sum.inr ⟨c, Incidence.portEdge (affectedSelectedIndices (hp) (ha) selection c)
          (affectedSelectedIndices_nonempty (hp) (ha) selection c) p⟩) := by
  change (generalCutRaw (hp) (ha) selection).portEdge _ = _
  rw [generalCutRaw_portEdge_affected (hp) (ha) selection
    ⟨c, orderedOriginalBondPortEquiv (hp) (canonicalOriginalSegment (hp) c.val) p⟩]
  apply congrArg (generalCutEdgeNaming (hp) (ha) selection)
  apply congrArg Sum.inr
  apply congrArg (fun edge => Sigma.mk c edge)
  exact originalBondCutPortEdge_apply_ordered (hp) (ha) _
    (canonicalOriginalSegment_isMaximal (hp) c.val)
    (affectedClass_atoms_nonempty (hp) selection c) selection
    (affectedClass_selected_nonempty (hp) selection c) p

private theorem ordered_internal_same
    (c : AffectedOriginalClass (hp) selection)
    (i : Fin ((bondEdgesHighToLow (canonicalOriginalSegment (hp) c.val)).length + 1))
    (positive : 0 < i.val)
    (bounded : i.val < (bondEdgesHighToLow (canonicalOriginalSegment (hp) c.val)).length) :
    (Whole).SameMaximalOvSegment
      ((Whole).portEdge (orderedOriginalBondPortEquiv (hp)
        (canonicalOriginalSegment (hp) c.val) (Incidence.bottomPort i bounded)).val)
      ((Whole).portEdge (orderedOriginalBondPortEquiv (hp)
        (canonicalOriginalSegment (hp) c.val) (Incidence.topPort i positive)).val) := by
  let seg := canonicalOriginalSegment (hp) c.val
  let p := orderedOriginalBondPortEquiv (hp) seg (Incidence.bottomPort i bounded)
  let q := orderedOriginalBondPortEquiv (hp) seg (Incidence.topPort i positive)
  have atomEq : (M).portAtom p.val = (M).portAtom q.val := by
    rw [orderedOriginalBondPortEquiv_atom (hp) (ha) _
      (canonicalOriginalSegment_isMaximal (hp) c.val)
      (affectedClass_atoms_nonempty (hp) selection c),
      orderedOriginalBondPortEquiv_atom (hp) (ha) _
      (canonicalOriginalSegment_isMaximal (hp) c.val)
      (affectedClass_atoms_nonempty (hp) selection c)]
    rfl
  obtain ⟨pb, pe⟩ := p.property
  obtain ⟨qb, qe⟩ := q.property
  have same : (M).SameMaximalOvSegment ((M).portEdge p.val) ((M).portEdge q.val) := by
    rw [pe, qe]
    exact (M).sameMaximalOvSegment_trans
      ((M).sameMaximalOvSegment_symm (seg.sameMaximalOvSegment_firstEdge_of_mem
        ((mem_bondsInSegment seg pb.val).mp pb.property)))
      (seg.sameMaximalOvSegment_firstEdge_of_mem
        ((mem_bondsInSegment seg qb.val).mp qb.property))
  rcases (M).eq_or_serialPortsAt_of_sameMaximalOvSegment (hp) (ha) atomEq same with
    equal | ⟨kind, serial⟩
  · have sides := congrArg (M).portSide equal
    rw [orderedOriginalBondPortEquiv_side, orderedOriginalBondPortEquiv_side] at sides
    cases sides
  · have pair := generalCutIncidence_serialPair_of_original_ports (hp) (ha) selection
      p.val q.val serial
    rcases pair with forward | backward
    · exact (Whole).sameMaximalOvSegment_of_serialAt_oAtom kind forward
    · exact (Whole).sameMaximalOvSegment_symm
        ((Whole).sameMaximalOvSegment_of_serialAt_oAtom kind backward)

/-- The selected ordered spine is connected by its actual predecessor
incidence, not by reflection of an affected original class. -/
private theorem selected_ordered_ports_same
    (c : AffectedOriginalClass (hp) selection)
    (p q : Incidence.OrderedPort (bondEdgesHighToLow (canonicalOriginalSegment (hp) c.val)).length)
    (pSelected : p.val.1 ∈ affectedSelectedIndices (hp) (ha) selection c)
    (qSelected : q.val.1 ∈ affectedSelectedIndices (hp) (ha) selection c) :
    (Whole).SameMaximalOvSegment
      ((Whole).portEdge (orderedOriginalBondPortEquiv (hp) (canonicalOriginalSegment (hp) c.val) p).val)
      ((Whole).portEdge (orderedOriginalBondPortEquiv (hp) (canonicalOriginalSegment (hp) c.val) q).val) := by
  let seg := canonicalOriginalSegment (hp) c.val
  let n := (bondEdgesHighToLow seg).length
  let A := affectedSelectedIndices (hp) (ha) selection c
  have nonempty := affectedSelectedIndices_nonempty (hp) (ha) selection c
  let a := anchor A nonempty
  let aPort : Incidence.OrderedPort n := if down : a.val < n then
      Incidence.bottomPort a down
    else Incidence.topPort a (by
      have positive : 0 < n := affectedOriginalBondCount_positive (hp) (ha) selection c
      have bound := a.isLt
      omega)
  have aAtom : aPort.val.1 = a := by dsimp only [aPort]; split <;> rfl
  have atSameAtom (r s : Incidence.OrderedPort n) (atAtom : r.val.1 = s.val.1) :
      (Whole).SameMaximalOvSegment
        ((Whole).portEdge (orderedOriginalBondPortEquiv (hp) seg r).val)
        ((Whole).portEdge (orderedOriginalBondPortEquiv (hp) seg s).val) := by
    rcases r with ⟨⟨i, rs⟩, rv⟩
    rcases s with ⟨⟨j, ss⟩, sv⟩
    change i = j at atAtom
    subst j
    cases rs <;> cases ss
    · exact Relation.ReflTransGen.refl
    · exact ordered_internal_same data wf selection c i sv rv
    · exact (Whole).sameMaximalOvSegment_symm
        (ordered_internal_same data wf selection c i rv sv)
    · exact Relation.ReflTransGen.refl
  have toAnchor (r : Incidence.OrderedPort n) (chosen : r.val.1 ∈ A) :
      (Whole).SameMaximalOvSegment
        ((Whole).portEdge (orderedOriginalBondPortEquiv (hp) seg r).val)
        ((Whole).portEdge (orderedOriginalBondPortEquiv (hp) seg aPort).val) := by
    have byIndex : ∀ k : ℕ, ∀ r : Incidence.OrderedPort n,
        r.val.1.val = k → r.val.1 ∈ A →
        (Whole).SameMaximalOvSegment
          ((Whole).portEdge (orderedOriginalBondPortEquiv (hp) seg r).val)
          ((Whole).portEdge (orderedOriginalBondPortEquiv (hp) seg aPort).val) := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
          intro r index chosen
          by_cases atAnchor : r.val.1 = a
          · exact atSameAtom r aPort (atAnchor.trans aAtom.symm)
          · have minimum := anchor_le A nonempty chosen
            have positive : 0 < r.val.1.val := by
              have different : r.val.1.val ≠ a.val := fun eq => atAnchor (Fin.ext eq)
              omega
            let previous := Incidence.selectedPredecessor A nonempty r.val.1 chosen atAnchor
            have earlier := Incidence.selectedPredecessor_mem_lt A nonempty r.val.1 chosen atAnchor
            have bounded : previous.val < n := by have bound := r.val.1.isLt; omega
            let previousPort := Incidence.bottomPort previous bounded
            have previousResult := ih previous.val (by omega) previousPort rfl earlier.1
            have topRead :
                (Whole).portEdge (orderedOriginalBondPortEquiv (hp) seg
                  (Incidence.topPort r.val.1 positive)).val =
                (Whole).portEdge (orderedOriginalBondPortEquiv (hp) seg previousPort).val := by
              rw [ordered_port_readback, ordered_port_readback,
                Incidence.portEdge_selected_top A nonempty r.val.1 chosen positive atAnchor,
                Incidence.portEdge_selected_bottom A nonempty previous earlier.1 bounded]
            have first := atSameAtom r (Incidence.topPort r.val.1 positive) rfl
            rw [topRead] at first
            exact (Whole).sameMaximalOvSegment_trans first previousResult
    exact byIndex r.val.1.val r rfl chosen
  exact (Whole).sameMaximalOvSegment_trans (toAnchor p pSelected)
    ((Whole).sameMaximalOvSegment_symm (toAnchor q qSelected))

/-- A selected inherited end attaches to its genuine adjacent original
bond. The affected class supplies that bond; fixed/free endpoint statuses
are not used as an additional regularity assumption. -/
private theorem selected_port_bond_representative
    (c : AffectedOriginalClass (hp) selection) (p : (M).Port)
    (pClass : (M).maximalOvSegmentOf ((M).portEdge p) = c.val)
    (selected : (M).portAtom p ∈ selection) :
    ∃ q : OriginalBondPort (canonicalOriginalSegment (hp) c.val),
      (M).portAtom q.val ∈ selection ∧
      (Whole).SameMaximalOvSegment ((Whole).portEdge p) ((Whole).portEdge q.val) := by
  let seg := canonicalOriginalSegment (hp) c.val
  have member {e : (M).Edge} (cls : (M).maximalOvSegmentOf e = c.val) : e ∈ seg.edges := by
    apply List.mem_toFinset.mp
    rw [canonicalOriginalSegment_edges]
    exact cls ▸ (M).mem_maximalOvSegmentOf e
  by_cases pBond : (M).edgeForm ((M).portEdge p) = .bond
  · let b : OriginalBond seg := ⟨⟨(M).portEdge p, pBond⟩,
      (mem_bondsInSegment seg _).mpr (member pClass)⟩
    exact ⟨⟨p, ⟨b, rfl⟩⟩, selected, Relation.ReflTransGen.refl⟩
  · have pNonempty : ∃ status, (M).edgeForm ((M).portEdge p) = .nonemptyEnd status := by
      cases form : (M).edgeForm ((M).portEdge p) with
      | bond => exact False.elim (pBond form)
      | nonemptyEnd status => exact ⟨status, rfl⟩
      | emptyEnd =>
          have incident := ((M).mem_portsOfEdge ((M).portEdge p) p).mpr rfl
          rw [(M).portsOfEdge_eq_empty_of_emptyEnd (hp).emptyEndArity form] at incident
          exact False.elim (Finset.notMem_empty p incident)
    obtain ⟨status, pForm⟩ := pNonempty
    let root : OriginalBond seg := bondIndexEquiv seg
      ⟨0, affectedOriginalBondCount_positive (hp) (ha) selection c⟩
    have sameRoot : (M).SameMaximalOvSegment ((M).portEdge p) root.val.val := by
      apply ((M).maximalOvSegmentEdges_eq_iff _ _).mp
      exact congrArg Subtype.val (pClass.trans (canonical_bond_class (hp) c.val root).symm)
    obtain ⟨neighbor, neighborBond, adjacent⟩ :=
      end_has_adjacent_bond (hp) pForm root.val.property sameRoot
    have neighborClass : (M).maximalOvSegmentOf neighbor = c.val := by
      exact (Subtype.ext (((M).maximalOvSegmentEdges_eq_iff _ _).mpr
        ((M).sameMaximalOvSegment_of_oSerialAdjacent adjacent))).symm.trans pClass
    let bond : OriginalBond seg := ⟨⟨neighbor, neighborBond⟩,
      (mem_bondsInSegment seg _).mpr (member neighborClass)⟩
    have paired : ∃ q : (M).Port, (M).portEdge q = neighbor ∧
        (M).portAtom q = (M).portAtom p ∧ (M).atomKind ((M).portAtom p) = .O ∧
        (M).SerialPortsAt p q := by
      rcases adjacent with ⟨atom, kind, serial⟩ | ⟨atom, kind, serial⟩
      · obtain ⟨p', pa, ps, pe⟩ := ((M).edgeAtAtomOnSide_iff _ _ _).mp serial.1
        obtain ⟨q, qa, qs, qe⟩ := ((M).edgeAtAtomOnSide_iff _ _ _).mp serial.2.1
        have pEq := (M).nonemptyEnd_unique_port (hp) pForm pe rfl
        subst p'
        refine ⟨q, qe, qa.trans pa.symm, by simpa only [pa] using kind,
          pa.trans qa.symm, ?_, ?_⟩
        · simp only [ps, qs, ne_eq, reduceCtorEq, not_false_eq_true]
        · rw [qe]
          exact serial.2.2
      · obtain ⟨q, qa, qs, qe⟩ := ((M).edgeAtAtomOnSide_iff _ _ _).mp serial.1
        obtain ⟨p', pa, ps, pe⟩ := ((M).edgeAtAtomOnSide_iff _ _ _).mp serial.2.1
        have pEq := (M).nonemptyEnd_unique_port (hp) pForm pe rfl
        subst p'
        refine ⟨q, qe, qa.trans pa.symm, by simpa only [pa] using kind,
          pa.trans qa.symm, ?_, ?_⟩
        · simp only [ps, qs, ne_eq, reduceCtorEq, not_false_eq_true]
        · rw [qe]
          exact serial.2.2.symm
    obtain ⟨q, qe, qa, kind, serial⟩ := paired
    have pair := generalCutIncidence_serialPair_of_original_ports (hp) (ha) selection p q serial
    refine ⟨⟨q, ⟨bond, qe⟩⟩, by simpa only [qa] using selected, ?_⟩
    rcases pair with forward | backward
    · exact (Whole).sameMaximalOvSegment_of_serialAt_oAtom kind forward
    · exact (Whole).sameMaximalOvSegment_symm
        ((Whole).sameMaximalOvSegment_of_serialAt_oAtom kind backward)

private theorem selected_ports_same (p q : (M).Port)
    (same : (M).SameMaximalOvSegment ((M).portEdge p) ((M).portEdge q))
    (pSelected : (M).portAtom p ∈ selection) (qSelected : (M).portAtom q ∈ selection) :
    (Whole).SameMaximalOvSegment ((Whole).portEdge p) ((Whole).portEdge q) := by
  by_cases affected : OriginalClassAffected (hp) selection
      ((M).maximalOvSegmentOf ((M).portEdge p))
  · let c : AffectedOriginalClass (hp) selection := ⟨_, affected⟩
    have qClass : (M).maximalOvSegmentOf ((M).portEdge q) = c.val :=
      (Subtype.ext (((M).maximalOvSegmentEdges_eq_iff _ _).mpr same)).symm
    obtain ⟨pb, pSelected', pSame⟩ :=
      selected_port_bond_representative data wf selection c p rfl pSelected
    obtain ⟨qb, qSelected', qSame⟩ :=
      selected_port_bond_representative data wf selection c q qClass qSelected
    let e := orderedOriginalBondPortEquiv (hp) (canonicalOriginalSegment (hp) c.val)
    have selectedIndex (b : OriginalBondPort (canonicalOriginalSegment (hp) c.val))
        (chosen : (M).portAtom b.val ∈ selection) :
        (e.symm b).val.1 ∈ affectedSelectedIndices (hp) (ha) selection c := by
      apply (mem_originalSelectedIndices (hp) (ha) _
        (canonicalOriginalSegment_isMaximal (hp) c.val)
        (affectedClass_atoms_nonempty (hp) selection c) selection _).mpr
      rw [orderedOriginalBondPortEquiv_symm_atom]
      exact chosen
    have middle := selected_ordered_ports_same data wf selection c (e.symm pb) (e.symm qb)
      (selectedIndex pb pSelected') (selectedIndex qb qSelected')
    change (Whole).SameMaximalOvSegment
      ((Whole).portEdge (e (e.symm pb)).val)
      ((Whole).portEdge (e (e.symm qb)).val) at middle
    rw [e.apply_symm_apply, e.apply_symm_apply] at middle
    exact (Whole).sameMaximalOvSegment_trans pSame
      ((Whole).sameMaximalOvSegment_trans middle ((Whole).sameMaximalOvSegment_symm qSame))
  · exact (ActualNestedConsumedMask.cut_sameClass_iff (hp) (ha) selection p q affected).mpr same

private theorem star_class
    (star : Definition73StarEdge Whole) :
    ActualCutClassReflection.originalClass (hp) (ha) selection star.val =
      (M).maximalOvSegmentOf ((generalCutStarEdgeEquiv (hp) (ha) selection star).val) := by
  obtain ⟨⟨named, nonfixed⟩, rfl⟩ := (generalCutStarNamedEquiv (hp) (ha) selection).surjective star
  rcases named with untouched | ⟨c, output⟩
  · rw [generalCutStarEdgeEquiv_untouched]
    exact ActualCutClassReflection.originalClass_named (hp) (ha) selection (Sum.inl untouched)
  · rw [generalCutStarEdgeEquiv_affected (hp) (ha) selection c
      (⟨output, nonfixed⟩ : AffectedNonfixedCutEdge (hp) (ha) selection c)]
    exact (ActualCutClassReflection.originalClass_named (hp) (ha) selection
      (Sum.inr ⟨c, output⟩)).trans
      (canonical_bond_class (hp) c.val
        ((affectedBondNonfixedEquiv (hp) (ha) selection c).symm ⟨output, nonfixed⟩)).symm

private theorem star_not_empty
    (star : Definition73StarEdge Whole)
    (nonempty : (M).edgeForm ((generalCutStarEdgeEquiv (hp) (ha) selection star).val) ≠ .emptyEnd) :
    (Whole).edgeForm star.val ≠ .emptyEnd := by
  obtain ⟨⟨named, nonfixed⟩, rfl⟩ := (generalCutStarNamedEquiv (hp) (ha) selection).surjective star
  rcases named with untouched | ⟨c, output⟩
  · rw [generalCutStarEdgeEquiv_untouched] at nonempty
    change (generalCutRaw (hp) (ha) selection).edgeForm
      (generalCutEdgeNaming (hp) (ha) selection (Sum.inl untouched)) ≠ _
    rwa [generalCutRaw_edgeForm_named]
  · exact generalCutRaw_affected_not_empty (hp) (ha) selection c output

private theorem nonempty_port {N : RawIncidence} (path : N.LinePathWellFormed)
    (edge : N.Edge) (nonempty : N.edgeForm edge ≠ .emptyEnd) :
    ∃ p : N.Port, N.portEdge p = edge := by
  cases form : N.edgeForm edge with
  | bond => exact ⟨path.bondOrientation.portOnSide ⟨edge, form⟩ .bottom,
      path.bondOrientation.portEdge_portOnSide ⟨edge, form⟩ .bottom⟩
  | nonemptyEnd status =>
      obtain ⟨p, member⟩ := Finset.card_pos.mp
        (show 0 < (N.portsOfEdge edge).card by rw [path.nonemptyEndArity edge status form]; omega)
      exact ⟨p, (N.mem_portsOfEdge edge p).mp member⟩
  | emptyEnd => exact False.elim (nonempty form)

/-- Exact actual free-child preservation for nonempty original STARs.
Allocation is the existing literal STAR allocation, and the output may be
a bond OR a free end. Inherited free ends are included. -/
theorem actual_free_child_same_class
    (first second : Definition73StarEdge M)
    (firstNonempty : (M).edgeForm first.val ≠ .emptyEnd)
    (secondNonempty : (M).edgeForm second.val ≠ .emptyEnd)
    (same : (M).SameMaximalOvSegment first.val second.val)
    (firstFree : OriginalStarSide data wf selection first = true)
    (secondFree : OriginalStarSide data wf selection second = true) :
    let firstChild := (outputStarOriginalSubtypeEquiv data wf selection true).symm ⟨first, firstFree⟩
    let secondChild := (outputStarOriginalSubtypeEquiv data wf selection true).symm ⟨second, secondFree⟩
    ((Free).edgeForm firstChild.val = .bond ∨
      (Free).edgeForm firstChild.val = .nonemptyEnd .free) ∧
    ((Free).edgeForm secondChild.val = .bond ∨
      (Free).edgeForm secondChild.val = .nonemptyEnd .free) ∧
    (Free).SameMaximalOvSegment firstChild.val secondChild.val := by
  let firstChild := (outputStarOriginalSubtypeEquiv data wf selection true).symm ⟨first, firstFree⟩
  let secondChild := (outputStarOriginalSubtypeEquiv data wf selection true).symm ⟨second, secondFree⟩
  let firstWhole := generalCutOutputStarSumEquiv data wf selection (Sum.inl firstChild)
  let secondWhole := generalCutOutputStarSumEquiv data wf selection (Sum.inl secondChild)
  have firstRead : generalCutStarEdgeEquiv (hp) (ha) selection firstWhole = first :=
    congrArg Subtype.val ((outputStarOriginalSubtypeEquiv data wf selection true).apply_symm_apply _)
  have secondRead : generalCutStarEdgeEquiv (hp) (ha) selection secondWhole = second :=
    congrArg Subtype.val ((outputStarOriginalSubtypeEquiv data wf selection true).apply_symm_apply _)
  have firstNotEmpty : (Whole).edgeForm firstWhole.val ≠ .emptyEnd :=
    star_not_empty data wf selection firstWhole (by simpa only [firstRead] using firstNonempty)
  have secondNotEmpty : (Whole).edgeForm secondWhole.val ≠ .emptyEnd :=
    star_not_empty data wf selection secondWhole (by simpa only [secondRead] using secondNonempty)
  obtain ⟨p, pe⟩ := nonempty_port
    (generalCutIncidence_linePathWellFormed (hp) (ha) selection) firstWhole.val firstNotEmpty
  obtain ⟨q, qe⟩ := nonempty_port
    (generalCutIncidence_linePathWellFormed (hp) (ha) selection) secondWhole.val secondNotEmpty
  have firstAllocation : GeneralCutEdgeFree data wf selection firstWhole.val := by
    apply of_decide_eq_true
    exact (generalCutOutputEdgeEquiv data wf selection true firstChild.val).property
  have secondAllocation : GeneralCutEdgeFree data wf selection secondWhole.val := by
    apply of_decide_eq_true
    exact (generalCutOutputEdgeEquiv data wf selection true secondChild.val).property
  have pSelected := (generalCutEdgeFree_iff_of_port data wf selection firstWhole.val p pe).mp firstAllocation
  have qSelected := (generalCutEdgeFree_iff_of_port data wf selection secondWhole.val q qe).mp secondAllocation
  have portClasses : (M).maximalOvSegmentOf ((M).portEdge p) =
      (M).maximalOvSegmentOf ((M).portEdge q) := by
    rw [← ActualCutClassReflection.originalClass_port (hp) (ha) selection p,
      ← ActualCutClassReflection.originalClass_port (hp) (ha) selection q, pe, qe,
      star_class, star_class, firstRead, secondRead]
    exact Subtype.ext (((M).maximalOvSegmentEdges_eq_iff _ _).mpr same)
  have wholeSame := selected_ports_same data wf selection p q
    (((M).maximalOvSegmentEdges_eq_iff _ _).mp (congrArg Subtype.val portClasses)) pSelected qSelected
  change (Whole).portEdge p = firstWhole.val at pe
  change (Whole).portEdge q = secondWhole.val at qe
  rw [pe, qe] at wholeSame
  let r := generalCutOutputRealization data wf selection true
  have childSame := r.sameMaximalOvSegment_map
    (r.edgeEquiv.symm firstChild.val).property (r.edgeEquiv.symm secondChild.val).property wholeSame
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at childSame
  have form (child : Definition73StarEdge Free)
      (notEmpty : (Whole).edgeForm
        (generalCutOutputStarSumEquiv data wf selection (Sum.inl child)).val ≠ .emptyEnd) :
      (Free).edgeForm child.val = .bond ∨ (Free).edgeForm child.val = .nonemptyEnd .free := by
    rcases ((Free).mem_starEdges _).mp child.property with bond | free | empty
    · exact Or.inl bond
    · exact Or.inr free
    · exact False.elim (notEmpty
        ((generalCutOutputEdgeEquiv_edgeForm data wf selection true child.val).trans empty))
  exact ⟨form firstChild firstNotEmpty, form secondChild secondNotEmpty, childSame⟩

end

end Boltzmann.Molecule.ActualFreeChildClassPreservation
