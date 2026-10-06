module

public import Boltzmann.Molecule.ActualNestedConsumedMask
public import Boltzmann.Molecule.Definition83GeneralCutRegular
public import Boltzmann.Molecule.Cutting.Prop125Choice3
public import Boltzmann.Molecule.ActualCutClassReflection
public import Boltzmann.Molecule.Cutting.Prop1218StageThreeSelectedCutState

/-!
# Selected maximal classes and actual segment atoms

Selected original ports in the same maximal O-class remain in one class
of the actual general cut. The proof follows its selected predecessor
incidence and includes inherited nonbond ends. Class reflection and the
selected-side closure then identify the actual segment atoms with the
intersection of the original segment atoms and the selection.

Only original Raw path and acyclicity are required. No regularity,
valence, output-class certificate or original execution is assumed.
Later-deletion and original fixed-remainder transport are separate work.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Definition812OrderedCut OvSegment OvSegment.AffectedSegmentPorts
open OvSegment.GeneralCutRaw OvSegment.GeneralCutLinePath OvSegment.GeneralCutStarData
open OvSegment.GeneralCutAnchors OvSegment.OriginalPortBridge OvSegment.OriginalCutIncidence
open OvSegment.GeneralCutRegular OvSegment.GeneralCutArity

variable {M : RawIncidence}

private theorem selectedCut_end_has_adjacent_bond
    (hpath : M.LinePathWellFormed) {e root : M.Edge} {status : EndStatus}
    (form : M.edgeForm e = .nonemptyEnd status) (rootBond : M.edgeForm root = .bond)
    (same : M.SameMaximalOvSegment e root) :
    ∃ neighbor : M.Edge, M.edgeForm neighbor = .bond ∧ M.OSerialAdjacent e neighbor := by
  classical
  have opposite {edge : M.Edge} {endStatus : EndStatus}
      (endForm : M.edgeForm edge = .nonemptyEnd endStatus) {a b : M.Atom}
      (bottom : M.EdgeAtAtomOnSide a .bottom edge)
      (top : M.EdgeAtAtomOnSide b .top edge) : False := by
    obtain ⟨p, _, ps, pe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp bottom
    obtain ⟨q, _, qs, qe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp top
    have equal := M.nonemptyEnd_unique_port hpath endForm pe qe
    have sides := congrArg M.portSide equal
    rw [ps, qs] at sides
    cases sides
  have adjacentUnique {edge a b : M.Edge} {endStatus : EndStatus}
      (endForm : M.edgeForm edge = .nonemptyEnd endStatus)
      (first : M.OSerialAdjacent edge a) (second : M.OSerialAdjacent edge b) : a = b := by
    rcases first with first | first <;> rcases second with second | second
    · exact hpath.oSerialNext_right_unique first second
    · exact False.elim (opposite endForm
        (M.serialAt_oSerialAtom first).1 (M.serialAt_oSerialAtom second).2.1)
    · exact False.elim (opposite endForm
        (M.serialAt_oSerialAtom second).1 (M.serialAt_oSerialAtom first).2.1)
    · exact hpath.oSerialNext_left_unique first second
  rcases Relation.ReflTransGen.cases_head same with equal | ⟨neighbor, step, _rest⟩
  · rw [equal, rootBond] at form
    cases form
  · cases neighborForm : M.edgeForm neighbor with
    | bond => exact ⟨neighbor, neighborForm, step⟩
    | emptyEnd =>
        have incident : ∃ atom side, M.EdgeAtAtomOnSide atom side neighbor := by
          rcases step with next | next
          · exact ⟨_, .top, (M.serialAt_oSerialAtom next).2.1⟩
          · exact ⟨_, .bottom, (M.serialAt_oSerialAtom next).1⟩
        obtain ⟨atom, side, atSide⟩ := incident
        obtain ⟨p, _, _, pe⟩ := (M.edgeAtAtomOnSide_iff atom side neighbor).mp atSide
        exact False.elim (M.edgeForm_portEdge_ne_emptyEnd hpath p (by rw [pe]; exact neighborForm))
    | nonemptyEnd neighborStatus =>
        have within : ∀ x, M.SameMaximalOvSegment e x → x = e ∨ x = neighbor := by
          intro x path
          induction path with
          | refl => exact Or.inl rfl
          | @tail x y before next ih =>
              rcases ih with rfl | rfl
              · exact Or.inr (adjacentUnique form next step)
              · exact Or.inl (adjacentUnique neighborForm next (step.elim Or.inr Or.inl))
        rcases within root same with equal | equal
        · rw [equal, form] at rootBond
          cases rootBond
        · rw [equal, neighborForm] at rootBond
          cases rootBond

section SelectedClass

variable (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
  (selection : Finset M.Atom)

local notation "N" => generalCutIncidence hpath hacyclic selection

private theorem selectedCut_ordered_port_readback
    (c : AffectedOriginalClass hpath selection)
    (p : Incidence.OrderedPort (bondEdgesHighToLow (canonicalOriginalSegment hpath c.val)).length) :
    (N).portEdge (orderedOriginalBondPortEquiv hpath (canonicalOriginalSegment hpath c.val) p).val =
      generalCutEdgeNaming hpath hacyclic selection
        (Sum.inr ⟨c, Incidence.portEdge (affectedSelectedIndices hpath hacyclic selection c)
          (affectedSelectedIndices_nonempty hpath hacyclic selection c) p⟩) := by
  classical
  change (generalCutRaw hpath hacyclic selection).portEdge _ = _
  rw [generalCutRaw_portEdge_affected hpath hacyclic selection
    ⟨c, orderedOriginalBondPortEquiv hpath (canonicalOriginalSegment hpath c.val) p⟩]
  apply congrArg (generalCutEdgeNaming hpath hacyclic selection)
  apply congrArg Sum.inr
  apply congrArg (fun edge => Sigma.mk c edge)
  exact originalBondCutPortEdge_apply_ordered hpath hacyclic _
    (canonicalOriginalSegment_isMaximal hpath c.val)
    (affectedClass_atoms_nonempty hpath selection c) selection
    (affectedClass_selected_nonempty hpath selection c) p

private theorem selectedCut_ordered_internal_same
    (c : AffectedOriginalClass hpath selection)
    (i : Fin ((bondEdgesHighToLow (canonicalOriginalSegment hpath c.val)).length + 1))
    (positive : 0 < i.val)
    (bounded : i.val < (bondEdgesHighToLow (canonicalOriginalSegment hpath c.val)).length) :
    (N).SameMaximalOvSegment
      ((N).portEdge (orderedOriginalBondPortEquiv hpath
        (canonicalOriginalSegment hpath c.val) (Incidence.bottomPort i bounded)).val)
      ((N).portEdge (orderedOriginalBondPortEquiv hpath
        (canonicalOriginalSegment hpath c.val) (Incidence.topPort i positive)).val) := by
  classical
  let seg := canonicalOriginalSegment hpath c.val
  let p := orderedOriginalBondPortEquiv hpath seg (Incidence.bottomPort i bounded)
  let q := orderedOriginalBondPortEquiv hpath seg (Incidence.topPort i positive)
  have atomEq : M.portAtom p.val = M.portAtom q.val := by
    rw [orderedOriginalBondPortEquiv_atom hpath hacyclic _
      (canonicalOriginalSegment_isMaximal hpath c.val)
      (affectedClass_atoms_nonempty hpath selection c),
      orderedOriginalBondPortEquiv_atom hpath hacyclic _
      (canonicalOriginalSegment_isMaximal hpath c.val)
      (affectedClass_atoms_nonempty hpath selection c)]
    rfl
  obtain ⟨pb, pe⟩ := p.property
  obtain ⟨qb, qe⟩ := q.property
  have same : M.SameMaximalOvSegment (M.portEdge p.val) (M.portEdge q.val) := by
    rw [pe, qe]
    exact M.sameMaximalOvSegment_trans
      (M.sameMaximalOvSegment_symm (seg.sameMaximalOvSegment_firstEdge_of_mem
        ((OvSegment.mem_bondsInSegment seg pb.val).mp pb.property)))
      (seg.sameMaximalOvSegment_firstEdge_of_mem
        ((OvSegment.mem_bondsInSegment seg qb.val).mp qb.property))
  rcases M.eq_or_serialPortsAt_of_sameMaximalOvSegment hpath hacyclic atomEq same with
    equal | ⟨kind, serial⟩
  · have sides := congrArg M.portSide equal
    rw [orderedOriginalBondPortEquiv_side, orderedOriginalBondPortEquiv_side] at sides
    cases sides
  · have pair := generalCutIncidence_serialPair_of_original_ports hpath hacyclic selection
      p.val q.val serial
    rcases pair with forward | backward
    · exact (N).sameMaximalOvSegment_of_serialAt_oAtom kind forward
    · exact (N).sameMaximalOvSegment_symm
        ((N).sameMaximalOvSegment_of_serialAt_oAtom kind backward)

/-- The selected ordered spine is connected by its actual predecessor
incidence, not by reflection of an affected original class. -/
private theorem selectedCut_ordered_ports_same
    (c : AffectedOriginalClass hpath selection)
    (p q : Incidence.OrderedPort (bondEdgesHighToLow (canonicalOriginalSegment hpath c.val)).length)
    (pSelected : p.val.1 ∈ affectedSelectedIndices hpath hacyclic selection c)
    (qSelected : q.val.1 ∈ affectedSelectedIndices hpath hacyclic selection c) :
    (N).SameMaximalOvSegment
      ((N).portEdge (orderedOriginalBondPortEquiv hpath (canonicalOriginalSegment hpath c.val) p).val)
      ((N).portEdge (orderedOriginalBondPortEquiv hpath (canonicalOriginalSegment hpath c.val) q).val) := by
  classical
  let seg := canonicalOriginalSegment hpath c.val
  let n := (bondEdgesHighToLow seg).length
  let A := affectedSelectedIndices hpath hacyclic selection c
  have nonempty := affectedSelectedIndices_nonempty hpath hacyclic selection c
  let a := anchor A nonempty
  let aPort : Incidence.OrderedPort n := if down : a.val < n then
      Incidence.bottomPort a down
    else Incidence.topPort a (by
      have positive : 0 < n := affectedOriginalBondCount_positive hpath hacyclic selection c
      have bound := a.isLt
      omega)
  have aAtom : aPort.val.1 = a := by dsimp only [aPort]; split <;> rfl
  have atSameAtom (r s : Incidence.OrderedPort n) (atAtom : r.val.1 = s.val.1) :
      (N).SameMaximalOvSegment
        ((N).portEdge (orderedOriginalBondPortEquiv hpath seg r).val)
        ((N).portEdge (orderedOriginalBondPortEquiv hpath seg s).val) := by
    rcases r with ⟨⟨i, rs⟩, rv⟩
    rcases s with ⟨⟨j, ss⟩, sv⟩
    change i = j at atAtom
    subst j
    cases rs <;> cases ss
    · exact Relation.ReflTransGen.refl
    · exact selectedCut_ordered_internal_same hpath hacyclic selection c i sv rv
    · exact (N).sameMaximalOvSegment_symm
        (selectedCut_ordered_internal_same hpath hacyclic selection c i rv sv)
    · exact Relation.ReflTransGen.refl
  have toAnchor (r : Incidence.OrderedPort n) (chosen : r.val.1 ∈ A) :
      (N).SameMaximalOvSegment
        ((N).portEdge (orderedOriginalBondPortEquiv hpath seg r).val)
        ((N).portEdge (orderedOriginalBondPortEquiv hpath seg aPort).val) := by
    have byIndex : ∀ k : ℕ, ∀ r : Incidence.OrderedPort n,
        r.val.1.val = k → r.val.1 ∈ A →
        (N).SameMaximalOvSegment
          ((N).portEdge (orderedOriginalBondPortEquiv hpath seg r).val)
          ((N).portEdge (orderedOriginalBondPortEquiv hpath seg aPort).val) := by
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
                (N).portEdge (orderedOriginalBondPortEquiv hpath seg
                  (Incidence.topPort r.val.1 positive)).val =
                (N).portEdge (orderedOriginalBondPortEquiv hpath seg previousPort).val := by
              rw [selectedCut_ordered_port_readback, selectedCut_ordered_port_readback,
                Incidence.portEdge_selected_top A nonempty r.val.1 chosen positive atAnchor,
                Incidence.portEdge_selected_bottom A nonempty previous earlier.1 bounded]
            have first := atSameAtom r (Incidence.topPort r.val.1 positive) rfl
            rw [topRead] at first
            exact (N).sameMaximalOvSegment_trans first previousResult
    exact byIndex r.val.1.val r rfl chosen
  exact (N).sameMaximalOvSegment_trans (toAnchor p pSelected)
    ((N).sameMaximalOvSegment_symm (toAnchor q qSelected))

/-- A selected inherited end attaches to its genuine adjacent original
bond. The affected class supplies that bond; fixed/free endpoint statuses
are not used as an additional regularity assumption. -/
private theorem selectedCut_port_bond_representative
    (c : AffectedOriginalClass hpath selection) (p : M.Port)
    (pClass : M.maximalOvSegmentOf (M.portEdge p) = c.val)
    (selected : M.portAtom p ∈ selection) :
    ∃ q : OriginalBondPort (canonicalOriginalSegment hpath c.val),
      M.portAtom q.val ∈ selection ∧
      (N).SameMaximalOvSegment ((N).portEdge p) ((N).portEdge q.val) := by
  classical
  let seg := canonicalOriginalSegment hpath c.val
  have member {e : M.Edge} (cls : M.maximalOvSegmentOf e = c.val) : e ∈ seg.edges := by
    apply List.mem_toFinset.mp
    rw [canonicalOriginalSegment_edges]
    exact cls ▸ M.mem_maximalOvSegmentOf e
  by_cases pBond : M.edgeForm (M.portEdge p) = .bond
  · let b : OriginalBond seg := ⟨⟨M.portEdge p, pBond⟩,
      (OvSegment.mem_bondsInSegment seg _).mpr (member pClass)⟩
    exact ⟨⟨p, ⟨b, rfl⟩⟩, selected, Relation.ReflTransGen.refl⟩
  · have pNonempty : ∃ status, M.edgeForm (M.portEdge p) = .nonemptyEnd status := by
      cases form : M.edgeForm (M.portEdge p) with
      | bond => exact False.elim (pBond form)
      | nonemptyEnd status => exact ⟨status, rfl⟩
      | emptyEnd =>
          exact False.elim (M.edgeForm_portEdge_ne_emptyEnd hpath p form)
    obtain ⟨status, pForm⟩ := pNonempty
    let root : OriginalBond seg := bondIndexEquiv seg
      ⟨0, affectedOriginalBondCount_positive hpath hacyclic selection c⟩
    have sameRoot : M.SameMaximalOvSegment (M.portEdge p) root.val.val := by
      apply (M.maximalOvSegmentEdges_eq_iff _ _).mp
      have rootClass : M.maximalOvSegmentOf root.val.val = c.val := by
        apply (M.existsUnique_maximalOvSegment root.val.val).unique
          (M.mem_maximalOvSegmentOf root.val.val)
        rw [← canonicalOriginalSegment_edges hpath c.val]
        exact List.mem_toFinset.mpr ((OvSegment.mem_bondsInSegment _ _).mp root.property)
      exact congrArg Subtype.val (pClass.trans rootClass.symm)
    obtain ⟨neighbor, neighborBond, adjacent⟩ :=
      selectedCut_end_has_adjacent_bond hpath pForm root.val.property sameRoot
    have neighborClass : M.maximalOvSegmentOf neighbor = c.val := by
      exact (Subtype.ext ((M.maximalOvSegmentEdges_eq_iff _ _).mpr
        (M.sameMaximalOvSegment_of_oSerialAdjacent adjacent))).symm.trans pClass
    let bond : OriginalBond seg := ⟨⟨neighbor, neighborBond⟩,
      (OvSegment.mem_bondsInSegment seg _).mpr (member neighborClass)⟩
    have paired : ∃ q : M.Port, M.portEdge q = neighbor ∧
        M.portAtom q = M.portAtom p ∧ M.atomKind (M.portAtom p) = .O ∧
        M.SerialPortsAt p q := by
      rcases adjacent with ⟨atom, kind, serial⟩ | ⟨atom, kind, serial⟩
      · obtain ⟨p', pa, ps, pe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp serial.1
        obtain ⟨q, qa, qs, qe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp serial.2.1
        have pEq := M.nonemptyEnd_unique_port hpath pForm pe rfl
        subst p'
        refine ⟨q, qe, qa.trans pa.symm, by simpa only [pa] using kind,
          pa.trans qa.symm, ?_, ?_⟩
        · simp only [ps, qs, ne_eq, reduceCtorEq, not_false_eq_true]
        · rw [qe]
          exact serial.2.2
      · obtain ⟨q, qa, qs, qe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp serial.1
        obtain ⟨p', pa, ps, pe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp serial.2.1
        have pEq := M.nonemptyEnd_unique_port hpath pForm pe rfl
        subst p'
        refine ⟨q, qe, qa.trans pa.symm, by simpa only [pa] using kind,
          pa.trans qa.symm, ?_, ?_⟩
        · simp only [ps, qs, ne_eq, reduceCtorEq, not_false_eq_true]
        · rw [qe]
          exact serial.2.2.symm
    obtain ⟨q, qe, qa, kind, serial⟩ := paired
    have pair := generalCutIncidence_serialPair_of_original_ports hpath hacyclic selection p q serial
    refine ⟨⟨q, ⟨bond, qe⟩⟩, by simpa only [qa] using selected, ?_⟩
    rcases pair with forward | backward
    · exact (N).sameMaximalOvSegment_of_serialAt_oAtom kind forward
    · exact (N).sameMaximalOvSegment_symm
        ((N).sameMaximalOvSegment_of_serialAt_oAtom kind backward)

end SelectedClass

/-- Selected original ports in one maximal class remain in one actual
cut class, including inherited nonbond ports and affected classes. -/
theorem p1218_selectedCut_sameMaximalOvSegment
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (A : Finset M.Atom) {p q : M.Port}
    (same : M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q))
    (pSelected : M.portAtom p ∈ A) (qSelected : M.portAtom q ∈ A) :
    let N := generalCutIncidence hpath hacyclic A
    N.SameMaximalOvSegment (N.portEdge p) (N.portEdge q) := by
  classical
  let N := generalCutIncidence hpath hacyclic A
  by_cases affected : OriginalClassAffected hpath A
      (M.maximalOvSegmentOf (M.portEdge p))
  · let c : AffectedOriginalClass hpath A := ⟨_, affected⟩
    have qClass : M.maximalOvSegmentOf (M.portEdge q) = c.val :=
      (Subtype.ext ((M.maximalOvSegmentEdges_eq_iff _ _).mpr same)).symm
    obtain ⟨pb, pSelected', pSame⟩ :=
      selectedCut_port_bond_representative hpath hacyclic A c p rfl pSelected
    obtain ⟨qb, qSelected', qSame⟩ :=
      selectedCut_port_bond_representative hpath hacyclic A c q qClass qSelected
    let e := orderedOriginalBondPortEquiv hpath (canonicalOriginalSegment hpath c.val)
    have selectedIndex (b : OriginalBondPort (canonicalOriginalSegment hpath c.val))
        (chosen : M.portAtom b.val ∈ A) :
        (e.symm b).val.1 ∈ affectedSelectedIndices hpath hacyclic A c := by
      apply (mem_originalSelectedIndices hpath hacyclic _
        (canonicalOriginalSegment_isMaximal hpath c.val)
        (affectedClass_atoms_nonempty hpath A c) A _).mpr
      rw [orderedOriginalBondPortEquiv_symm_atom]
      exact chosen
    have middle := selectedCut_ordered_ports_same hpath hacyclic A c (e.symm pb) (e.symm qb)
      (selectedIndex pb pSelected') (selectedIndex qb qSelected')
    change N.SameMaximalOvSegment
      (N.portEdge (e (e.symm pb)).val)
      (N.portEdge (e (e.symm qb)).val) at middle
    rw [e.apply_symm_apply, e.apply_symm_apply] at middle
    exact N.sameMaximalOvSegment_trans pSame
      (N.sameMaximalOvSegment_trans middle (N.sameMaximalOvSegment_symm qSame))
  · exact (ActualNestedConsumedMask.cut_sameClass_iff hpath hacyclic A p q affected).mpr same


/-- The actual segment at a selected port contains exactly the selected
atoms of its original maximal segment, including inherited end ports. -/
theorem p1218_selectedCut_segmentAtoms
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (A : Finset M.Atom) {p : M.Port} (selected : M.portAtom p ∈ A) :
    let N := generalCutIncidence hpath hacyclic A
    N.segmentAtoms (N.portEdge p) = M.segmentAtoms (M.portEdge p) ∩ A := by
  classical
  let N := generalCutIncidence hpath hacyclic A
  change N.segmentAtoms (N.portEdge p) = M.segmentAtoms (M.portEdge p) ∩ A
  apply Finset.Subset.antisymm
  · intro a member
    have inSelection : a ∈ A :=
      p1218_selectedCut_segmentIntact hpath hacyclic A selected member
    obtain ⟨q, owner, same⟩ := (N.mem_segmentAtoms (N.portEdge p) a).mp member
    have classes : M.maximalOvSegmentOf (M.portEdge p) =
        M.maximalOvSegmentOf (M.portEdge q) :=
      (ActualCutClassReflection.originalClass_port hpath hacyclic A p).symm.trans
        ((ActualCutClassReflection.originalClass_eq_of_same hpath hacyclic A same).trans
          (ActualCutClassReflection.originalClass_port hpath hacyclic A q))
    have originalSame : M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q) :=
      (M.maximalOvSegmentEdges_eq_iff _ _).mp (congrArg Subtype.val classes)
    exact Finset.mem_inter.mpr
      ⟨(M.mem_segmentAtoms (M.portEdge p) a).mpr ⟨q, owner, originalSame⟩,
        inSelection⟩
  · intro a member
    obtain ⟨original, inSelection⟩ := Finset.mem_inter.mp member
    obtain ⟨q, owner, same⟩ := (M.mem_segmentAtoms (M.portEdge p) a).mp original
    have qSelected : M.portAtom q ∈ A := by
      rw [owner]
      exact inSelection
    exact (N.mem_segmentAtoms (N.portEdge p) a).mpr
      ⟨q, owner, p1218_selectedCut_sameMaximalOvSegment
        hpath hacyclic A same selected qSelected⟩

end Boltzmann.Molecule.RawIncidence
