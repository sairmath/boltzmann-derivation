import Boltzmann.Molecule.Definition814ActualMaskedBranchRemainder
import Boltzmann.Molecule.ComponentRestrictionDeletedClusters

/-!
# Original-coordinate masks for a cut followed by its free-child cut

The original maximal O-segment, its literal bond neighbors, and the ordered
Bool branch are retained throughout.  A class untouched by the first cut
which meets the free-child selection is wholly retained.  Classes changed
by the first cut contribute only coordinates already in the first mask.
This is geometric mask transport, not a composition of singular measures.

-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNestedConsumedMask

open Classical ActualMaskedBranchRemainder
open RawIncidence.OvSegment RawIncidence.OvSegment.AffectedSegmentPorts
open RawIncidence.OvSegment.OriginalChainBranchResidual
open RawIncidence.OvSegment.GeneralCutRaw RawIncidence.OvSegment.GeneralCutLinePath
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors

noncomputable section

private theorem branch_serial {M : RawIncidence}
    (p : M.Definition73AtomBranchPresentationFamily) (c : M.Atom × Bool) :
    M.SerialAt c.1 (branchBottomEdge p c) (branchTopEdge p c) := by
  rcases c with ⟨atom, branch⟩
  have pair {bottom top : M.Port} (h : M.Definition73SerialPairAt atom bottom top) :
      M.SerialAt atom (M.portEdge bottom) (M.portEdge top) := by
    refine ⟨RawIncidence.edgeAtAtomOnBottom_portEdge h.1, ?_, h.2.2⟩
    exact (M.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨top, ((M.mem_topPortsAt _ _).mp h.2.1).1,
        ((M.mem_topPortsAt _ _).mp h.2.1).2, rfl⟩
  cases branch
  · exact pair (p atom).first_serial
  · exact pair (p atom).second_serial

private theorem branchBottom_injective {M : RawIncidence}
    (hp : M.LinePathWellFormed) (p : M.Definition73AtomBranchPresentationFamily) :
    Function.Injective (branchBottomEdge p) := by
  rintro ⟨a, i⟩ ⟨b, j⟩ same
  have atoms : a = b := hp.eq_atom_of_edgeAtAtomOnSide
    (branch_serial p (a, i)).1 (by rw [same]; exact (branch_serial p (b, j)).1)
  subst b
  have distinct : M.portEdge (p a).bottomFirst ≠ M.portEdge (p a).bottomSecond := by
    intro edges
    exact (p a).bottomFirst_ne_second (hp.eq_port_of_same_edge_on_side edges
      ((M.mem_bottomPortsAt _ _).mp (p a).bottomFirst_mem).2
      ((M.mem_bottomPortsAt _ _).mp (p a).bottomSecond_mem).2)
  cases i <;> cases j <;> simp_all [branchBottomEdge]

private theorem canonical_atoms {M : RawIncidence} (hp : M.LinePathWellFormed)
    (edge : M.Edge) :
    M.segmentAtoms (canonicalOriginalSegment hp (M.maximalOvSegmentOf edge)).firstEdge =
      M.segmentAtoms edge := by
  apply M.segmentAtoms_congr
  apply (canonicalOriginalSegment hp (M.maximalOvSegmentOf edge)).sameMaximalOvSegment_firstEdge_of_mem
  apply List.mem_toFinset.mp
  rw [canonicalOriginalSegment_edges]
  exact M.mem_maximalOvSegmentOf edge

private theorem affected_iff {M : RawIncidence} (hp : M.LinePathWellFormed)
    (selection : Finset M.Atom) (edge : M.Edge) :
    OriginalClassAffected hp selection (M.maximalOvSegmentOf edge) ↔
      (∃ atom ∈ M.segmentAtoms edge, atom ∈ selection) ∧
      (∃ atom ∈ M.segmentAtoms edge, atom ∉ selection) := by
  unfold OriginalClassAffected
  rw [canonical_atoms]

private theorem class_of_member {M : RawIncidence} (hp : M.LinePathWellFormed)
    (edgeClass : M.MaximalOvSegment) {edge : M.Edge}
    (member : edge ∈ (canonicalOriginalSegment hp edgeClass).edges) :
    M.maximalOvSegmentOf edge = edgeClass := by
  apply (M.existsUnique_maximalOvSegment edge).unique (M.mem_maximalOvSegmentOf edge)
  rw [← canonicalOriginalSegment_edges hp edgeClass]
  exact List.mem_toFinset.mpr member

/-- The converse missing from the source mask's necessary-condition lemma:
an O branch with two bonds is consumed exactly when its genuine original
maximal class meets both sides of the selection. -/
theorem mem_actualConsumedMask_iff {M : RawIncidence}
    (hp : M.LinePathWellFormed) (ha : M.ParentAcyclic)
    (p : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)
    (c : M.Atom × Bool) :
    c ∈ actualConsumedMask hp p selection ↔
      M.atomKind c.1 = .O ∧ M.edgeForm (branchBottomEdge p c) = .bond ∧
      M.edgeForm (branchTopEdge p c) = .bond ∧
      OriginalClassAffected hp selection (M.maximalOvSegmentOf (branchBottomEdge p c)) := by
  constructor
  · intro member
    have spec := consumedBranches_spec hp p selection
      ((mem_actualConsumedMask hp p selection c).mp member)
    obtain ⟨⟨edgeClass, index⟩, same⟩ :=
      (mem_actualConsumedMask hp p selection c).mp member
    have reader := (neighborCoordinate_spec hp p
      (canonicalOriginalSegment hp edgeClass.val) index).2.1
    have edgeClassEq : M.maximalOvSegmentOf (branchBottomEdge p c) = edgeClass.val := by
      rw [← same]
      change M.maximalOvSegmentOf (branchBottomEdge p
        (neighborCoordinate hp p (canonicalOriginalSegment hp edgeClass.val) index)) = _
      rw [reader]
      exact class_of_member hp edgeClass.val
        ((mem_bondsInSegment _ _).mp (lowerBond _ index).property)
    exact ⟨spec.1, spec.2.1, spec.2.2, by rw [edgeClassEq]; exact edgeClass.property⟩
  · rintro ⟨kind, bottomBond, topBond, affected⟩
    let edgeClass : AffectedOriginalClass hp selection :=
      ⟨M.maximalOvSegmentOf (branchBottomEdge p c), affected⟩
    let segment := canonicalOriginalSegment hp edgeClass.val
    have maximal : segment.IsMaximal := canonicalOriginalSegment_isMaximal hp edgeClass.val
    have lowerMember : branchBottomEdge p c ∈ segment.edges := by
      apply List.mem_toFinset.mp
      rw [canonicalOriginalSegment_edges]
      exact M.mem_maximalOvSegmentOf _
    have upperMember : branchTopEdge p c ∈ segment.edges :=
      maximal.mem_of_oSerialNext_of_mem hp lowerMember ⟨c.1, kind, branch_serial p c⟩
    let lower : OriginalBond segment :=
      ⟨⟨branchBottomEdge p c, bottomBond⟩, (mem_bondsInSegment _ _).mpr lowerMember⟩
    let upper : OriginalBond segment :=
      ⟨⟨branchTopEdge p c, topBond⟩, (mem_bondsInSegment _ _).mpr upperMember⟩
    let lowerIndex := (bondIndexEquiv segment).symm lower
    let upperIndex := (bondIndexEquiv segment).symm upper
    have lowerAtom : hp.bondOrientation.parentAtom lower.val = c.1 :=
      hp.eq_atom_of_edgeAtAtomOnSide
        (hp.bondOrientation.parentVia_endpoints lower.val).2.1 (branch_serial p c).1
    have upperAtom : hp.bondOrientation.childAtom upper.val = c.1 :=
      hp.eq_atom_of_edgeAtAtomOnSide
        (hp.bondOrientation.parentVia_endpoints upper.val).2.2 (branch_serial p c).2.1
    have nonempty := affectedClass_atoms_nonempty hp selection edgeClass
    have indices : lowerIndex.val = upperIndex.val + 1 := by
      have lowerRead := parentAtom_bondIndexEquiv_eq_atomBondCountIndexEquiv
        hp ha segment maximal nonempty lowerIndex
      have upperRead := childAtom_bondIndexEquiv_eq_atomBondCountIndexEquiv
        hp ha segment maximal nonempty upperIndex
      have lowerDecode : bondIndexEquiv segment lowerIndex = lower :=
        (bondIndexEquiv segment).apply_symm_apply lower
      have upperDecode : bondIndexEquiv segment upperIndex = upper :=
        (bondIndexEquiv segment).apply_symm_apply upper
      rw [lowerDecode, lowerAtom] at lowerRead
      rw [upperDecode, upperAtom] at upperRead
      have same := (atomBondCountIndexEquiv hp ha segment maximal nonempty).injective
        (Subtype.ext (lowerRead.symm.trans upperRead))
      exact congrArg Fin.val same
    let index : Neighbor segment := ⟨upperIndex.val, by have := lowerIndex.isLt; omega⟩
    have lowerEq : lowerBond segment index = lower := by
      unfold lowerBond
      have indexEq : (⟨index.val + 1, by have := index.isLt; omega⟩ :
          Fin (bondEdgesHighToLow segment).length) = lowerIndex := Fin.ext indices.symm
      rw [indexEq, Equiv.apply_symm_apply]
    have coordinateEq : neighborCoordinate hp p segment index = c := by
      apply branchBottom_injective hp p
      rw [(neighborCoordinate_spec hp p segment index).2.1, lowerEq]
    exact (mem_actualConsumedMask hp p selection c).mpr
      ⟨⟨edgeClass, index⟩, coordinateEq⟩

private theorem unaffected_of_same {M : RawIncidence} (hp : M.LinePathWellFormed)
    (selection : Finset M.Atom) {first second : M.Edge}
    (same : M.SameMaximalOvSegment first second)
    (unaffected : ¬ OriginalClassAffected hp selection (M.maximalOvSegmentOf first)) :
    ¬ OriginalClassAffected hp selection (M.maximalOvSegmentOf second) := by
  have classes : M.maximalOvSegmentOf first = M.maximalOvSegmentOf second :=
    Subtype.ext ((M.maximalOvSegmentEdges_eq_iff _ _).mpr same)
  rwa [← classes]

private theorem cut_port_eq_iff {M : RawIncidence}
    (hp : M.LinePathWellFormed) (ha : M.ParentAcyclic) (selection : Finset M.Atom)
    (first second : M.Port)
    (unaffected : ¬ OriginalClassAffected hp selection (M.maximalOvSegmentOf (M.portEdge first))) :
    (generalCutIncidence hp ha selection).portEdge second =
        (generalCutIncidence hp ha selection).portEdge first ↔
      M.portEdge second = M.portEdge first := by
  have untouched : ¬ OriginalPortAffected hp selection first := fun h => unaffected h.2
  change (generalCutRaw hp ha selection).portEdge second =
      (generalCutRaw hp ha selection).portEdge first ↔ _
  rw [generalCutRaw_portEdge_untouched hp ha selection first untouched]
  exact generalCutRaw_untouched_fiber hp ha selection
    ⟨M.portEdge first, untouched⟩ second

private theorem serial_ports {M : RawIncidence} {atom : M.Atom} {bottom top : M.Port}
    (pair : M.Definition73SerialPairAt atom bottom top) :
    M.SerialAt atom (M.portEdge bottom) (M.portEdge top) := by
  refine ⟨RawIncidence.edgeAtAtomOnBottom_portEdge pair.1, ?_, pair.2.2⟩
  exact (M.edgeAtAtomOnSide_iff _ _ _).mpr
    ⟨top, ((M.mem_topPortsAt _ _).mp pair.2.1).1,
      ((M.mem_topPortsAt _ _).mp pair.2.1).2, rfl⟩

private theorem next_ports {M : RawIncidence} {lower upper : M.Edge}
    (next : M.OSerialNext lower upper) :
    ∃ atom bottom top, M.atomKind atom = .O ∧
      M.Definition73SerialPairAt atom bottom top ∧
      M.portEdge bottom = lower ∧ M.portEdge top = upper := by
  obtain ⟨atom, kind, serial⟩ := next
  obtain ⟨bottom, ba, bs, be⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp serial.1
  obtain ⟨top, ta, ts, te⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp serial.2.1
  exact ⟨atom, bottom, top, kind,
    ⟨(M.mem_bottomPortsAt _ _).mpr ⟨ba, bs⟩,
      (M.mem_topPortsAt _ _).mpr ⟨ta, ts⟩, by rw [be, te]; exact serial.2.2⟩,
    be, te⟩

private theorem cut_adjacent_ports {M : RawIncidence}
    (hp : M.LinePathWellFormed) (ha : M.ParentAcyclic) (selection : Finset M.Atom)
    {first second : (generalCutIncidence hp ha selection).Edge}
    (adjacent : (generalCutIncidence hp ha selection).OSerialAdjacent first second) :
    ∃ p q : M.Port, (generalCutIncidence hp ha selection).portEdge p = first ∧
      (generalCutIncidence hp ha selection).portEdge q = second ∧
      M.OSerialAdjacent (M.portEdge p) (M.portEdge q) := by
  rcases adjacent with next | next
  · obtain ⟨atom, p, q, kind, pair, pe, qe⟩ := next_ports next
    exact ⟨p, q, pe, qe, Or.inl ⟨atom, kind, serial_ports
      ((generalCut_definition73SerialPairAt_iff hp ha selection atom p q).mp pair)⟩⟩
  · obtain ⟨atom, q, p, kind, pair, qe, pe⟩ := next_ports next
    exact ⟨p, q, pe, qe, Or.inr ⟨atom, kind, serial_ports
      ((generalCut_definition73SerialPairAt_iff hp ha selection atom q p).mp pair)⟩⟩

private theorem original_adjacent_ports {M : RawIncidence}
    (hp : M.LinePathWellFormed) (ha : M.ParentAcyclic) (selection : Finset M.Atom)
    {first second : M.Edge} (adjacent : M.OSerialAdjacent first second) :
    ∃ p q : M.Port, M.portEdge p = first ∧ M.portEdge q = second ∧
      (generalCutIncidence hp ha selection).OSerialAdjacent
        ((generalCutIncidence hp ha selection).portEdge p)
        ((generalCutIncidence hp ha selection).portEdge q) := by
  rcases adjacent with next | next
  · obtain ⟨atom, p, q, kind, pair, pe, qe⟩ := next_ports next
    exact ⟨p, q, pe, qe, Or.inl ⟨atom, kind, serial_ports
      ((generalCut_definition73SerialPairAt_iff hp ha selection atom p q).mpr pair)⟩⟩
  · obtain ⟨atom, q, p, kind, pair, qe, pe⟩ := next_ports next
    exact ⟨p, q, pe, qe, Or.inr ⟨atom, kind, serial_ports
      ((generalCut_definition73SerialPairAt_iff hp ha selection atom q p).mpr pair)⟩⟩

/-- On an unaffected original class, the actual whole cut preserves and
reflects maximal O-connectivity of the original port labels. -/
theorem cut_sameClass_iff {M : RawIncidence}
    (hp : M.LinePathWellFormed) (ha : M.ParentAcyclic) (selection : Finset M.Atom)
    (first second : M.Port)
    (unaffected : ¬ OriginalClassAffected hp selection (M.maximalOvSegmentOf (M.portEdge first))) :
    (generalCutIncidence hp ha selection).SameMaximalOvSegment
        ((generalCutIncidence hp ha selection).portEdge first)
        ((generalCutIncidence hp ha selection).portEdge second) ↔
      M.SameMaximalOvSegment (M.portEdge first) (M.portEdge second) := by
  let N := generalCutIncidence hp ha selection
  constructor
  · intro same
    have reflect {edge : N.Edge}
        (path : N.SameMaximalOvSegment (N.portEdge first) edge) :
        ∃ port : M.Port, N.portEdge port = edge ∧
          M.SameMaximalOvSegment (M.portEdge first) (M.portEdge port) := by
      induction path with
      | refl => exact ⟨first, rfl, Relation.ReflTransGen.refl⟩
      | tail _before step ih =>
          obtain ⟨port, portEq, original⟩ := ih
          obtain ⟨p, q, pe, qe, originalStep⟩ := cut_adjacent_ports hp ha selection step
          have localUnaffected := unaffected_of_same hp selection original unaffected
          have sameEdge := (cut_port_eq_iff hp ha selection port p localUnaffected).mp
            (pe.trans portEq.symm)
          refine ⟨q, qe, original.trans ?_⟩
          rw [← sameEdge]
          exact M.sameMaximalOvSegment_of_oSerialAdjacent originalStep
    obtain ⟨port, portEq, original⟩ := reflect same
    have sameEdge := (cut_port_eq_iff hp ha selection port second
      (unaffected_of_same hp selection original unaffected)).mp portEq.symm
    rwa [sameEdge]
  · intro same
    have lift {edge : M.Edge} (path : M.SameMaximalOvSegment (M.portEdge first) edge) :
        ∀ port : M.Port, M.portEdge port = edge →
          N.SameMaximalOvSegment (N.portEdge first) (N.portEdge port) := by
      induction path with
      | refl =>
          intro port edgeEq
          rw [(cut_port_eq_iff hp ha selection first port unaffected).mpr edgeEq]
          exact Relation.ReflTransGen.refl
      | tail before step ih =>
          intro port edgeEq
          obtain ⟨p, q, pe, qe, mapped⟩ := original_adjacent_ports hp ha selection step
          have original : M.SameMaximalOvSegment (M.portEdge first) (M.portEdge q) := by
            rw [qe]
            exact Relation.ReflTransGen.tail before step
          have endEq := (cut_port_eq_iff hp ha selection q port
            (unaffected_of_same hp selection original unaffected)).mpr (edgeEq.trans qe.symm)
          rw [endEq]
          exact (ih p pe).trans (N.sameMaximalOvSegment_of_oSerialAdjacent mapped)
    exact lift same second rfl

private theorem cut_segmentAtoms {M : RawIncidence}
    (hp : M.LinePathWellFormed) (ha : M.ParentAcyclic) (selection : Finset M.Atom)
    (port : M.Port)
    (unaffected : ¬ OriginalClassAffected hp selection (M.maximalOvSegmentOf (M.portEdge port))) :
    (generalCutIncidence hp ha selection).segmentAtoms
        ((generalCutIncidence hp ha selection).portEdge port) = M.segmentAtoms (M.portEdge port) := by
  ext atom
  refine ((generalCutIncidence hp ha selection).mem_segmentAtoms _ atom).trans ?_
  refine Iff.trans ?_ (M.mem_segmentAtoms (M.portEdge port) atom).symm
  exact exists_congr fun other => and_congr Iff.rfl
    (cut_sameClass_iff hp ha selection port other unaffected)

private theorem inverse_port_readers {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (r : ComponentRestrictionRealization source target components) (port : target.incidence.Port) :
    source.incidence.portAtom (r.portEquiv.symm port).val =
        (r.atomEquiv.symm (target.incidence.portAtom port)).val ∧
      source.incidence.portEdge (r.portEquiv.symm port).val =
        (r.edgeEquiv.symm (target.incidence.portEdge port)).val := by
  constructor
  · have same : (r.portEquiv.symm port).atom = r.atomEquiv.symm (target.incidence.portAtom port) := by
      apply r.atomEquiv.injective
      rw [← r.portAtom_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact congrArg Subtype.val same
  · have same : (r.portEquiv.symm port).edge = r.edgeEquiv.symm (target.incidence.portEdge port) := by
      apply r.edgeEquiv.injective
      rw [← r.portEdge_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact congrArg Subtype.val same

private theorem restriction_segmentAtoms {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (r : ComponentRestrictionRealization source target components)
    (edge : target.incidence.Edge) (atom : target.incidence.Atom) :
    atom ∈ target.incidence.segmentAtoms edge ↔
      (r.atomEquiv.symm atom).val ∈ source.incidence.segmentAtoms (r.edgeEquiv.symm edge).val := by
  rw [target.incidence.mem_segmentAtoms, source.incidence.mem_segmentAtoms]
  constructor
  · rintro ⟨port, atAtom, same⟩
    refine ⟨(r.portEquiv.symm port).val, ?_, ?_⟩
    · rw [(inverse_port_readers r port).1, atAtom]
    · rw [(inverse_port_readers r port).2]
      exact r.sameMaximalOvSegment_reflect same
  · rintro ⟨port, atAtom, same⟩
    let retained := ComponentRestrictionConstruction.portAtRetainedAtom components
      (r.atomEquiv.symm atom) port atAtom
    refine ⟨r.portEquiv retained, ?_, ?_⟩
    · rw [r.portAtom_map]
      have atoms : retained.atom = r.atomEquiv.symm atom := Subtype.ext atAtom
      rw [atoms, Equiv.apply_symm_apply]
    · have mapped := r.sameMaximalOvSegment_map (r.edgeEquiv.symm edge).property
        retained.edge.property same
      change target.incidence.SameMaximalOvSegment
        (r.edgeEquiv (r.edgeEquiv.symm edge)) (r.edgeEquiv retained.edge) at mapped
      rw [Equiv.apply_symm_apply] at mapped
      rw [r.portEdge_map]
      exact mapped

private theorem restriction_branch_edges {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (r : ComponentRestrictionRealization source target components)
    (p : source.incidence.Definition73AtomBranchPresentationFamily)
    (c : target.incidence.Atom × Bool) :
    let q := fun atom => r.targetAtomBranchPresentation (p (r.atomEquiv.symm atom).val)
    (r.edgeEquiv.symm (branchBottomEdge q c)).val =
        branchBottomEdge p ((r.atomEquiv.symm c.1).val, c.2) ∧
      (r.edgeEquiv.symm (branchTopEdge q c)).val =
        branchTopEdge p ((r.atomEquiv.symm c.1).val, c.2) := by
  dsimp only
  have direct := r.targetAtomBranchPresentation_source_direct (p (r.atomEquiv.symm c.1).val)
  rcases c with ⟨atom, branch⟩
  cases branch
  · constructor
    · exact (inverse_port_readers r _).2.symm.trans (congrArg source.incidence.portEdge direct.1)
    · exact (inverse_port_readers r _).2.symm.trans (congrArg source.incidence.portEdge direct.2.2.1)
  · constructor
    · exact (inverse_port_readers r _).2.symm.trans (congrArg source.incidence.portEdge direct.2.1)
    · exact (inverse_port_readers r _).2.symm.trans (congrArg source.incidence.portEdge direct.2.2.2)

private theorem branch_atoms {M : RawIncidence}
    (p : M.Definition73AtomBranchPresentationFamily) (c : M.Atom × Bool) :
    c.1 ∈ M.segmentAtoms (branchBottomEdge p c) := by
  obtain ⟨port, atAtom, _, atEdge⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp (branch_serial p c).1
  exact (M.mem_segmentAtoms _ _).mpr ⟨port, atAtom, by rw [atEdge]; exact Relation.ReflTransGen.refl⟩

private theorem uniformly_selected {M : RawIncidence} (hp : M.LinePathWellFormed)
    (selection : Finset M.Atom) (edge : M.Edge)
    (unaffected : ¬ OriginalClassAffected hp selection (M.maximalOvSegmentOf edge))
    (existsSelected : ∃ atom ∈ M.segmentAtoms edge, atom ∈ selection) :
    ∀ atom ∈ M.segmentAtoms edge, atom ∈ selection := by
  intro atom incident
  by_contra outside
  exact unaffected ((affected_iff hp selection edge).mpr ⟨existsSelected, atom, incident, outside⟩)

section FreeOutput

variable (data : MoleculeData) (wf : data.WellFormed) (selection : Finset data.incidence.Atom)

private abbrev freeData := generalCutOutputData data wf selection true
private abbrev freeName (atom : (freeData data wf selection).incidence.Atom) : data.incidence.Atom :=
  (generalCutOutputAtomEquiv data wf selection true atom).val
private abbrev freePresentation (p : data.incidence.Definition73AtomBranchPresentationFamily) :=
  generalCutOutputBranchPresentationFamily data wf selection true
    (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic selection p)

private theorem freeName_injective : Function.Injective (freeName data wf selection) := by
  intro first second same
  exact (generalCutOutputAtomEquiv data wf selection true).injective (Subtype.ext same)

private theorem freeName_selected (atom : (freeData data wf selection).incidence.Atom) :
    freeName data wf selection atom ∈ selection :=
  of_decide_eq_true (generalCutOutputAtomEquiv data wf selection true atom).property

private theorem image_selected (childSelection : Finset (freeData data wf selection).incidence.Atom)
    (atom : (freeData data wf selection).incidence.Atom) :
    freeName data wf selection atom ∈ childSelection.image (freeName data wf selection) ↔
      atom ∈ childSelection := by
  exact Finset.mem_image.trans ⟨fun ⟨other, chosen, same⟩ =>
    (freeName_injective data wf selection same) ▸ chosen,
    fun chosen => ⟨atom, chosen, rfl⟩⟩

private theorem free_branch_readers (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (c : (freeData data wf selection).incidence.Atom × Bool) :
    let r := generalCutOutputRealization data wf selection true
    (r.edgeEquiv.symm (branchBottomEdge (freePresentation data wf selection p) c)).val =
        (generalCutData data wf selection).incidence.portEdge
          (if c.2 then (p (freeName data wf selection c.1)).bottomSecond
           else (p (freeName data wf selection c.1)).bottomFirst) ∧
      (r.edgeEquiv.symm (branchTopEdge (freePresentation data wf selection p) c)).val =
        (generalCutData data wf selection).incidence.portEdge
          (if c.2 then (p (freeName data wf selection c.1)).topSecond
           else (p (freeName data wf selection c.1)).topFirst) := by
  rcases c with ⟨atom, branch⟩
  cases branch <;> exact restriction_branch_edges (generalCutOutputRealization data wf selection true)
    (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic selection p) _

private theorem free_branch_forms (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (c : (freeData data wf selection).incidence.Atom × Bool) :
    let old := (freeName data wf selection c.1, c.2)
    let target := (freeData data wf selection).incidence
    let q := freePresentation data wf selection p
    (target.edgeForm (branchBottomEdge q c) = .bond →
        data.incidence.edgeForm (branchBottomEdge p old) = .bond) ∧
      (target.edgeForm (branchTopEdge q c) = .bond →
        data.incidence.edgeForm (branchTopEdge p old) = .bond) := by
  dsimp only
  let r := generalCutOutputRealization data wf selection true
  have reflect (port : data.incidence.Port) (edge : (freeData data wf selection).incidence.Edge)
      (reader : (r.edgeEquiv.symm edge).val = (generalCutData data wf selection).incidence.portEdge port)
      (bond : (freeData data wf selection).incidence.edgeForm edge = .bond) :
      data.incidence.edgeForm (data.incidence.portEdge port) = .bond := by
    by_contra nonbond
    have form := r.edgeForm_map (r.edgeEquiv.symm edge)
    rw [Equiv.apply_symm_apply, bond, reader] at form
    have inherited := generalCutRaw_inherited_portForm wf.linePathWellFormed
      wf.parentAcyclic selection port nonbond
    exact nonbond (inherited.symm.trans form.symm)
  rcases c with ⟨atom, branch⟩
  cases branch <;> exact ⟨reflect _ _ (free_branch_readers data wf selection p _).1,
    reflect _ _ (free_branch_readers data wf selection p _).2⟩

private theorem free_branch_forms_of_unaffected
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (c : (freeData data wf selection).incidence.Atom × Bool)
    (kind : data.incidence.atomKind (freeName data wf selection c.1) = .O)
    (unaffected : ¬ OriginalClassAffected wf.linePathWellFormed selection
      (data.incidence.maximalOvSegmentOf (branchBottomEdge p (freeName data wf selection c.1, c.2)))) :
    let target := (freeData data wf selection).incidence
    let q := freePresentation data wf selection p
    target.edgeForm (branchBottomEdge q c) =
        data.incidence.edgeForm (branchBottomEdge p (freeName data wf selection c.1, c.2)) ∧
      target.edgeForm (branchTopEdge q c) =
        data.incidence.edgeForm (branchTopEdge p (freeName data wf selection c.1, c.2)) := by
  dsimp only
  let r := generalCutOutputRealization data wf selection true
  have upperUnaffected := unaffected_of_same wf.linePathWellFormed selection
    (data.incidence.sameMaximalOvSegment_of_oSerialNext
      ⟨_, kind, branch_serial p (freeName data wf selection c.1, c.2)⟩) unaffected
  have form (port : data.incidence.Port) (edge : (freeData data wf selection).incidence.Edge)
      (reader : (r.edgeEquiv.symm edge).val = (generalCutData data wf selection).incidence.portEdge port)
      (noClass : ¬ OriginalClassAffected wf.linePathWellFormed selection
        (data.incidence.maximalOvSegmentOf (data.incidence.portEdge port))) :
      (freeData data wf selection).incidence.edgeForm edge =
        data.incidence.edgeForm (data.incidence.portEdge port) := by
    have untouched : ¬ OriginalPortAffected wf.linePathWellFormed selection port := fun h => noClass h.2
    have mapping := r.edgeForm_map (r.edgeEquiv.symm edge)
    rw [Equiv.apply_symm_apply, reader] at mapping
    change _ = (generalCutRaw wf.linePathWellFormed wf.parentAcyclic selection).edgeForm
      ((generalCutRaw wf.linePathWellFormed wf.parentAcyclic selection).portEdge port) at mapping
    rw [generalCutRaw_portEdge_untouched wf.linePathWellFormed wf.parentAcyclic selection port untouched,
      generalCutRaw_untouched_edgeForm] at mapping
    exact mapping
  rcases c with ⟨atom, branch⟩
  cases branch <;> exact ⟨form _ _ (free_branch_readers data wf selection p _).1 unaffected,
    form _ _ (free_branch_readers data wf selection p _).2 upperUnaffected⟩

private theorem free_segmentAtoms (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (c : (freeData data wf selection).incidence.Atom × Bool)
    (unaffected : ¬ OriginalClassAffected wf.linePathWellFormed selection
      (data.incidence.maximalOvSegmentOf (branchBottomEdge p (freeName data wf selection c.1, c.2))))
    (atom : (freeData data wf selection).incidence.Atom) :
    atom ∈ (freeData data wf selection).incidence.segmentAtoms
        (branchBottomEdge (freePresentation data wf selection p) c) ↔
      freeName data wf selection atom ∈ data.incidence.segmentAtoms
        (branchBottomEdge p (freeName data wf selection c.1, c.2)) := by
  let r := generalCutOutputRealization data wf selection true
  let port : data.incidence.Port :=
    if c.2 then (p (freeName data wf selection c.1)).bottomSecond
    else (p (freeName data wf selection c.1)).bottomFirst
  have portEq : data.incidence.portEdge port =
      branchBottomEdge p (freeName data wf selection c.1, c.2) := by
    dsimp only [port]
    cases c.2 <;> rfl
  have reader : (r.edgeEquiv.symm
      (branchBottomEdge (freePresentation data wf selection p) c)).val =
      (generalCutIncidence wf.linePathWellFormed wf.parentAcyclic selection).portEdge port :=
    (free_branch_readers data wf selection p c).1
  have originalClass := cut_segmentAtoms wf.linePathWellFormed wf.parentAcyclic selection port
    (by rw [portEq]; exact unaffected)
  have classTransport : (generalCutData data wf selection).incidence.segmentAtoms
      (r.edgeEquiv.symm (branchBottomEdge (freePresentation data wf selection p) c)).val =
      data.incidence.segmentAtoms (branchBottomEdge p (freeName data wf selection c.1, c.2)) := by
    change (generalCutIncidence wf.linePathWellFormed wf.parentAcyclic selection).segmentAtoms _ = _
    rw [reader]
    exact originalClass.trans (congrArg data.incidence.segmentAtoms portEq)
  have restricted := restriction_segmentAtoms r
    (branchBottomEdge (freePresentation data wf selection p) c) atom
  rw [classTransport] at restricted
  exact restricted

private theorem free_affected_iff (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (childSelection : Finset (freeData data wf selection).incidence.Atom)
    (c : (freeData data wf selection).incidence.Atom × Bool)
    (unaffected : ¬ OriginalClassAffected wf.linePathWellFormed selection
      (data.incidence.maximalOvSegmentOf (branchBottomEdge p (freeName data wf selection c.1, c.2)))) :
    OriginalClassAffected (generalCutOutputData_wellFormed data wf selection true).linePathWellFormed
        childSelection ((freeData data wf selection).incidence.maximalOvSegmentOf
          (branchBottomEdge (freePresentation data wf selection p) c)) ↔
      OriginalClassAffected wf.linePathWellFormed (childSelection.image (freeName data wf selection))
        (data.incidence.maximalOvSegmentOf (branchBottomEdge p (freeName data wf selection c.1, c.2))) := by
  rw [affected_iff, affected_iff]
  have allSelected := uniformly_selected wf.linePathWellFormed selection _ unaffected
    ⟨freeName data wf selection c.1, branch_atoms p _, freeName_selected data wf selection c.1⟩
  have witnesses (predicate : data.incidence.Atom → Prop) :
      (∃ atom ∈ (freeData data wf selection).incidence.segmentAtoms
        (branchBottomEdge (freePresentation data wf selection p) c), predicate (freeName data wf selection atom)) ↔
      ∃ atom ∈ data.incidence.segmentAtoms
        (branchBottomEdge p (freeName data wf selection c.1, c.2)), predicate atom := by
    constructor
    · rintro ⟨atom, incident, value⟩
      exact ⟨_, (free_segmentAtoms data wf selection p c unaffected atom).mp incident, value⟩
    · rintro ⟨atom, incident, value⟩
      let named := (generalCutOutputAtomEquiv data wf selection true).symm
        ⟨atom, decide_eq_true (allSelected atom incident)⟩
      have decoded : freeName data wf selection named = atom :=
        congrArg Subtype.val ((generalCutOutputAtomEquiv data wf selection true).apply_symm_apply _)
      exact ⟨named, (free_segmentAtoms data wf selection p c unaffected named).mpr
        (by rw [decoded]; exact incident), by rw [decoded]; exact value⟩
  have selected := witnesses (fun atom => atom ∈ childSelection.image (freeName data wf selection))
  have unselected := witnesses (fun atom => atom ∉ childSelection.image (freeName data wf selection))
  simp only [image_selected data wf selection childSelection] at selected unselected
  exact and_congr selected unselected

private theorem free_mask_off_parent (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (childSelection : Finset (freeData data wf selection).incidence.Atom)
    (c : (freeData data wf selection).incidence.Atom × Bool)
    (outside : (freeName data wf selection c.1, c.2) ∉
      actualConsumedMask wf.linePathWellFormed p selection) :
    c ∈ actualConsumedMask (generalCutOutputData_wellFormed data wf selection true).linePathWellFormed
        (freePresentation data wf selection p) childSelection ↔
      (freeName data wf selection c.1, c.2) ∈ actualConsumedMask wf.linePathWellFormed p
        (childSelection.image (freeName data wf selection)) := by
  let childWF := generalCutOutputData_wellFormed data wf selection true
  have kindRead := generalCutOutput_atomKind data wf selection true c.1
  have noClass
      (kind : data.incidence.atomKind (freeName data wf selection c.1) = .O)
      (bottom : data.incidence.edgeForm (branchBottomEdge p (freeName data wf selection c.1, c.2)) = .bond)
      (top : data.incidence.edgeForm (branchTopEdge p (freeName data wf selection c.1, c.2)) = .bond) :
      ¬ OriginalClassAffected wf.linePathWellFormed selection
        (data.incidence.maximalOvSegmentOf (branchBottomEdge p (freeName data wf selection c.1, c.2))) := by
    intro affected
    exact outside ((mem_actualConsumedMask_iff wf.linePathWellFormed wf.parentAcyclic p selection _).mpr
      ⟨kind, bottom, top, affected⟩)
  rw [mem_actualConsumedMask_iff childWF.linePathWellFormed childWF.parentAcyclic,
    mem_actualConsumedMask_iff wf.linePathWellFormed wf.parentAcyclic]
  constructor
  · rintro ⟨kind, bottom, top, affected⟩
    have originalKind : data.incidence.atomKind (freeName data wf selection c.1) = .O :=
      kindRead.symm.trans kind
    have originalBottom := (free_branch_forms data wf selection p c).1 bottom
    have originalTop := (free_branch_forms data wf selection p c).2 top
    exact ⟨originalKind, originalBottom, originalTop,
      (free_affected_iff data wf selection p childSelection c
        (noClass originalKind originalBottom originalTop)).mp affected⟩
  · rintro ⟨kind, bottom, top, affected⟩
    have unaffected := noClass kind bottom top
    have forms := free_branch_forms_of_unaffected data wf selection p c kind unaffected
    exact ⟨kindRead.trans kind, forms.1.trans bottom, forms.2.trans top,
      (free_affected_iff data wf selection p childSelection c unaffected).mpr affected⟩

/-- A second cut of the ACTUAL free child consumes, outside the first
mask, exactly the original coordinates consumed by its literal original
atom selection. Parent-affected classes are absorbed by the first mask;
untouched classes are transported by their real ports and maximal paths.
There is no class-alignment, mask-alignment, or source-law premise. -/
theorem actual_nested_consumedMask_union
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (childSelection : Finset (generalCutOutputData data wf selection true).incidence.Atom) :
    let freeName := fun atom => (generalCutOutputAtomEquiv data wf selection true atom).val
    let freePresentations := generalCutOutputBranchPresentationFamily data wf selection true
      (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic selection presentations)
    let parentMask := actualConsumedMask wf.linePathWellFormed presentations selection
    parentMask ∪ (actualConsumedMask
        (generalCutOutputData_wellFormed data wf selection true).linePathWellFormed
        freePresentations childSelection).image (fun coordinate => (freeName coordinate.1, coordinate.2)) =
      parentMask ∪ actualConsumedMask wf.linePathWellFormed presentations (childSelection.image freeName) := by
  dsimp only
  ext coordinate
  constructor
  · intro unionMember
    rcases Finset.mem_union.mp unionMember with parentMember | liftedMember
    · exact Finset.mem_union_left _ parentMember
    · by_cases parentMember : coordinate ∈ actualConsumedMask wf.linePathWellFormed presentations selection
      · exact Finset.mem_union_left _ parentMember
      · obtain ⟨childCoordinate, childMember, same⟩ := Finset.mem_image.mp liftedMember
        have outside : (freeName data wf selection childCoordinate.1, childCoordinate.2) ∉
            actualConsumedMask wf.linePathWellFormed presentations selection := by
          rw [same]
          exact parentMember
        have originalMember := (free_mask_off_parent data wf selection presentations childSelection
          childCoordinate outside).mp childMember
        exact Finset.mem_union_right _ (by rw [← same]; exact originalMember)
  · intro unionMember
    rcases Finset.mem_union.mp unionMember with parentMember | originalMember
    · exact Finset.mem_union_left _ parentMember
    · by_cases parentMember : coordinate ∈ actualConsumedMask wf.linePathWellFormed presentations selection
      · exact Finset.mem_union_left _ parentMember
      · have facts := (mem_actualConsumedMask_iff wf.linePathWellFormed wf.parentAcyclic presentations
          (childSelection.image (freeName data wf selection)) coordinate).mp originalMember
        have unaffected : ¬ OriginalClassAffected wf.linePathWellFormed selection
            (data.incidence.maximalOvSegmentOf (branchBottomEdge presentations coordinate)) := by
          intro affected
          exact parentMember ((mem_actualConsumedMask_iff wf.linePathWellFormed wf.parentAcyclic
            presentations selection coordinate).mpr ⟨facts.1, facts.2.1, facts.2.2.1, affected⟩)
        obtain ⟨selectedAtom, incident, chosen⟩ :=
          ((affected_iff wf.linePathWellFormed _ _).mp facts.2.2.2).1
        have selectedInParent : selectedAtom ∈ selection := by
          obtain ⟨childAtom, _childMember, decoded⟩ := Finset.mem_image.mp chosen
          rw [← decoded]
          exact freeName_selected data wf selection childAtom
        have coordinateSelected := uniformly_selected wf.linePathWellFormed selection _ unaffected
          ⟨selectedAtom, incident, selectedInParent⟩ coordinate.1 (branch_atoms presentations coordinate)
        let childAtom := (generalCutOutputAtomEquiv data wf selection true).symm
          ⟨coordinate.1, decide_eq_true coordinateSelected⟩
        have decoded : freeName data wf selection childAtom = coordinate.1 :=
          congrArg Subtype.val ((generalCutOutputAtomEquiv data wf selection true).apply_symm_apply _)
        have same : (freeName data wf selection childAtom, coordinate.2) = coordinate :=
          Prod.ext decoded rfl
        have outside : (freeName data wf selection childAtom, coordinate.2) ∉
            actualConsumedMask wf.linePathWellFormed presentations selection := by
          rw [same]
          exact parentMember
        have childMember := (free_mask_off_parent data wf selection presentations childSelection
          (childAtom, coordinate.2) outside).mpr (by rw [same]; exact originalMember)
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(childAtom, coordinate.2), childMember, same⟩)

end FreeOutput

end
end Boltzmann.Molecule.ActualNestedConsumedMask
