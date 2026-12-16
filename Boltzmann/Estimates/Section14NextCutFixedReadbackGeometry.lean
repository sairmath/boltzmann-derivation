module

public import Boltzmann.Estimates.Section14NextCutFixedLines
public import Boltzmann.Molecule.ActualNestedConsumedMask

/-!
# Actual continued fixed inputs retain their native true TOP readback

An inherited frozen BOTTOM's maximal O fragment is untouched by the next
selected C. Its original true TOP follows it into the SAME retained child;
all original port identities and maximal-O connectivity are transported.
Internal copies retain the existing serial O proof. This pointwise native
geometry supplies EACH fixed-input contact readback for the continued
physical14.28/P6.1/Theorem1 source, before any volume or test is integrated.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14NextCutFixedReadbackGeometry

open Classical Definition812OrderedCut
open RawIncidence.OvSegment AffectedSegmentPorts GeneralCutRaw GeneralCutLinePath
open GeneralCutAnchors GeneralCutFixedData GeneralCutInheritedEnds GeneralCutRegular OriginalPortBridge
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOrderedCoordinates
open ActualInternalCopyRoute Section14FirstCutInternalBottom Section14FirstCutFixedLines
open Section14FirstCutFrozenLines ActualNestedConsumedMask

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization) (last : Fin data.incidence.atomCount)

local notation "S" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wf S)
local notation "Out" => MoleculeData.incidence (generalCutOutputData data wf S false)
local notation "outPath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutOutputData_wellFormed data wf S false)

private theorem internal_bottom_same_segment_top
    (edge : Definition73FixedEdge Out)
    (entry : Σ edgeClass : AffectedOriginalClass hp S,
      InternalUnselected (affectedSelectedIndices hp ha S edgeClass))
    (copyRead : internalFixedCopy data wf S entry = generalCutOutputFixedEdge data wf S false edge) :
    (Out).SameMaximalOvSegment edge.val
      ((outPath).lineEnds.topEndOf ((Out).lineOfEdge edge.val)).val := by
  let r := generalCutOutputRealization data wf S false
  have pair := internal_o_pair_in_remainder data wf schedule last entry
  have ports := internal_pair_original_ports data wf S entry.1 entry.2
  dsimp only [generalCutData] at ports
  have serial := generalCutIncidence_serialPair_of_original_ports hp ha S _ _ pair.2.1
  rw [ports.2.1, ports.2.2.1] at serial
  have same : (Whole).SameMaximalOvSegment
      (r.edgeEquiv.symm edge.val).val (internalFreeEdge data wf S entry) := by
    change (Whole).SameMaximalOvSegment
      (generalCutOutputFixedEdge data wf S false edge).val _
    rw [← copyRead]
    rcases serial with forward | backward
    · exact (Whole).sameMaximalOvSegment_symm
        ((Whole).sameMaximalOvSegment_of_serialAt_oAtom pair.1 forward)
    · exact (Whole).sameMaximalOvSegment_of_serialAt_oAtom pair.1 backward
  have freeMem := (generalCutOutput_edge_mem_iff data wf S false
    (internalFreeEdge data wf S entry)).mpr (decide_eq_false pair.2.2.2.1)
  let other : ComponentRestrictionEdge (generalCutData data wf S)
      (generalCutOutputComponents data wf S false) :=
    ⟨internalFreeEdge data wf S entry, freeMem⟩
  let otherTop : ComponentRestrictionTopEnd (generalCutData data wf S)
      (generalCutOutputComponents data wf S false) :=
    ⟨⟨internalFreeEdge data wf S entry, pair.2.2.1⟩,
      ((generalCutData data wf S).mem_edgesInMoleculeComponents_iff _ _).mp freeMem⟩
  have otherIsTop : (Out).IsTopEnd (r.edgeEquiv other) := by
    have read : (r.topEndEquiv otherTop).val = r.edgeEquiv other := r.topEndEquiv_edge otherTop
    rw [← read]
    exact (r.topEndEquiv otherTop).property
  have transferred := r.sameMaximalOvSegment_map (r.edgeEquiv.symm edge.val).property freeMem same
  change (Out).SameMaximalOvSegment
    (r.edgeEquiv (r.edgeEquiv.symm edge.val)) (r.edgeEquiv other) at transferred
  rw [r.edgeEquiv.apply_symm_apply] at transferred
  have line := (Out).lineOfEdge_eq_of_sameMaximalOvSegment transferred
  rw [line, (outPath).lineEnds.topEndOf_lineOfEdge ⟨r.edgeEquiv other, otherIsTop⟩]
  exact transferred


private theorem inherited_bottom_target_top
    (inheritedFrozen : ∀ edge : Definition73FixedEdge data.incidence,
      data.incidence.IsBottomEnd edge.val → ∀ port : data.incidence.Port,
        data.incidence.atomKind (data.incidence.portAtom port) = .C →
          data.incidence.lineOfEdge (data.incidence.portEdge port) ≠ data.incidence.lineOfEdge edge.val)
    (originalSameTop : ∀ edge : Definition73FixedEdge data.incidence,
      data.incidence.SameMaximalOvSegment edge.val ((hp).lineEnds.topEndOf
        (data.incidence.lineOfEdge edge.val)).val)
    (selectedC : data.incidence.atomKind (schedule.atomAt last) = .C)
    (edge : Definition73FixedEdge Out)
    (original : Definition73FixedEdge data.incidence) (hb : data.incidence.IsBottomEnd original.val)
    (tag : generalCutFixedEdgeEquiv hp ha S (generalCutOutputFixedEdge data wf S false edge) =
      Sum.inl original) :
    ∃ top : (Out).TopEnd, (Out).SameMaximalOvSegment edge.val top.val ∧
      ((generalCutOutputRealization data wf S false).topEndEquiv.symm top).val =
        generalCutTopEndEmbedding hp ha S ((hp).lineEnds.topEndOf (data.incidence.lineOfEdge original.val)) := by
  let r := generalCutOutputRealization data wf S false
  let oldTop := (hp).lineEnds.topEndOf (data.incidence.lineOfEdge original.val)
  have originalForm := (data.incidence.mem_fixedEndEdges _).mp original.property
  have bottomNonempty : data.incidence.edgeForm
      ((hp).lineEnds.bottomEndOf (data.incidence.lineOfEdge original.val)).val ≠ .emptyEnd := by
    rw [(hp).lineEnds.bottomEndOf_lineOfEdge ⟨original.val, hb⟩, originalForm]
    simp
  have topNonempty : data.incidence.edgeForm oldTop.val ≠ .emptyEnd :=
    ((hp).exists_traversal_of_bottom_not_emptyEnd _ bottomNonempty).1
  obtain ⟨p, pMember, _pSide⟩ : ∃ p : data.incidence.Port,
      p ∈ data.incidence.portsOfEdge original.val ∧ data.incidence.portSide p = .bottom := by
    rcases (data.incidence.isBottomEnd_iff _).mp hb with ⟨_, empty | port⟩
    · rw [originalForm] at empty
      cases empty
    · exact port
  obtain ⟨q, qMember, _qSide⟩ : ∃ q : data.incidence.Port,
      q ∈ data.incidence.portsOfEdge oldTop.val ∧ data.incidence.portSide q = .top := by
    rcases (data.incidence.isTopEnd_iff _).mp oldTop.property with ⟨_, empty | port⟩
    · exact False.elim (topNonempty empty)
    · exact port
  have pEdge := (data.incidence.mem_portsOfEdge _ _).mp pMember
  have qEdge := (data.incidence.mem_portsOfEdge _ _).mp qMember
  have unaffected : ¬ OriginalClassAffected hp S (data.incidence.maximalOvSegmentOf original.val) := by
    intro affected
    obtain ⟨atom, incident, chosen⟩ := ((affected_iff hp S original.val).mp affected).1
    obtain ⟨port, atAtom, same⟩ := (data.incidence.mem_segmentAtoms _ atom).mp incident
    have atLast := Finset.mem_singleton.mp chosen
    have kind : data.incidence.atomKind (data.incidence.portAtom port) = .C := by
      rw [atAtom, atLast]
      exact selectedC
    exact inheritedFrozen original hb port kind
      (data.incidence.lineOfEdge_eq_of_sameMaximalOvSegment same).symm
  have samePorts : data.incidence.SameMaximalOvSegment
      (data.incidence.portEdge p) (data.incidence.portEdge q) := by
    rw [pEdge, qEdge]
    exact originalSameTop original
  have wholeSame := (cut_sameClass_iff hp ha S p q (by rw [pEdge]; exact unaffected)).mpr samePorts
  have decoded := congrArg (generalCutFixedEdgeEquiv hp ha S).symm tag
  rw [Equiv.symm_apply_apply] at decoded
  have literal := (congrArg Subtype.val decoded).trans
    (generalCutFixedEdgeEquiv_symm_original_val hp ha S original)
  change (r.edgeEquiv.symm edge.val).val = _ at literal
  let oldEnd : ↥data.incidence.endEdges := ⟨original.val,
    (data.incidence.isBottomEnd_iff _).mp hb |>.1⟩
  have bottomRetained : (r.edgeEquiv.symm edge.val).val = generalCutRetainedEnd hp ha S oldEnd := by
    rw [literal]
    rfl
  have pRead := (generalCutRetainedEnd_portEdge_iff hp ha S oldEnd p).mpr pEdge
  rw [← bottomRetained] at pRead
  have qRead : (Whole).portEdge q = (generalCutTopEndEmbedding hp ha S oldTop).val :=
    (generalCutRetainedEnd_portEdge_iff hp ha S
      ⟨oldTop.val, ((data.incidence.isTopEnd_iff _).mp oldTop.property).1⟩ q).mpr qEdge
  change (generalCutIncidence hp ha S).portEdge q =
    (generalCutTopEndEmbedding hp ha S oldTop).val at qRead
  rw [pRead, qRead] at wholeSame
  have bottomAllocation := (generalCutOutput_edge_mem_iff data wf S false _).mp
    (r.edgeEquiv.symm edge.val).property
  have topAllocation : decide (GeneralCutEdgeFree data wf S
      (generalCutTopEndEmbedding hp ha S oldTop).val) = false := by
    rw [generalCutEdgeFree_iff_of_sameComponent data wf S
      ((Whole).sameMaximalOvSegment_symm wholeSame).sameDeletedCluster.sameMoleculeComponent]
    exact bottomAllocation
  have topMem := (generalCutOutput_edge_mem_iff data wf S false _).mpr topAllocation
  let other : ComponentRestrictionEdge (generalCutData data wf S)
      (generalCutOutputComponents data wf S false) :=
    ⟨(generalCutTopEndEmbedding hp ha S oldTop).val, topMem⟩
  let otherTop : ComponentRestrictionTopEnd (generalCutData data wf S)
      (generalCutOutputComponents data wf S false) :=
    ⟨generalCutTopEndEmbedding hp ha S oldTop,
      ((generalCutData data wf S).mem_edgesInMoleculeComponents_iff _ _).mp topMem⟩
  have otherIsTop : (Out).IsTopEnd (r.edgeEquiv other) := by
    have read : (r.topEndEquiv otherTop).val = r.edgeEquiv other := r.topEndEquiv_edge otherTop
    rw [← read]
    exact (r.topEndEquiv otherTop).property
  have transferred := r.sameMaximalOvSegment_map (r.edgeEquiv.symm edge.val).property topMem wholeSame
  change (Out).SameMaximalOvSegment
    (r.edgeEquiv (r.edgeEquiv.symm edge.val)) (r.edgeEquiv other) at transferred
  rw [r.edgeEquiv.apply_symm_apply] at transferred
  have topEdge := r.topEndEquiv_edge otherTop
  rw [← topEdge] at transferred
  refine ⟨r.topEndEquiv otherTop, transferred, ?_⟩
  rw [Equiv.symm_apply_apply]

private theorem inherited_bottom_same_segment_top
    (inheritedFrozen : ∀ edge : Definition73FixedEdge data.incidence,
      data.incidence.IsBottomEnd edge.val → ∀ port : data.incidence.Port,
        data.incidence.atomKind (data.incidence.portAtom port) = .C →
          data.incidence.lineOfEdge (data.incidence.portEdge port) ≠ data.incidence.lineOfEdge edge.val)
    (originalSameTop : ∀ edge : Definition73FixedEdge data.incidence,
      data.incidence.SameMaximalOvSegment edge.val ((hp).lineEnds.topEndOf
        (data.incidence.lineOfEdge edge.val)).val)
    (selectedC : data.incidence.atomKind (schedule.atomAt last) = .C)
    (edge : Definition73FixedEdge Out)
    (original : Definition73FixedEdge data.incidence) (hb : data.incidence.IsBottomEnd original.val)
    (tag : generalCutFixedEdgeEquiv hp ha S (generalCutOutputFixedEdge data wf S false edge) =
      Sum.inl original) :
    (Out).SameMaximalOvSegment edge.val
      ((outPath).lineEnds.topEndOf ((Out).lineOfEdge edge.val)).val := by
  obtain ⟨top, same, _literalRead⟩ := inherited_bottom_target_top data wf schedule last
    inheritedFrozen originalSameTop selectedC edge original hb tag
  have line := (Out).lineOfEdge_eq_of_sameMaximalOvSegment same
  rw [line, (outPath).lineEnds.topEndOf_lineOfEdge top]
  exact same

private theorem output_fixed_same_segment_top
    (hlast : last.val + 1 = data.incidence.atomCount)
    (inheritedFrozen : ∀ edge : Definition73FixedEdge data.incidence,
      data.incidence.IsBottomEnd edge.val → ∀ port : data.incidence.Port,
        data.incidence.atomKind (data.incidence.portAtom port) = .C →
          data.incidence.lineOfEdge (data.incidence.portEdge port) ≠ data.incidence.lineOfEdge edge.val)
    (originalSameTop : ∀ edge : Definition73FixedEdge data.incidence,
      data.incidence.SameMaximalOvSegment edge.val ((hp).lineEnds.topEndOf
        (data.incidence.lineOfEdge edge.val)).val)
    (selectedC : data.incidence.atomKind (schedule.atomAt last) = .C)
    (edge : Definition73FixedEdge Out) :
    (Out).SameMaximalOvSegment edge.val
      ((outPath).lineEnds.topEndOf ((Out).lineOfEdge edge.val)).val := by
  by_cases top : (Out).IsTopEnd edge.val
  · rw [(outPath).lineEnds.topEndOf_lineOfEdge ⟨edge.val, top⟩]
    exact (Out).sameMaximalOvSegment_refl edge.val
  have bottom : (Out).IsBottomEnd edge.val := by
    have member := ((Out).mem_endEdges edge.val).mpr
      (Or.inr (Or.inl (((Out).mem_fixedEndEdges edge.val).mp edge.property)))
    rw [← (Out).bottomEndEdges_union_topEndEdges outPath] at member
    exact (Finset.mem_union.mp member).resolve_right top
  let r := generalCutOutputRealization data wf S false
  let oldBottom := r.bottomEndEquiv.symm ⟨edge.val, bottom⟩
  have mapped := r.bottomEndEquiv_edge oldBottom
  rw [r.bottomEndEquiv.apply_symm_apply] at mapped
  have decoded : oldBottom.val.val = (r.edgeEquiv.symm edge.val).val := by
    have read := congrArg (fun e => (r.edgeEquiv.symm e).val) mapped
    simpa only [Equiv.symm_apply_apply] using read.symm
  have wholeBottom : (Whole).IsBottomEnd (generalCutOutputFixedEdge data wf S false edge).val := by
    change (Whole).IsBottomEnd (r.edgeEquiv.symm edge.val).val
    exact decoded ▸ oldBottom.val.property
  rcases first_cut_fixed_bottom_inherited_or_internal data wf schedule last hlast
    (generalCutOutputFixedEdge data wf S false edge) wholeBottom with inherited | internal
  · obtain ⟨original, originalBottom, tag⟩ := inherited
    exact inherited_bottom_same_segment_top data wf schedule last inheritedFrozen originalSameTop
      selectedC edge original originalBottom tag
  · obtain ⟨entry, copyRead⟩ := internal
    exact internal_bottom_same_segment_top data wf schedule last edge entry copyRead

/-- EACH literal fixed next-remainder edge reads its true native TOP along
its SAME maximal O segment. The actual ancestor supplies both geometry
inputs; no contact/source-law/readback premise is required. -/
theorem next_remainder_fixed_same_segment_top
    (hlast : last.val + 1 = data.incidence.atomCount)
    (fixedAreTop : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
    (nextSchedule : (generalCutOutputData data wf S false).incidence.Definition73AtomLinearization)
    (nextLast : Fin (generalCutOutputData data wf S false).incidence.atomCount)
    (nextTerminal : nextLast.val + 1 = (generalCutOutputData data wf S false).incidence.atomCount)
    (selectedC : (generalCutOutputData data wf S false).incidence.atomKind
      (nextSchedule.atomAt nextLast) = .C) :
    let source := generalCutOutputData data wf S false
    let sourceWf := generalCutOutputData_wellFormed data wf S false
    let target := generalCutOutputData source sourceWf {nextSchedule.atomAt nextLast} false
    let targetWf := generalCutOutputData_wellFormed source sourceWf {nextSchedule.atomAt nextLast} false
    ∀ edge : Definition73FixedEdge target.incidence,
      target.incidence.SameMaximalOvSegment edge.val
        (targetWf.linePathWellFormed.lineEnds.topEndOf (target.incidence.lineOfEdge edge.val)).val := by
  dsimp only
  exact output_fixed_same_segment_top
    (generalCutOutputData data wf S false) (generalCutOutputData_wellFormed data wf S false)
    nextSchedule nextLast nextTerminal
    (actual_collision_port_avoids_fixed_bottom data wf schedule last hlast fixedAreTop)
    (remainder_fixed_same_segment_top data wf schedule last hlast fixedAreTop) selectedC

/-- The inherited fixed BOTTOM's true target TOP decodes to its literal
source true TOP. This supplies the actual next Other-chart coverage test;
all frozen/MAX inputs are proved by the original actual ancestor. -/
theorem next_inherited_fixed_bottom_top_readback
    (hlast : last.val + 1 = data.incidence.atomCount)
    (fixedAreTop : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
    (nextSchedule : (generalCutOutputData data wf S false).incidence.Definition73AtomLinearization)
    (nextLast : Fin (generalCutOutputData data wf S false).incidence.atomCount)
    (selectedC : (generalCutOutputData data wf S false).incidence.atomKind
      (nextSchedule.atomAt nextLast) = .C) :
    let source := generalCutOutputData data wf S false
    let sourceWf := generalCutOutputData_wellFormed data wf S false
    let target := generalCutOutputData source sourceWf {nextSchedule.atomAt nextLast} false
    let targetWf := generalCutOutputData_wellFormed source sourceWf {nextSchedule.atomAt nextLast} false
    let realization := generalCutOutputRealization source sourceWf {nextSchedule.atomAt nextLast} false
    ∀ (edge : Definition73FixedEdge target.incidence) (original : Definition73FixedEdge source.incidence),
      source.incidence.IsBottomEnd original.val →
      RawIncidence.OvSegment.GeneralCutFixedData.generalCutFixedEdgeEquiv
        sourceWf.linePathWellFormed sourceWf.parentAcyclic {nextSchedule.atomAt nextLast}
        (generalCutOutputFixedEdge source sourceWf {nextSchedule.atomAt nextLast} false edge) = Sum.inl original →
      (realization.topEndEquiv.symm
        (targetWf.linePathWellFormed.lineEnds.topEndOf (target.incidence.lineOfEdge edge.val))).val =
        generalCutTopEndEmbedding sourceWf.linePathWellFormed sourceWf.parentAcyclic
          {nextSchedule.atomAt nextLast}
          (sourceWf.linePathWellFormed.lineEnds.topEndOf (source.incidence.lineOfEdge original.val)) := by
  dsimp only
  intro edge original bottom tag
  let source := generalCutOutputData data wf S false
  let sourceWf := generalCutOutputData_wellFormed data wf S false
  let target := generalCutOutputData source sourceWf {nextSchedule.atomAt nextLast} false
  let targetWf := generalCutOutputData_wellFormed source sourceWf {nextSchedule.atomAt nextLast} false
  obtain ⟨top, same, literalRead⟩ := inherited_bottom_target_top source sourceWf nextSchedule nextLast
    (actual_collision_port_avoids_fixed_bottom data wf schedule last hlast fixedAreTop)
    (remainder_fixed_same_segment_top data wf schedule last hlast fixedAreTop)
    selectedC edge original bottom tag
  have line : target.incidence.lineOfEdge edge.val = target.incidence.lineOfEdge top.val :=
    target.incidence.lineOfEdge_eq_of_sameMaximalOvSegment same
  rw [line, targetWf.linePathWellFormed.lineEnds.topEndOf_lineOfEdge top]
  exact literalRead

end
end Boltzmann.Molecule.Section14NextCutFixedReadbackGeometry
