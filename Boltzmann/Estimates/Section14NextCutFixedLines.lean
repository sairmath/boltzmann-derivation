module

public import Boltzmann.Estimates.Section14FirstCutFixedLines
public import Boltzmann.Estimates.Section14FirstCutFrozenLines

/-!
# ALL-fixed line injection in the actual continued remainder

The next actual cut retains the first remainder's frozen BOTTOM fragments.
They cannot collide with an inherited fixed TOP, by the first remainder's
proved fixed-line injection. Nor can they collide with any new fixed copy:
that copy's affected original class contains the selected C port, which
avoids the frozen BOTTOM. Internal O copies retain their own free TOP.
This is the next native ALL-fixed chart's necessary finite prerequisite
for the continued physical14.28/P6.1/Theorem1 source.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14NextCutFixedLines

open Classical Definition812OrderedCut
open RawIncidence.OvSegment AffectedSegmentPorts GeneralCutRaw GeneralCutLinePath
open GeneralCutAnchors GeneralCutFixedData GeneralCutInheritedEnds GeneralCutRegular
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOrderedCoordinates
open ActualInternalCopyRoute Section14FirstCutInternalBottom Section14FirstCutFixedLines
open Section14FirstCutFrozenLines

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization) (last : Fin data.incidence.atomCount)

local notation "S" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wf S)
local notation "wholePath" => MoleculeData.WellFormed.linePathWellFormed (generalCutData_wellFormed data wf S)
local notation "Out" => MoleculeData.incidence (generalCutOutputData data wf S false)

private theorem internal_bottom_line_ne_fixed_top
    (entry : Σ edgeClass : AffectedOriginalClass hp S,
      InternalUnselected (affectedSelectedIndices hp ha S edgeClass))
    (bottom top : Definition73FixedEdge Whole)
    (copyRead : internalFixedCopy data wf S entry = bottom) (ht : (Whole).IsTopEnd top.val) :
    (Whole).lineOfEdge bottom.val ≠ (Whole).lineOfEdge top.val := by
  intro equal
  have pair := internal_o_pair_in_remainder data wf schedule last entry
  have ports := internal_pair_original_ports data wf S entry.1 entry.2
  dsimp only [generalCutData] at ports
  have serial := generalCutIncidence_serialPair_of_original_ports hp ha S _ _ pair.2.1
  rw [ports.2.1, ports.2.2.1] at serial
  have sameLine : (Whole).lineOfEdge (internalFreeEdge data wf S entry) =
      (Whole).lineOfEdge (internalFixedCopy data wf S entry).val := by
    rcases serial with forward | backward
    · exact forward.2.2
    · exact backward.2.2.symm
  rw [copyRead] at sameLine
  have line : (Whole).lineOfEdge (internalFreeEdge data wf S entry) = (Whole).lineOfEdge top.val :=
    sameLine.trans equal
  have firstRead := (wholePath).lineEnds.topEndOf_lineOfEdge
    ⟨internalFreeEdge data wf S entry, pair.2.2.1⟩
  have secondRead := (wholePath).lineEnds.topEndOf_lineOfEdge ⟨top.val, ht⟩
  rw [line] at firstRead
  have edgeRead := congrArg Subtype.val (firstRead.symm.trans secondRead)
  change internalFreeEdge data wf S entry = top.val at edgeRead
  have freeForm := (internal_pair_original_ports data wf S entry.1 entry.2).1
  change (Whole).edgeForm (internalFreeEdge data wf S entry) = .nonemptyEnd .free at freeForm
  rw [edgeRead, ((Whole).mem_fixedEndEdges top.val).mp top.property] at freeForm
  cases freeForm

private theorem inherited_bottom_line_ne_fixed_top
    (originalInjective : Function.Injective
      (fun edge : Definition73FixedEdge data.incidence => data.incidence.lineOfEdge edge.val))
    (inheritedFrozen : ∀ edge : Definition73FixedEdge data.incidence,
      data.incidence.IsBottomEnd edge.val → ∀ port : data.incidence.Port,
        data.incidence.atomKind (data.incidence.portAtom port) = .C →
          data.incidence.lineOfEdge (data.incidence.portEdge port) ≠ data.incidence.lineOfEdge edge.val)
    (selectedC : data.incidence.atomKind (schedule.atomAt last) = .C)
    (original : Definition73FixedEdge data.incidence) (hb : data.incidence.IsBottomEnd original.val)
    (bottom top : Definition73FixedEdge Whole)
    (tag : generalCutFixedEdgeEquiv hp ha S bottom = Sum.inl original)
    (ht : (Whole).IsTopEnd top.val) :
    (Whole).lineOfEdge bottom.val ≠ (Whole).lineOfEdge top.val := by
  intro equal
  have decoded := congrArg (generalCutFixedEdgeEquiv hp ha S).symm tag
  rw [Equiv.symm_apply_apply] at decoded
  have bottomNamed := (congrArg Subtype.val decoded).trans
    (generalCutFixedEdgeEquiv_symm_original_val hp ha S original)
  have oldEqual := congrArg (generalCutRaw hp ha S).toyCutRelineOldLine equal
  change (generalCutRaw hp ha S).toyCutRelineOldLine
    ((generalCutRaw hp ha S).toyCutReline.lineOfEdge bottom.val) =
      (generalCutRaw hp ha S).toyCutRelineOldLine
        ((generalCutRaw hp ha S).toyCutReline.lineOfEdge top.val) at oldEqual
  rw [RawIncidence.toyCutRelineOldLine_lineOfEdge, RawIncidence.toyCutRelineOldLine_lineOfEdge,
    bottomNamed, generalCutRaw_untouched_lineOfEdge] at oldEqual
  let blocks := generalCutFixedEdgeEquiv hp ha S
  obtain ⟨block, rfl⟩ := blocks.symm.surjective top
  rcases block with oldTop | ⟨edgeClass, copy⟩
  · have topNamed := generalCutFixedEdgeEquiv_symm_original_val hp ha S oldTop
    rw [topNamed, generalCutRaw_untouched_lineOfEdge] at oldEqual
    have same := originalInjective oldEqual
    let oldEnd : ↥data.incidence.endEdges := ⟨oldTop.val,
      (data.incidence.mem_endEdges _).mpr (Or.inr (Or.inl
        ((data.incidence.mem_fixedEndEdges _).mp oldTop.property)))⟩
    have topRetained : (blocks.symm (Sum.inl oldTop)).val = generalCutRetainedEnd hp ha S oldEnd := by
      rw [topNamed]
      rfl
    rw [topRetained] at ht
    have originalTop := (generalCutRetainedEnd_isEndOnSide_iff hp ha S oldEnd .top).mp ht
    change data.incidence.IsTopEnd oldTop.val at originalTop
    rw [← same] at originalTop
    exact data.incidence.not_isBottomEnd_and_isTopEnd_of_ne_emptyEnd (hp).nonemptyEndArity
      (by rw [(data.incidence.mem_fixedEndEdges _).mp original.property]; simp) ⟨hb, originalTop⟩
  · have topNamed := generalCutFixedEdgeEquiv_symm_new_val hp ha S edgeClass copy
    rw [topNamed, generalCutRaw_lineOfEdge_named] at oldEqual
    change data.incidence.lineOfEdge original.val =
      data.incidence.lineOfEdge (canonicalOriginalSegment hp edgeClass.val).firstEdge at oldEqual
    obtain ⟨atom, incident, chosen⟩ := edgeClass.property.1
    have atLast : atom = schedule.atomAt last := Finset.mem_singleton.mp chosen
    obtain ⟨port, atAtom, sameSegment⟩ := (data.incidence.mem_segmentAtoms _ atom).mp incident
    have portKind : data.incidence.atomKind (data.incidence.portAtom port) = .C := by
      rw [atAtom, atLast]
      exact selectedC
    have owner := data.incidence.lineOfEdge_eq_of_sameMaximalOvSegment sameSegment
    exact inheritedFrozen original hb port portKind (owner.symm.trans oldEqual.symm)

private theorem whole_fixed_lines_injective
    (hlast : last.val + 1 = data.incidence.atomCount)
    (originalInjective : Function.Injective
      (fun edge : Definition73FixedEdge data.incidence => data.incidence.lineOfEdge edge.val))
    (inheritedFrozen : ∀ edge : Definition73FixedEdge data.incidence,
      data.incidence.IsBottomEnd edge.val → ∀ port : data.incidence.Port,
        data.incidence.atomKind (data.incidence.portAtom port) = .C →
          data.incidence.lineOfEdge (data.incidence.portEdge port) ≠ data.incidence.lineOfEdge edge.val)
    (selectedC : data.incidence.atomKind (schedule.atomAt last) = .C) :
    Function.Injective (fun edge : Definition73FixedEdge Whole => (Whole).lineOfEdge edge.val) := by
  have bottomOffTop (bottom top : Definition73FixedEdge Whole)
      (hb : (Whole).IsBottomEnd bottom.val) (ht : (Whole).IsTopEnd top.val) :
      (Whole).lineOfEdge bottom.val ≠ (Whole).lineOfEdge top.val := by
    rcases first_cut_fixed_bottom_inherited_or_internal data wf schedule last hlast bottom hb with
      inherited | internal
    · obtain ⟨original, originalBottom, tag⟩ := inherited
      exact inherited_bottom_line_ne_fixed_top data wf schedule last originalInjective inheritedFrozen
        selectedC original originalBottom bottom top tag ht
    · obtain ⟨entry, copyRead⟩ := internal
      exact internal_bottom_line_ne_fixed_top data wf schedule last entry bottom top copyRead ht
  intro first second equal
  change (Whole).lineOfEdge first.val = (Whole).lineOfEdge second.val at equal
  have ends (edge : Definition73FixedEdge Whole) :
      (Whole).IsBottomEnd edge.val ∨ (Whole).IsTopEnd edge.val := by
    have member := ((Whole).mem_endEdges edge.val).mpr
      (Or.inr (Or.inl (((Whole).mem_fixedEndEdges edge.val).mp edge.property)))
    rw [← (Whole).bottomEndEdges_union_topEndEdges wholePath] at member
    exact Finset.mem_union.mp member
  rcases ends first with firstBottom | firstTop
  · rcases ends second with secondBottom | secondTop
    · apply Subtype.ext
      have read := (wholePath).lineEnds.bottomEndOf_lineOfEdge ⟨first.val, firstBottom⟩
      rw [equal] at read
      exact congrArg (fun edge : (Whole).BottomEnd => edge.val)
        (read.symm.trans ((wholePath).lineEnds.bottomEndOf_lineOfEdge ⟨second.val, secondBottom⟩))
    · exact False.elim (bottomOffTop first second firstBottom secondTop equal)
  · rcases ends second with secondBottom | secondTop
    · exact False.elim (bottomOffTop second first secondBottom firstTop equal.symm)
    · apply Subtype.ext
      have read := (wholePath).lineEnds.topEndOf_lineOfEdge ⟨first.val, firstTop⟩
      rw [equal] at read
      exact congrArg (fun edge : (Whole).TopEnd => edge.val)
        (read.symm.trans ((wholePath).lineEnds.topEndOf_lineOfEdge ⟨second.val, secondTop⟩))

private theorem output_fixed_lines_injective
    (hlast : last.val + 1 = data.incidence.atomCount)
    (originalInjective : Function.Injective
      (fun edge : Definition73FixedEdge data.incidence => data.incidence.lineOfEdge edge.val))
    (inheritedFrozen : ∀ edge : Definition73FixedEdge data.incidence,
      data.incidence.IsBottomEnd edge.val → ∀ port : data.incidence.Port,
        data.incidence.atomKind (data.incidence.portAtom port) = .C →
          data.incidence.lineOfEdge (data.incidence.portEdge port) ≠ data.incidence.lineOfEdge edge.val)
    (selectedC : data.incidence.atomKind (schedule.atomAt last) = .C) :
    Function.Injective (fun edge : Definition73FixedEdge Out => (Out).lineOfEdge edge.val) := by
  intro first second equal
  let r := generalCutOutputRealization data wf S false
  have firstLine := r.lineOfEdge_map (r.edgeEquiv.symm first.val)
  have secondLine := r.lineOfEdge_map (r.edgeEquiv.symm second.val)
  rw [r.edgeEquiv.apply_symm_apply] at firstLine secondLine
  have wholeLine := congrArg Subtype.val
    (r.lineEquiv.injective (firstLine.symm.trans (equal.trans secondLine)))
  have wholeEqual : generalCutOutputFixedEdge data wf S false first =
      generalCutOutputFixedEdge data wf S false second :=
    whole_fixed_lines_injective data wf schedule last hlast originalInjective inheritedFrozen selectedC wholeLine
  apply Subtype.ext
  apply (generalCutOutputEdgeEquiv data wf S false).injective
  exact Subtype.ext (congrArg (fun edge : Definition73FixedEdge Whole => edge.val) wholeEqual)

/-- ALL literal fixed edges of the actual next remainder occupy distinct
native lines. Both inherited-line premises are proved in its actual first
ancestor; no injection or frozen-line assumption is supplied by the caller. -/
theorem next_remainder_fixed_lines_injective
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
    Function.Injective (fun edge : Definition73FixedEdge target.incidence =>
      target.incidence.lineOfEdge edge.val) := by
  dsimp only
  exact output_fixed_lines_injective
    (generalCutOutputData data wf S false) (generalCutOutputData_wellFormed data wf S false)
    nextSchedule nextLast nextTerminal
    (remainder_fixed_lines_injective data wf schedule last hlast fixedAreTop)
    (actual_collision_port_avoids_fixed_bottom data wf schedule last hlast fixedAreTop) selectedC

end
end Boltzmann.Molecule.Section14NextCutFixedLines
