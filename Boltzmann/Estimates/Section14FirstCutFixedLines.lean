module

public import Boltzmann.Estimates.Section14FirstCutInternalBottom
public import Boltzmann.Molecule.Definition812GeneralCutOrderedCoordinates
public import Boltzmann.Molecule.ComponentRestrictionDeletedClusters

/-!
# All fixed inputs of the actual first remainder have distinct native lines

The bottom copies created across O chains have free serial top ends in the
same actual remainder. Consequently their lines cannot also carry a fixed
top, and all literal fixed inputs embed injectively in its actual line
carrier. This is the native coordinate prerequisite for the all-fixed
backward source used in the physical 14.28 cut word.

Original fixed tops, every new bottom copy, signed clocks and empty lines
are retained. No arbitrary mixed-source identity or source choice is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14FirstCutFixedLines

open Classical Definition812OrderedCut
open RawIncidence.OvSegment AffectedSegmentPorts GeneralCutRaw GeneralCutLinePath
open GeneralCutAnchors GeneralCutFixedData OriginalPortBridge GeneralCutRegular
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOrderedCoordinates
open ActualInternalCopyRoute Section14FirstCutInternalBottom

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)

local notation "selection" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wf selection)
local notation "wholePath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutData_wellFormed data wf selection)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wf selection false)
local notation "fixedPath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutOutputData_wellFormed data wf selection false)

private theorem internal_line
    (entry : Σ edgeClass : AffectedOriginalClass hp selection,
      InternalUnselected (affectedSelectedIndices hp ha selection edgeClass)) :
    (Whole).lineOfEdge (internalFreeEdge data wf selection entry) =
      (Whole).lineOfEdge (internalFixedCopy data wf selection entry).val := by
  have ports := internal_pair_original_ports data wf selection entry.1 entry.2
  dsimp only [generalCutData] at ports
  have serial := internal_o_pair_in_remainder data wf schedule last entry
  have pair := generalCutIncidence_serialPair_of_original_ports hp ha selection _ _ serial.2.1
  rw [ports.2.1, ports.2.2.1] at pair
  rcases pair with forward | backward
  · exact forward.2.2
  · exact backward.2.2.symm

private theorem fixed_bottom_line_ne_fixed_top
    (hlast : last.val + 1 = data.incidence.atomCount)
    (fixedAreTop : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
    (bottom top : Definition73FixedEdge Whole)
    (hb : (Whole).IsBottomEnd bottom.val) (ht : (Whole).IsTopEnd top.val) :
    (Whole).lineOfEdge bottom.val ≠ (Whole).lineOfEdge top.val := by
  intro equal
  obtain ⟨entry, copyRead⟩ := first_cut_fixed_bottom_internal
    data wf schedule last hlast fixedAreTop bottom hb
  have freeTop := (internal_o_pair_in_remainder data wf schedule last entry).2.2.1
  have line : (Whole).lineOfEdge (internalFreeEdge data wf selection entry) =
      (Whole).lineOfEdge top.val := by
    rw [internal_line data wf schedule last entry, copyRead]
    exact equal
  have firstRead := (wholePath).lineEnds.topEndOf_lineOfEdge
    ⟨internalFreeEdge data wf selection entry, freeTop⟩
  have secondRead := (wholePath).lineEnds.topEndOf_lineOfEdge ⟨top.val, ht⟩
  rw [line] at firstRead
  have edgeRead := congrArg Subtype.val (firstRead.symm.trans secondRead)
  change internalFreeEdge data wf selection entry = top.val at edgeRead
  have freeForm := (internal_pair_original_ports data wf selection entry.1 entry.2).1
  change (Whole).edgeForm (internalFreeEdge data wf selection entry) = .nonemptyEnd .free at freeForm
  rw [edgeRead, ((Whole).mem_fixedEndEdges top.val).mp top.property] at freeForm
  cases freeForm

private theorem whole_fixed_lines_injective
    (hlast : last.val + 1 = data.incidence.atomCount)
    (fixedAreTop : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge) :
    Function.Injective (fun edge : Definition73FixedEdge Whole => (Whole).lineOfEdge edge.val) := by
  intro first second equal
  change (Whole).lineOfEdge first.val = (Whole).lineOfEdge second.val at equal
  have ends (edge : Definition73FixedEdge Whole) :
      (Whole).IsBottomEnd edge.val ∨ (Whole).IsTopEnd edge.val := by
    have member : edge.val ∈ (Whole).endEdges := ((Whole).mem_endEdges edge.val).mpr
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
    · exact False.elim ((fixed_bottom_line_ne_fixed_top data wf schedule last hlast fixedAreTop
        first second firstBottom secondTop) equal)
  · rcases ends second with secondBottom | secondTop
    · exact False.elim ((fixed_bottom_line_ne_fixed_top data wf schedule last hlast fixedAreTop
        second first secondBottom firstTop) equal.symm)
    · apply Subtype.ext
      have read := (wholePath).lineEnds.topEndOf_lineOfEdge ⟨first.val, firstTop⟩
      rw [equal] at read
      exact congrArg (fun edge : (Whole).TopEnd => edge.val)
        (read.symm.trans ((wholePath).lineEnds.topEndOf_lineOfEdge ⟨second.val, secondTop⟩))

/-- Literal ALL-fixed remainder inputs, including the internal bottom
copies, occupy distinct actual native lines. This injection constructs
their simultaneous phase chart; it is not an extra kernel premise. -/
theorem remainder_fixed_lines_injective
    (hlast : last.val + 1 = data.incidence.atomCount)
    (fixedAreTop : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge) :
    Function.Injective (fun edge : Definition73FixedEdge Fixed => (Fixed).lineOfEdge edge.val) := by
  intro first second equal
  let r := generalCutOutputRealization data wf selection false
  have firstLine := r.lineOfEdge_map (r.edgeEquiv.symm first.val)
  have secondLine := r.lineOfEdge_map (r.edgeEquiv.symm second.val)
  rw [r.edgeEquiv.apply_symm_apply] at firstLine secondLine
  have lineRead := congrArg Subtype.val
    (r.lineEquiv.injective (firstLine.symm.trans (equal.trans secondLine)))
  have wholeEqual : generalCutOutputFixedEdge data wf selection false first =
      generalCutOutputFixedEdge data wf selection false second :=
    whole_fixed_lines_injective data wf schedule last hlast fixedAreTop lineRead
  apply Subtype.ext
  apply (generalCutOutputEdgeEquiv data wf selection false).injective
  have edgeRead : (generalCutOutputEdgeEquiv data wf selection false first.val).val =
      (generalCutOutputEdgeEquiv data wf selection false second.val).val :=
    congrArg (fun edge : Definition73FixedEdge Whole => edge.val) wholeEqual
  exact Subtype.ext edgeRead

/-- Every literal fixed remainder input reads its native top coordinate
on genuine contact states: fixed bottoms reach that top through their
actual O serial slot. This supplies the ALL-fixed fiber readback. -/
theorem remainder_fixed_same_segment_top
    (hlast : last.val + 1 = data.incidence.atomCount)
    (fixedAreTop : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
    (edge : Definition73FixedEdge Fixed) :
    (Fixed).SameMaximalOvSegment edge.val
      ((fixedPath).lineEnds.topEndOf ((Fixed).lineOfEdge edge.val)).val := by
  by_cases top : (Fixed).IsTopEnd edge.val
  · rw [(fixedPath).lineEnds.topEndOf_lineOfEdge ⟨edge.val, top⟩]
    exact (Fixed).sameMaximalOvSegment_refl edge.val
  have bottom : (Fixed).IsBottomEnd edge.val := by
    have member : edge.val ∈ (Fixed).endEdges := ((Fixed).mem_endEdges edge.val).mpr
      (Or.inr (Or.inl (((Fixed).mem_fixedEndEdges edge.val).mp edge.property)))
    rw [← (Fixed).bottomEndEdges_union_topEndEdges fixedPath] at member
    exact (Finset.mem_union.mp member).resolve_right top
  let r := generalCutOutputRealization data wf selection false
  let oldBottom := r.bottomEndEquiv.symm ⟨edge.val, bottom⟩
  have mapped := r.bottomEndEquiv_edge oldBottom
  rw [r.bottomEndEquiv.apply_symm_apply] at mapped
  have decoded : oldBottom.val.val = (r.edgeEquiv.symm edge.val).val := by
    have read := congrArg (fun e => (r.edgeEquiv.symm e).val) mapped
    simpa only [Equiv.symm_apply_apply] using read.symm
  have wholeBottom : (Whole).IsBottomEnd
      (generalCutOutputFixedEdge data wf selection false edge).val := by
    change (Whole).IsBottomEnd (r.edgeEquiv.symm edge.val).val
    exact decoded ▸ oldBottom.val.property
  obtain ⟨entry, copyRead⟩ := first_cut_fixed_bottom_internal
    data wf schedule last hlast fixedAreTop
    (generalCutOutputFixedEdge data wf selection false edge) wholeBottom
  have pair := internal_o_pair_in_remainder data wf schedule last entry
  have ports := internal_pair_original_ports data wf selection entry.1 entry.2
  dsimp only [generalCutData] at ports
  have serial := generalCutIncidence_serialPair_of_original_ports hp ha selection _ _ pair.2.1
  rw [ports.2.1, ports.2.2.1] at serial
  have same : (Whole).SameMaximalOvSegment
      (r.edgeEquiv.symm edge.val).val (internalFreeEdge data wf selection entry) := by
    change (Whole).SameMaximalOvSegment
      (generalCutOutputFixedEdge data wf selection false edge).val _
    rw [← copyRead]
    rcases serial with forward | backward
    · exact (Whole).sameMaximalOvSegment_symm
        ((Whole).sameMaximalOvSegment_of_serialAt_oAtom pair.1 forward)
    · exact (Whole).sameMaximalOvSegment_of_serialAt_oAtom pair.1 backward
  have freeMem := (generalCutOutput_edge_mem_iff data wf selection false
    (internalFreeEdge data wf selection entry)).mpr (decide_eq_false pair.2.2.2.1)
  let other : ComponentRestrictionEdge (generalCutData data wf selection)
      (generalCutOutputComponents data wf selection false) :=
    ⟨internalFreeEdge data wf selection entry, freeMem⟩
  let otherTop : ComponentRestrictionTopEnd (generalCutData data wf selection)
      (generalCutOutputComponents data wf selection false) :=
    ⟨⟨internalFreeEdge data wf selection entry, pair.2.2.1⟩,
      ((generalCutData data wf selection).mem_edgesInMoleculeComponents_iff _ _).mp freeMem⟩
  have otherIsTop : (Fixed).IsTopEnd (r.edgeEquiv other) := by
    have read : (r.topEndEquiv otherTop).val = r.edgeEquiv other := r.topEndEquiv_edge otherTop
    rw [← read]
    exact (r.topEndEquiv otherTop).property
  have transferred := r.sameMaximalOvSegment_map (r.edgeEquiv.symm edge.val).property freeMem same
  change (Fixed).SameMaximalOvSegment
    (r.edgeEquiv (r.edgeEquiv.symm edge.val)) (r.edgeEquiv other) at transferred
  rw [r.edgeEquiv.apply_symm_apply] at transferred
  have line := (Fixed).lineOfEdge_eq_of_sameMaximalOvSegment transferred
  rw [line, (fixedPath).lineEnds.topEndOf_lineOfEdge ⟨r.edgeEquiv other, otherIsTop⟩]
  exact transferred

end
end Boltzmann.Molecule.Section14FirstCutFixedLines
