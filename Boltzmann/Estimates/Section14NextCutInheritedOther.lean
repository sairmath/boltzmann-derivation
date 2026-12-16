module

public import Boltzmann.Estimates.Section14FirstCutComplementLines
public import Boltzmann.Estimates.Section14NextCutAllFixedSource

/-!
# The actual continued Other chart preserves inherited unpinned tops

The previous source excludes ALL fixed native lines, not only fixed TOP
edges. Its unpinned inherited TOP remains outside the next ALL-fixed range:
inherited BOTTOM would contradict its actual original unpinned owner,
internal copies have their distinct own TOP, and a fixed TOP retains its
literal fixed form. This is the forward finite-coordinate fact required
by the original physical14.28/P6.1/Theorem1 complementary-volume comparison.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14NextCutInheritedOther

open Classical Definition812OrderedCut
open RawIncidence.OvSegment AffectedSegmentPorts GeneralCutRaw GeneralCutLinePath
open GeneralCutInheritedEnds GeneralCutStarData GeneralCutArity GeneralCutFixedData
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOrderedCoordinates
open ActualInternalCopyRoute ActualCutCopyStarCoverage Section14FirstCutInternalBottom
open RetainedFixedTopDisintegration TerminalCutTopCoordinates
open TerminalOutputComplementTop TerminalOutputTopVolume TerminalFreeTopInheritance

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization) (last : Fin data.incidence.atomCount)

local notation "selection" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wf selection)
local notation "wholePath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutData_wellFormed data wf selection)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wf selection false)

private theorem inherited_whole_top_unpinned
    (hlast : last.val + 1 = data.incidence.atomCount)
    (original : data.incidence.TopEnd)
    (unfixed : data.incidence.lineOfEdge original.val ∉
      Set.range (fun edge : Definition73FixedEdge data.incidence => data.incidence.lineOfEdge edge.val))
    (edge : Definition73FixedEdge Whole) :
    (Whole).lineOfEdge edge.val ≠
      (Whole).lineOfEdge (generalCutTopEndEmbedding hp ha selection original).val := by
  intro equal
  have ends : (Whole).IsBottomEnd edge.val ∨ (Whole).IsTopEnd edge.val := by
    have member : edge.val ∈ (Whole).endEdges := ((Whole).mem_endEdges edge.val).mpr
      (Or.inr (Or.inl (((Whole).mem_fixedEndEdges edge.val).mp edge.property)))
    rw [← (Whole).bottomEndEdges_union_topEndEdges wholePath] at member
    exact Finset.mem_union.mp member
  have nonfixed : original.val ∉ data.incidence.fixedEndEdges := by
    intro member
    exact unfixed ⟨⟨original.val, member⟩, rfl⟩
  rcases ends with bottom | top
  · rcases first_cut_fixed_bottom_inherited_or_internal data wf schedule last hlast edge bottom with
      inherited | internal
    · obtain ⟨oldFixed, _oldBottom, tag⟩ := inherited
      have decoded := congrArg (generalCutFixedEdgeEquiv hp ha selection).symm tag
      rw [Equiv.symm_apply_apply] at decoded
      have edgeNamed := (congrArg Subtype.val decoded).trans
        (generalCutFixedEdgeEquiv_symm_original_val hp ha selection oldFixed)
      have topNamed : (generalCutTopEndEmbedding hp ha selection original).val =
          generalCutEdgeNaming hp ha selection
            (Sum.inl (generalCutEndUntouched hp selection
              ⟨original.val, ((data.incidence.isTopEnd_iff _).mp original.property).1⟩)) := rfl
      have oldEqual := congrArg (generalCutRaw hp ha selection).toyCutRelineOldLine equal
      change (generalCutRaw hp ha selection).toyCutRelineOldLine
        ((generalCutRaw hp ha selection).toyCutReline.lineOfEdge edge.val) =
          (generalCutRaw hp ha selection).toyCutRelineOldLine
            ((generalCutRaw hp ha selection).toyCutReline.lineOfEdge
              (generalCutTopEndEmbedding hp ha selection original).val) at oldEqual
      rw [RawIncidence.toyCutRelineOldLine_lineOfEdge, RawIncidence.toyCutRelineOldLine_lineOfEdge,
        edgeNamed, topNamed, generalCutRaw_untouched_lineOfEdge,
        generalCutRaw_untouched_lineOfEdge] at oldEqual
      exact unfixed ⟨oldFixed, oldEqual⟩
    · obtain ⟨entry, copyRead⟩ := internal
      have serial := internal_o_pair_in_remainder data wf schedule last entry
      have sameLine := (Whole).lineOfEdge_eq_of_sameMaximalOvSegment
        (internal_free_same_class_copy data wf selection entry.1 entry.2)
      rw [copyRead] at sameLine
      have read := (wholePath).lineEnds.topEndOf_lineOfEdge
        ⟨internalFreeEdge data wf selection entry, serial.2.2.1⟩
      rw [sameLine, equal] at read
      have edgeRead := congrArg (fun top : (Whole).TopEnd => top.val)
        (read.symm.trans ((wholePath).lineEnds.topEndOf_lineOfEdge
          (generalCutTopEndEmbedding hp ha selection original)))
      change generalCutEdgeNaming hp ha selection (Sum.inr _) =
        generalCutEdgeNaming hp ha selection (Sum.inl _) at edgeRead
      have impossible := (generalCutEdgeNaming hp ha selection).injective edgeRead
      cases impossible
  · have read := (wholePath).lineEnds.topEndOf_lineOfEdge ⟨edge.val, top⟩
    rw [equal] at read
    have edgeRead := congrArg (fun top : (Whole).TopEnd => top.val)
      (read.symm.trans ((wholePath).lineEnds.topEndOf_lineOfEdge
        (generalCutTopEndEmbedding hp ha selection original)))
    apply nonfixed
    rw [RawIncidence.mem_fixedEndEdges]
    have form := ((Whole).mem_fixedEndEdges edge.val).mp edge.property
    rw [edgeRead] at form
    exact (generalCutTopEndEmbedding_form hp ha selection original).symm.trans form

private theorem inherited_output_top_unpinned
    (hlast : last.val + 1 = data.incidence.atomCount)
    (original : AllocatedOriginalTop data wf selection false)
    (unfixed : data.incidence.lineOfEdge original.val.val ∉
      Set.range (fun edge : Definition73FixedEdge data.incidence => data.incidence.lineOfEdge edge.val)) :
    (Fixed).lineOfEdge (inheritedOutputTop data wf selection false original).val ∉
      Set.range (fun edge : Definition73FixedEdge Fixed => (Fixed).lineOfEdge edge.val) := by
  rintro ⟨edge, equal⟩
  let r := generalCutOutputRealization data wf selection false
  let top := inheritedOutputTop data wf selection false original
  let retained := r.topEndEquiv.symm top
  have topEdge := r.topEndEquiv_edge retained
  rw [Equiv.apply_symm_apply] at topEdge
  have firstLine := r.lineOfEdge_map (r.edgeEquiv.symm edge.val)
  have secondLine := r.lineOfEdge_map ⟨retained.val.val, by
    exact ((generalCutData data wf selection).mem_edgesInMoleculeComponents_iff _ _).mpr retained.property⟩
  rw [Equiv.apply_symm_apply] at firstLine
  rw [← topEdge] at secondLine
  have wholeLine := congrArg Subtype.val
    (r.lineEquiv.injective (firstLine.symm.trans (equal.trans secondLine)))
  have topRead := inheritedOutputTop_readback data wf selection false original
  change retained.val = generalCutTopEndEmbedding hp ha selection original.val at topRead
  change (Whole).lineOfEdge (generalCutOutputFixedEdge data wf selection false edge).val =
    (Whole).lineOfEdge retained.val.val at wholeLine
  rw [topRead] at wholeLine
  exact inherited_whole_top_unpinned data wf schedule last hlast
    original.val unfixed (generalCutOutputFixedEdge data wf selection false edge) wholeLine

/-- A literal allocated original TOP from the first-R ALL-fixed complement
remains in the next actual native ALL-fixed complement. Its original owner
is used directly; no old-line injection or source-law input is required. -/
theorem next_inherited_other_top_unpinned
    (nextSchedule : (generalCutOutputData data wf selection false).incidence.Definition73AtomLinearization)
    (nextLast : Fin (generalCutOutputData data wf selection false).incidence.atomCount)
    (nextTerminal : nextLast.val + 1 = (generalCutOutputData data wf selection false).incidence.atomCount)
    (original : AllocatedOriginalTop
      (generalCutOutputData data wf selection false)
      (generalCutOutputData_wellFormed data wf selection false) {nextSchedule.atomAt nextLast} false)
    (unfixed : (generalCutOutputData data wf selection false).incidence.lineOfEdge original.val.val ∉
      Set.range (fun edge : Definition73FixedEdge (generalCutOutputData data wf selection false).incidence =>
        (generalCutOutputData data wf selection false).incidence.lineOfEdge edge.val)) :
    let source := generalCutOutputData data wf selection false
    let sourceWf := generalCutOutputData_wellFormed data wf selection false
    let target := generalCutOutputData source sourceWf {nextSchedule.atomAt nextLast} false
    target.incidence.lineOfEdge
      (inheritedOutputTop source sourceWf {nextSchedule.atomAt nextLast} false original).val ∉
        Set.range (fun edge : Definition73FixedEdge target.incidence => target.incidence.lineOfEdge edge.val) := by
  dsimp only
  exact inherited_output_top_unpinned (generalCutOutputData data wf selection false)
    (generalCutOutputData_wellFormed data wf selection false) nextSchedule nextLast nextTerminal original unfixed

end
end Boltzmann.Molecule.Section14NextCutInheritedOther
