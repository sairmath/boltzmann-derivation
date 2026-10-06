module

public import Boltzmann.Estimates.Section14FirstCutFixedLines
public import Boltzmann.Molecule.ActualCutCopyStarCoverage
public import Boltzmann.Molecule.Definition814TerminalOutputTopVolume

/-!
# Literal complementary lines of the actual first mixed remainder

The source pins ALL fixed edges, including new bottoms. Its unpinned
lines are exactly the original nonfixed tops allocated to this remainder.
New internal free tops have their own fixed bottom on the SAME line and
therefore supply no extra independent phase. The actual free output's
complement is also inherited. Empty original lines remain in its free side.
These exact maps feed the native volume chart for the original 14.28 cut.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14FirstCutComplementLines

open Classical Definition812OrderedCut
open RawIncidence.OvSegment AffectedSegmentPorts GeneralCutRaw GeneralCutLinePath
open GeneralCutInheritedEnds GeneralCutStarData GeneralCutArity
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOrderedCoordinates
open ActualInternalCopyRoute ActualCutCopyStarCoverage Section14FirstCutInternalBottom
open RetainedFixedTopDisintegration TerminalCutTopCoordinates
open TerminalOutputComplementTop TerminalOutputTopVolume TerminalFreeTopInheritance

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
local notation "freePath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutOutputData_wellFormed data wf selection true)

/-- The EXACT complement of all fixed-line coordinates in the actual source. -/
abbrev OtherLine := {line : (Fixed).Line //
  line ∉ Set.range (fun edge : Definition73FixedEdge Fixed => (Fixed).lineOfEdge edge.val)}

private theorem inherited_whole_top_unpinned
    (hlast : last.val + 1 = data.incidence.atomCount)
    (fixedAreTop : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
    (original : data.incidence.TopEnd) (nonfixed : original.val ∉ data.incidence.fixedEndEdges)
    (edge : Definition73FixedEdge Whole) :
    (Whole).lineOfEdge edge.val ≠
      (Whole).lineOfEdge (generalCutTopEndEmbedding hp ha selection original).val := by
  intro equal
  have ends : (Whole).IsBottomEnd edge.val ∨ (Whole).IsTopEnd edge.val := by
    have member : edge.val ∈ (Whole).endEdges := ((Whole).mem_endEdges edge.val).mpr
      (Or.inr (Or.inl (((Whole).mem_fixedEndEdges edge.val).mp edge.property)))
    rw [← (Whole).bottomEndEdges_union_topEndEdges wholePath] at member
    exact Finset.mem_union.mp member
  rcases ends with bottom | top
  · obtain ⟨entry, copyRead⟩ := first_cut_fixed_bottom_internal
      data wf schedule last hlast fixedAreTop edge bottom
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
    (fixedAreTop : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
    (original : AllocatedOriginalTop data wf selection false)
    (nonfixed : original.val.val ∉ data.incidence.fixedEndEdges) :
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
  exact inherited_whole_top_unpinned data wf schedule last hlast fixedAreTop
    original.val nonfixed (generalCutOutputFixedEdge data wf selection false edge) wholeLine

/-- Actual ALL-fixed-complement tops are inherited original nonfixed tops.
An affected internal free top is excluded by its own retained fixed partner. -/
theorem remainder_other_top_inherited (line : OtherLine data wf schedule last) :
    ∃ original : data.incidence.TopEnd,
      original.val ∉ data.incidence.fixedEndEdges ∧
      ((generalCutOutputRealization data wf selection false).topEndEquiv.symm
        ((fixedPath).lineEnds.topEndOf line.val)).val =
          generalCutTopEndEmbedding hp ha selection original ∧
      decide (GeneralCutEdgeFree data wf selection
        (generalCutTopEndEmbedding hp ha selection original).val) = false := by
  let r := generalCutOutputRealization data wf selection false
  let top := (fixedPath).lineEnds.topEndOf line.val
  let retained := r.topEndEquiv.symm top
  have nonfixed : top.val ∉ (Fixed).fixedEndEdges := by
    intro fixed
    apply line.property
    exact ⟨⟨top.val, fixed⟩, (fixedPath).lineEnds.lineOfEdge_topEndOf line.val⟩
  have nonfree : ¬ GeneralCutEdgeFree data wf selection retained.val.val :=
    of_decide_eq_false ((generalCutOutput_component_mem_iff data wf selection
      false retained.val.val).mp retained.property)
  have formEq : (Fixed).edgeForm top.val = (Whole).edgeForm retained.val.val := by
    calc
      _ = (Fixed).edgeForm (r.topEndEquiv retained).val := by rw [Equiv.apply_symm_apply]
      _ = _ := by rw [r.topEndEquiv_edge]; exact r.edgeForm_map _
  have nonfixedWhole : retained.val.val ∉ (Whole).fixedEndEdges := by
    intro fixed
    apply nonfixed
    rw [RawIncidence.mem_fixedEndEdges, formEq]
    exact ((Whole).mem_fixedEndEdges _).mp fixed
  have wholeInherited : ∃ original : data.incidence.TopEnd,
      original.val ∉ data.incidence.fixedEndEdges ∧
      (generalCutTopEndEmbedding hp ha selection original).val = retained.val.val := by
    have isTop := retained.val.property
    obtain ⟨untouched | ⟨edgeClass, localEdge⟩, named⟩ :=
      (generalCutEdgeNaming hp ha selection).surjective retained.val.val
    · rw [← named] at isTop nonfixedWhole
      have originalTop : data.incidence.IsTopEnd untouched.val := by
        rw [data.incidence.isTopEnd_iff, data.incidence.mem_endEdges]
        change (generalCutRaw hp ha selection).IsTopEnd
          (generalCutEdgeNaming hp ha selection (Sum.inl untouched)) at isTop
        rw [RawIncidence.isTopEnd_iff, RawIncidence.mem_endEdges,
          generalCutRaw_untouched_edgeForm, generalCutRaw_untouched_ports] at isTop
        exact isTop
      have originalNonfixed : untouched.val ∉ data.incidence.fixedEndEdges := by
        intro fixed
        apply nonfixedWhole
        rw [RawIncidence.mem_fixedEndEdges]
        change (generalCutRaw hp ha selection).edgeForm
          (generalCutEdgeNaming hp ha selection (Sum.inl untouched)) = _
        rw [generalCutRaw_untouched_edgeForm]
        exact (data.incidence.mem_fixedEndEdges untouched.val).mp fixed
      exact ⟨⟨untouched.val, originalTop⟩, originalNonfixed, named⟩
    · have localNonfixed : generalCutCarrierEdgeForm hp ha selection
          (Sum.inr ⟨edgeClass, localEdge⟩) ≠ .nonemptyEnd .fixed := by
        intro fixed
        apply nonfixedWhole
        rw [RawIncidence.mem_fixedEndEdges, ← named]
        exact (generalCutRaw_edgeForm_named hp ha selection _).trans fixed
      have localNonfree : ¬ GeneralCutEdgeFree data wf selection
          (generalCutEdgeNaming hp ha selection (Sum.inr ⟨edgeClass, localEdge⟩)) := by
        simpa only [named] using nonfree
      obtain ⟨internal, localRead⟩ := nonfixed_not_free_is_internal data wf selection
        edgeClass ⟨localEdge, localNonfixed⟩ localNonfree
      let entry : Σ edgeClass : AffectedOriginalClass hp selection,
          InternalUnselected (GeneralCutAnchors.affectedSelectedIndices hp ha selection edgeClass) :=
        ⟨edgeClass, internal⟩
      have topRead : internalFreeEdge data wf selection entry = retained.val.val := by
        change generalCutEdgeNaming hp ha selection
          (Sum.inr ⟨edgeClass, Sum.inl (Sum.inr (Sum.inr internal))⟩) = _
        rw [← localRead]
        exact named
      have pair := internal_o_pair_in_remainder data wf schedule last entry
      have copyMem := (generalCutOutput_edge_mem_iff data wf selection false
        (internalFixedCopy data wf selection entry).val).mpr (decide_eq_false pair.2.2.2.2)
      let copy : ComponentRestrictionEdge (generalCutData data wf selection)
          (generalCutOutputComponents data wf selection false) :=
        ⟨(internalFixedCopy data wf selection entry).val, copyMem⟩
      have fixedCopy : r.edgeEquiv copy ∈ (Fixed).fixedEndEdges := by
        rw [RawIncidence.mem_fixedEndEdges, r.edgeForm_map]
        exact ((Whole).mem_fixedEndEdges _).mp (internalFixedCopy data wf selection entry).property
      have retainedMem : retained.val.val ∈
          (generalCutData data wf selection).edgesInMoleculeComponents
            (generalCutOutputComponents data wf selection false) :=
        ((generalCutData data wf selection).mem_edgesInMoleculeComponents_iff _ _).mpr retained.property
      have same := (Whole).sameMaximalOvSegment_symm
        (internal_free_same_class_copy data wf selection edgeClass internal)
      rw [topRead] at same
      have mapped := r.sameMaximalOvSegment_map copyMem retainedMem same
      have topEdge := r.topEndEquiv_edge retained
      rw [Equiv.apply_symm_apply] at topEdge
      change (Fixed).SameMaximalOvSegment (r.edgeEquiv copy)
        (r.edgeEquiv ⟨retained.val.val, retainedMem⟩) at mapped
      rw [← topEdge] at mapped
      apply False.elim
      apply line.property
      refine ⟨⟨r.edgeEquiv copy, fixedCopy⟩, ?_⟩
      exact ((Fixed).lineOfEdge_eq_of_sameMaximalOvSegment mapped).trans
        ((fixedPath).lineEnds.lineOfEdge_topEndOf line.val)
  obtain ⟨original, originalNonfixed, sameEdge⟩ := wholeInherited
  refine ⟨original, originalNonfixed, Subtype.ext sameEdge.symm, ?_⟩
  exact decide_eq_false (by simpa only [sameEdge] using nonfree)

/-- Forward identity uses the SAME inherited original top, not cardinality. -/
def inheritedOtherLine
    (hlast : last.val + 1 = data.incidence.atomCount)
    (fixedAreTop : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge) :
    AllocatedOriginalComplementTop data wf selection false ↪ OtherLine data wf schedule last where
  toFun line := ⟨(inheritedOutputComplementLine data wf selection false line).val,
    inherited_output_top_unpinned data wf schedule last hlast fixedAreTop
      ⟨(hp).lineEnds.topEndOf line.val.val, line.property⟩ line.val.property⟩
  inj' := by
    intro first second same
    apply (inheritedOutputComplementLine data wf selection false).injective
    exact Subtype.ext (congrArg (fun line : OtherLine data wf schedule last => line.val) same)

private theorem inheritedOtherLine_surjective
    (hlast : last.val + 1 = data.incidence.atomCount)
    (fixedAreTop : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge) :
    Function.Surjective (inheritedOtherLine data wf schedule last hlast fixedAreTop) := by
  intro line
  obtain ⟨original, nonfixed, same, allocated⟩ := remainder_other_top_inherited data wf schedule last line
  let originalLine : ComplementTopLine hp := ⟨data.incidence.lineOfEdge original.val, by
    rw [(hp).lineEnds.topEndOf_lineOfEdge original]
    exact nonfixed⟩
  have originalAllocated : decide (OriginalComplementTopFree data wf selection originalLine) = false := by
    change decide (GeneralCutEdgeFree data wf selection
      (generalCutTopEndEmbedding hp ha selection
        ((hp).lineEnds.topEndOf (data.incidence.lineOfEdge original.val))).val) = false
    rw [(hp).lineEnds.topEndOf_lineOfEdge original]
    exact allocated
  let source : AllocatedOriginalComplementTop data wf selection false := ⟨originalLine, originalAllocated⟩
  refine ⟨source, ?_⟩
  apply Subtype.ext
  have sameTop : (fixedPath).lineEnds.topEndOf
      (inheritedOtherLine data wf schedule last hlast fixedAreTop source).val =
        (fixedPath).lineEnds.topEndOf line.val := by
    change (fixedPath).lineEnds.topEndOf
      (inheritedOutputComplementLine data wf selection false source).val = _
    rw [inheritedOutputComplementLine_top]
    apply (generalCutOutputRealization data wf selection false).topEndEquiv.symm.injective
    apply Subtype.ext
    rw [inheritedOutputTop_readback]
    change generalCutTopEndEmbedding hp ha selection
      ((hp).lineEnds.topEndOf (data.incidence.lineOfEdge original.val)) = _
    rw [(hp).lineEnds.topEndOf_lineOfEdge original]
    exact same.symm
  have owners := congrArg (fun top : (Fixed).TopEnd => (Fixed).lineOfEdge top.val) sameTop
  simpa only [RawIncidence.LineEndWellFormed.lineOfEdge_topEndOf] using owners

/-- Complete inherited original block equals the actual ALL-fixed complement. -/
def fixedComplementLineEquiv
    (hlast : last.val + 1 = data.incidence.atomCount)
    (fixedAreTop : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge) :
    FixedOriginalComplementTop data wf selection ≃ OtherLine data wf schedule last :=
  (fixedAllocatedOriginalComplementEquiv data wf selection).trans
    (Equiv.ofBijective (inheritedOtherLine data wf schedule last hlast fixedAreTop)
      ⟨(inheritedOtherLine data wf schedule last hlast fixedAreTop).injective,
        inheritedOtherLine_surjective data wf schedule last hlast fixedAreTop⟩)

private theorem free_inherited_surjective
    (hlast : last.val + 1 = data.incidence.atomCount) :
    Function.Surjective (inheritedOutputComplementLine data wf selection true) := by
  intro line
  let top := (freePath).lineEnds.topEndOf line.val
  obtain ⟨original, same⟩ := freeOutput_top_inherited data wf schedule last hlast top
  let r := generalCutOutputRealization data wf selection true
  have allocated : decide (GeneralCutEdgeFree data wf selection
      (generalCutTopEndEmbedding hp ha selection original).val) = true := by
    have selected := (generalCutOutput_component_mem_iff data wf selection true _).mp
      (r.topEndEquiv.symm top).property
    rw [same] at selected
    exact selected
  have actual : inheritedOutputTop data wf selection true ⟨original, allocated⟩ = top := by
    apply r.topEndEquiv.symm.injective
    apply Subtype.ext
    exact (inheritedOutputTop_readback data wf selection true ⟨original, allocated⟩).trans same.symm
  have nonfixed : original.val ∉ data.incidence.fixedEndEdges := by
    intro fixed
    apply line.property
    rw [RawIncidence.mem_fixedEndEdges]
    change (generalCutOutputData data wf selection true).incidence.edgeForm top.val = _
    rw [← actual, inheritedOutputTop_form]
    exact (data.incidence.mem_fixedEndEdges original.val).mp fixed
  let originalLine : ComplementTopLine hp := ⟨data.incidence.lineOfEdge original.val, by
    rw [(hp).lineEnds.topEndOf_lineOfEdge original]
    exact nonfixed⟩
  have originalAllocated : decide (OriginalComplementTopFree data wf selection originalLine) = true := by
    change decide (GeneralCutEdgeFree data wf selection
      (generalCutTopEndEmbedding hp ha selection
        ((hp).lineEnds.topEndOf (data.incidence.lineOfEdge original.val))).val) = true
    rw [(hp).lineEnds.topEndOf_lineOfEdge original]
    exact allocated
  let source : AllocatedOriginalComplementTop data wf selection true := ⟨originalLine, originalAllocated⟩
  refine ⟨source, ?_⟩
  apply Subtype.ext
  have sameTop : (freePath).lineEnds.topEndOf
      (inheritedOutputComplementLine data wf selection true source).val = top := by
    rw [inheritedOutputComplementLine_top]
    change inheritedOutputTop data wf selection true
      ⟨(hp).lineEnds.topEndOf (data.incidence.lineOfEdge original.val), _⟩ = top
    simpa only [RawIncidence.LineEndWellFormed.topEndOf_lineOfEdge] using actual
  have owners := congrArg (fun top :
    (generalCutOutputData data wf selection true).incidence.TopEnd =>
      (generalCutOutputData data wf selection true).incidence.lineOfEdge top.val) sameTop
  simpa only [top, RawIncidence.LineEndWellFormed.lineOfEdge_topEndOf] using owners

/-- The true free output's complement needs only the actual terminal order. -/
def freeComplementLineEquiv (hlast : last.val + 1 = data.incidence.atomCount) :
    FreeOriginalComplementTop data wf selection ≃ ComplementTopLine freePath :=
  (freeAllocatedOriginalComplementEquiv data wf selection).trans
    (Equiv.ofBijective (inheritedOutputComplementLine data wf selection true)
      ⟨(inheritedOutputComplementLine data wf selection true).injective,
        free_inherited_surjective data wf schedule last hlast⟩)

end
end Boltzmann.Molecule.Section14FirstCutComplementLines
