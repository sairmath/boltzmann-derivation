module

public import Boltzmann.Estimates.Section14FirstCutComplementVolume
public import Boltzmann.Estimates.Section14FirstCutInitialPins
public import Boltzmann.Molecule.Definition814TerminalFixedTopSpectator

/-!
# Actual first-cut native inputs from the original root chart

The standard copied tuple reads each true fixed bottom pointwise. Its
live remainder input is therefore the literal original old-line reader.
On the actual original native top chart and reconstructed free step, all
fixed coordinates and the SAME complementary volume coordinates agree.
These are the finite coordinate inputs needed to assemble the physical
14.28/P6.1/Theorem1 source in its already constructed all-fixed kernel.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14FirstCutNativeInputs

open Classical MeasureTheory
open RawIncidence.OvSegment AffectedSegmentPorts GeneralCutRaw GeneralCutInheritedEnds GeneralCutFixedData
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOutputCarriers
open MoleculeData.GeneralCutAnchorFree
open RetainedFixedTopDisintegration TerminalCutTopCoordinates TerminalOutputComplementTop
open TerminalOutputTopVolume
open TerminalFixedLineEmbedding TerminalFreeLineEmbedding TerminalFixedLine TerminalFixedTopSpectator
open TerminalFreeBackwardKernel TerminalFreeStepBottomReadback
open BackwardSpectatorReconstruction
open Section14FirstCutHistoryCoordinates Section14FirstCutCollisionLive
open Section14FirstCutInitialPins Section14FirstCutComplementLines Section14FirstCutComplementVolume

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)

local notation "selection" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wf selection false)
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wf selection true)
local notation "fixedPath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutOutputData_wellFormed data wf selection false)

variable {d : ℕ}

private theorem inherited_bottom_projection
    (bottom : (Fixed).BottomEnd) (original : data.incidence.BottomEnd)
    (inherited : ((generalCutOutputRealization data wf selection false).bottomEndEquiv.symm bottom).val =
      generalCutBottomEndEmbedding hp ha selection original) :
    outputOldLine data wf selection false ((Fixed).lineOfEdge bottom.val) =
      data.incidence.lineOfEdge original.val := by
  let r := generalCutOutputRealization data wf selection false
  have edgeDecode : (r.edgeEquiv.symm bottom.val).val = (r.bottomEndEquiv.symm bottom).val.val := by
    have mapped := r.bottomEndEquiv_edge (r.bottomEndEquiv.symm bottom)
    rw [Equiv.apply_symm_apply] at mapped
    rw [mapped, Equiv.symm_apply_apply]
  rw [outputOldLine_lineOfEdge]
  change (generalCutRaw hp ha selection).lineOfEdge (r.edgeEquiv.symm bottom.val).val = _
  rw [edgeDecode, inherited]
  exact generalCutRaw_untouched_lineOfEdge hp ha selection
    (generalCutEndUntouched hp selection
      ⟨original.val, ((data.incidence.isBottomEnd_iff original.val).mp original.property).1⟩)

private theorem live_read_of_pin
    (fixed : Definition73FixedPhaseConfiguration d (Fixed))
    (live : Definition73LinePhaseConfiguration d data.incidence) (line : (Fixed).Line)
    (pin : ∀ member : ((fixedPath).lineEnds.bottomEndOf line).val ∈ (Fixed).fixedEndEdges,
      fixed ⟨((fixedPath).lineEnds.bottomEndOf line).val, member⟩ =
        live (outputOldLine data wf selection false line)) :
    firstCutLive data wf schedule last fixed live line =
      live (outputOldLine data wf selection false line) := by
  by_cases member : ((fixedPath).lineEnds.bottomEndOf line).val ∈ (Fixed).fixedEndEdges
  · simp only [firstCutLive, firstCutBottomReader, dite_eq_left member]
    exact pin member
  · obtain ⟨original, _, inherited⟩ := nonfixed_remainder_bottom_inherited
      data wf schedule last ((fixedPath).lineEnds.bottomEndOf line) member
    let history : Definition73GrowingHistoryPrefix d data.incidence 0 :=
      ((fun bottom => live (data.incidence.lineOfEdge bottom.val)), fun index => Fin.elim0 index)
    have read := first_cut_history_inherited_bottom_readback data wf schedule last 0 fixed history
      ((fixedPath).lineEnds.bottomEndOf line) member original inherited
    change firstCutLive data wf schedule last fixed live line = live (data.incidence.lineOfEdge original.val) at read
    have owner := inherited_bottom_projection data wf schedule last
      ((fixedPath).lineEnds.bottomEndOf line) original inherited
    rw [(fixedPath).lineEnds.lineOfEdge_bottomEndOf] at owner
    exact read.trans (congrArg live owner.symm)


variable (hlast : last.val + 1 = data.incidence.atomCount)

private theorem free_anchor_owner
    (edgeClass : AffectedOriginalClass hp selection) :
    terminalFreeLineEmbedding data wf schedule last hlast
      ((Free).lineOfEdge (generalCutAnchorFreeStar data wf selection edgeClass).val) =
        data.incidence.lineOfEdge (canonicalOriginalSegment hp edgeClass.val).firstEdge := by
  change outputOldLine data wf selection true _ = _
  rw [outputOldLine_lineOfEdge]
  have decoded : ((generalCutOutputRealization data wf selection true).edgeEquiv.symm
      (generalCutAnchorFreeStar data wf selection edgeClass).val).val =
        (generalCutAnchorWholeStar data wf selection edgeClass).val := by
    have named := congrArg Subtype.val (generalCutAnchorFreeStar_whole data wf selection edgeClass)
    rw [generalCutOutputStarSumEquiv_inl_val, generalCutOutputEdgeEquiv_val] at named
    exact named
  change (generalCutRaw hp ha selection).lineOfEdge _ = _
  rw [decoded, generalCutAnchorWholeStar_val, generalCutRaw_lineOfEdge_named]
  rfl


/-- EVERY actual remainder line at the standard tuple reads the SAME
original postselected-step owner; no source or contact premise. -/
theorem first_cut_standard_live_projection
    (fixedAreTop : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (top : Definition73LinePhaseConfiguration d data.incidence)
    (step : ℝ × Definition73LinePhaseConfiguration d data.incidence) :
    firstCutLive data wf schedule last
      (firstCutStandardFixed data wf schedule last hlast presentations originalFixed top step) step.2 =
      fun line => step.2 (outputOldLine data wf selection false line) := by
  funext line
  apply live_read_of_pin data wf schedule last
  intro member
  have pin := first_cut_standard_fixed_bottom_pin data wf schedule last hlast fixedAreTop
    presentations originalFixed top step
    ⟨((fixedPath).lineEnds.bottomEndOf line).val, member⟩ ((fixedPath).lineEnds.bottomEndOf line).property
  simpa only [RawIncidence.LineEndWellFormed.lineOfEdge_bottomEndOf] using pin

private theorem inherited_fixed_owner
    (edge : Definition73FixedEdge Fixed) (original : Definition73FixedEdge data.incidence)
    (tag : generalCutFixedEdgeEquiv hp ha selection
      (generalCutOutputFixedEdge data wf selection false edge) = Sum.inl original) :
    outputOldLine data wf selection false ((Fixed).lineOfEdge edge.val) =
      data.incidence.lineOfEdge original.val := by
  have encoded := congrArg (generalCutFixedEdgeEquiv hp ha selection).symm tag
  rw [Equiv.symm_apply_apply] at encoded
  have value := congrArg Subtype.val encoded
  rw [generalCutFixedEdgeEquiv_symm_original_val] at value
  rw [outputOldLine_lineOfEdge]
  change (generalCutRaw hp ha selection).lineOfEdge
    (generalCutOutputFixedEdge data wf selection false edge).val = _
  rw [value]
  exact generalCutRaw_untouched_lineOfEdge hp ha selection
    (originalFixedUntouched hp selection original)

private theorem new_fixed_owner
    (edge : Definition73FixedEdge Fixed) (edgeClass : AffectedOriginalClass hp selection)
    (copy : AffectedFixedCopy hp ha selection edgeClass)
    (tag : generalCutFixedEdgeEquiv hp ha selection
      (generalCutOutputFixedEdge data wf selection false edge) = Sum.inr ⟨edgeClass, copy⟩) :
    outputOldLine data wf selection false ((Fixed).lineOfEdge edge.val) =
      data.incidence.lineOfEdge (canonicalOriginalSegment hp edgeClass.val).firstEdge := by
  have encoded := congrArg (generalCutFixedEdgeEquiv hp ha selection).symm tag
  rw [Equiv.symm_apply_apply] at encoded
  have value := congrArg Subtype.val encoded
  rw [generalCutFixedEdgeEquiv_symm_new_val] at value
  rw [outputOldLine_lineOfEdge]
  change (generalCutRaw hp ha selection).lineOfEdge
    (generalCutOutputFixedEdge data wf selection false edge).val = _
  rw [value, generalCutRaw_lineOfEdge_named]
  rfl

private theorem topSplit_symm_fixed {M : RawIncidence}
    (path : M.LinePathWellFormed) (fixed : FixedTopPhase d M)
    (other : ComplementTopPhase d path) (edge : FixedTopEdge M) :
    (topSplit path).symm (fixed, other) (M.lineOfEdge edge.val.val) = fixed edge := by
  have inverse := (topSplit (d := d) path).apply_symm_apply (fixed, other)
  rw [topSplit_apply] at inverse
  exact congrArg (fun pair : FixedTopPhase d M × ComplementTopPhase d path => pair.1 edge) inverse

/-- On the original native root chart and actual extended free step,
EVERY literal fixed-line coordinate is its SAME supplied copied phase. -/
theorem first_cut_standard_all_fixed_native_readback
    (fixedAreTop : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (originalFixed : FixedTopPhase d data.incidence)
    (other : ComplementTopPhase d hp)
    (small : Definition73LinePhaseConfiguration d (Free)) (clock : ℝ) :
    let top := (topSplit hp).symm (originalFixed, other)
    let step : ℝ × Definition73LinePhaseConfiguration d data.incidence :=
      (clock, lineExtend (terminalFreeLineEmbedding data wf schedule last hlast) top small)
    let fixed := firstCutStandardFixed data wf schedule last hlast presentations
      (fixedTopToAllFixed data fixedAreTop originalFixed) top step
    ∀ edge : Definition73FixedEdge Fixed,
      firstCutLive data wf schedule last fixed step.2 ((Fixed).lineOfEdge edge.val) = fixed edge := by
  dsimp only
  let top := (topSplit hp).symm (originalFixed, other)
  let past := lineExtend (terminalFreeLineEmbedding data wf schedule last hlast) top small
  let step : ℝ × Definition73LinePhaseConfiguration d data.incidence := (clock, past)
  let fixed := firstCutStandardFixed data wf schedule last hlast presentations
    (fixedTopToAllFixed data fixedAreTop originalFixed) top step
  intro edge
  have project := congrFun (first_cut_standard_live_projection data wf schedule last hlast fixedAreTop
    presentations (fixedTopToAllFixed data fixedAreTop originalFixed) top step)
    ((Fixed).lineOfEdge edge.val)
  by_cases bottom : (Fixed).IsBottomEnd edge.val
  · exact project.trans (first_cut_standard_fixed_bottom_pin data wf schedule last hlast fixedAreTop
      presentations (fixedTopToAllFixed data fixedAreTop originalFixed) top step edge bottom).symm
  · have topSide : (Fixed).IsTopEnd edge.val := by
      have member : edge.val ∈ (Fixed).endEdges := ((Fixed).mem_endEdges edge.val).mpr
        (Or.inr (Or.inl (((Fixed).mem_fixedEndEdges edge.val).mp edge.property)))
      rw [← (Fixed).bottomEndEdges_union_topEndEdges fixedPath] at member
      exact (Finset.mem_union.mp member).resolve_left bottom
    let topEdge : FixedTopEdge Fixed := ⟨⟨edge.val, topSide⟩, edge.property⟩
    cases tag : generalCutFixedEdgeEquiv hp ha selection
        (generalCutOutputFixedEdge data wf selection false edge) with
    | inl original =>
      have topTag : generalCutFixedEdgeEquiv hp ha selection
          (outputFixedTopWholeEdge data wf selection false topEdge) = Sum.inl original := tag
      have omitted := terminalFixed_inheritedFixedTop_lineExtend data wf schedule last hlast
        topEdge original topTag top small
      have owner := inherited_fixed_owner data wf schedule last edge original tag
      have rootRead := topSplit_symm_fixed hp originalFixed other (fixedEdgeAsTop data fixedAreTop original)
      have parameter : fixed edge = fixedTopToAllFixed data fixedAreTop originalFixed original := by
        change generalCutFixedPhaseFromFree data wf selection d
          (fixedTopToAllFixed data fixedAreTop originalFixed)
          (definition73RestrictStarPhase d (Free)
            (terminalFreeStepState data wf schedule last hlast presentations top step).1)
          (generalCutOutputFixedEdge data wf selection false edge) = _
        unfold generalCutFixedPhaseFromFree
        rw [tag]
      exact project.trans ((congrArg past owner).trans (omitted.trans (rootRead.trans parameter.symm)))
    | inr block =>
      rcases block with ⟨edgeClass, copy⟩
      have owner := new_fixed_owner data wf schedule last edge edgeClass copy tag
      have anchor := terminalFreeStepState_anchor data wf schedule last hlast presentations top step edgeClass
      rw [free_anchor_owner] at anchor
      have parameter : fixed edge =
          (terminalFreeStepState data wf schedule last hlast presentations top step).1
            (generalCutAnchorFreeStar data wf selection edgeClass).val := by
        change generalCutFixedPhaseFromFree data wf selection d
          (fixedTopToAllFixed data fixedAreTop originalFixed)
          (definition73RestrictStarPhase d (Free)
            (terminalFreeStepState data wf schedule last hlast presentations top step).1)
          (generalCutOutputFixedEdge data wf selection false edge) = _
        unfold generalCutFixedPhaseFromFree
        rw [tag]
        rfl
      exact project.trans ((congrArg past owner).trans (anchor.symm.trans parameter.symm))

private theorem topSplit_symm_other {M : RawIncidence}
    (path : M.LinePathWellFormed) (fixed : FixedTopPhase d M)
    (other : ComplementTopPhase d path) (line : ComplementTopLine path) :
    (topSplit path).symm (fixed, other) line.val = other line := by
  have inverse := (topSplit (d := d) path).apply_symm_apply (fixed, other)
  rw [topSplit_apply] at inverse
  exact congrArg (fun pair : FixedTopPhase d M × ComplementTopPhase d path => pair.2 line) inverse

/-- The SAME actual ALL-fixed-complement block reads the original native
volume coordinates, untouched by the extended free reverse step. -/
theorem first_cut_standard_other_native_readback
    (fixedAreTop : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (originalFixed : FixedTopPhase d data.incidence)
    (other : ComplementTopPhase d hp)
    (small : Definition73LinePhaseConfiguration d (Free)) (clock : ℝ) :
    let top := (topSplit hp).symm (originalFixed, other)
    let step : ℝ × Definition73LinePhaseConfiguration d data.incidence :=
      (clock, lineExtend (terminalFreeLineEmbedding data wf schedule last hlast) top small)
    let fixed := firstCutStandardFixed data wf schedule last hlast presentations
      (fixedTopToAllFixed data fixedAreTop originalFixed) top step
    ∀ line : OtherLine data wf schedule last,
      firstCutLive data wf schedule last fixed step.2 line.val =
        (firstCutComplementSplit data wf schedule last hlast fixedAreTop d other).2 line := by
  dsimp only
  let top := (topSplit hp).symm (originalFixed, other)
  let past := lineExtend (terminalFreeLineEmbedding data wf schedule last hlast) top small
  let step : ℝ × Definition73LinePhaseConfiguration d data.incidence := (clock, past)
  let fixed := firstCutStandardFixed data wf schedule last hlast presentations
    (fixedTopToAllFixed data fixedAreTop originalFixed) top step
  intro line
  obtain ⟨original, rfl⟩ := (fixedComplementLineEquiv data wf schedule last hlast fixedAreTop).surjective line
  let allocated := fixedAllocatedOriginalComplementEquiv data wf selection original
  have owner : outputOldLine data wf selection false
      (fixedComplementLineEquiv data wf schedule last hlast fixedAreTop original).val = original.val.val := by
    have read := terminalFixed_inheritedTop_oldLine data wf schedule last
      (inheritedOutputTop data wf selection false
        ⟨(hp).lineEnds.topEndOf allocated.val.val, allocated.property⟩)
      ((hp).lineEnds.topEndOf allocated.val.val)
      (inheritedOutputTop_readback data wf selection false
        ⟨(hp).lineEnds.topEndOf allocated.val.val, allocated.property⟩)
    change outputOldLine data wf selection false
      ((Fixed).lineOfEdge
        (inheritedOutputTop data wf selection false
          ⟨(hp).lineEnds.topEndOf allocated.val.val, allocated.property⟩).val) = _
    simpa only [allocated, fixedAllocatedOriginalComplementEquiv, Equiv.coe_fn_mk,
      RawIncidence.LineEndWellFormed.lineOfEdge_topEndOf] using read
  have omitted := terminalFixed_allocatedComplement_not_free data wf schedule last hlast allocated
  change original.val.val ∉ Set.range (terminalFreeLineEmbedding data wf schedule last hlast) at omitted
  have previousRead := lineExtend_omitted (terminalFreeLineEmbedding data wf schedule last hlast)
    top small original.val.val omitted
  have rootRead := topSplit_symm_other hp originalFixed other original.val
  have nativeRead := first_cut_complement_remainder_readback data wf schedule last hlast fixedAreTop other original
  have project := congrFun (first_cut_standard_live_projection data wf schedule last hlast fixedAreTop
    presentations (fixedTopToAllFixed data fixedAreTop originalFixed) top step)
    (fixedComplementLineEquiv data wf schedule last hlast fixedAreTop original).val
  exact project.trans ((congrArg past owner).trans (previousRead.trans (rootRead.trans nativeRead.symm)))

end
end Boltzmann.Molecule.Section14FirstCutNativeInputs
