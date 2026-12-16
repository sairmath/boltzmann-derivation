module

public import Boltzmann.Estimates.Section14NextCutNativePins
public import Boltzmann.Estimates.Section14FirstCutInitialPins
public import Boltzmann.Molecule.Definition814TerminalFixedTopSpectator

/-!
# Actual continued standard tuple reads ALL target fixed coordinates

The old literal owner and free-anchor identities are reused for the
continued cut. Every BOTTOM uses1243's actual pointwise standard pin;
fixed TOPs use the original ALL-fixed chart and the same free anchor.
All private readback/pin inputs are discharged by actual ancestors in
public. This supplies physical14.28/P6.1/Theorem1 OWN remainder gluing.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14NextCutFixedNativeInputs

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

private theorem standard_live_projection_of_pins
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (top : Definition73LinePhaseConfiguration d data.incidence)
    (step : ℝ × Definition73LinePhaseConfiguration d data.incidence)
    (bottomPins : ∀ edge : Definition73FixedEdge Fixed, (Fixed).IsBottomEnd edge.val →
      firstCutStandardFixed data wf schedule last hlast presentations originalFixed top step edge =
        step.2 (outputOldLine data wf selection false ((Fixed).lineOfEdge edge.val))) :
    firstCutLive data wf schedule last
      (firstCutStandardFixed data wf schedule last hlast presentations originalFixed top step) step.2 =
        fun line => step.2 (outputOldLine data wf selection false line) := by
  funext line
  apply live_read_of_pin data wf schedule last
  intro member
  have pin := bottomPins ⟨((fixedPath).lineEnds.bottomEndOf line).val, member⟩
    ((fixedPath).lineEnds.bottomEndOf line).property
  simpa only [RawIncidence.LineEndWellFormed.lineOfEdge_bottomEndOf] using pin

private theorem standard_fixed_readback_of_pins
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (top : Definition73LinePhaseConfiguration d data.incidence)
    (small : Definition73LinePhaseConfiguration d (Free)) (clock : ℝ)
    (fixedReads : ∀ original : Definition73FixedEdge data.incidence,
      top (data.incidence.lineOfEdge original.val) = originalFixed original)
    (bottomPins : let step : ℝ × Definition73LinePhaseConfiguration d data.incidence :=
      (clock, lineExtend (terminalFreeLineEmbedding data wf schedule last hlast) top small)
      ∀ edge : Definition73FixedEdge Fixed, (Fixed).IsBottomEnd edge.val →
        firstCutStandardFixed data wf schedule last hlast presentations originalFixed top step edge =
          step.2 (outputOldLine data wf selection false ((Fixed).lineOfEdge edge.val))) :
    let step : ℝ × Definition73LinePhaseConfiguration d data.incidence :=
      (clock, lineExtend (terminalFreeLineEmbedding data wf schedule last hlast) top small)
    let fixed := firstCutStandardFixed data wf schedule last hlast presentations originalFixed top step
    ∀ edge : Definition73FixedEdge Fixed,
      firstCutLive data wf schedule last fixed step.2 ((Fixed).lineOfEdge edge.val) = fixed edge := by
  dsimp only
  let past := lineExtend (terminalFreeLineEmbedding data wf schedule last hlast) top small
  let step : ℝ × Definition73LinePhaseConfiguration d data.incidence := (clock, past)
  let fixed := firstCutStandardFixed data wf schedule last hlast presentations
    originalFixed top step
  intro edge
  have project := congrFun (standard_live_projection_of_pins data wf schedule last hlast
    presentations originalFixed top step bottomPins)
    ((Fixed).lineOfEdge edge.val)
  by_cases bottom : (Fixed).IsBottomEnd edge.val
  · exact project.trans (bottomPins edge bottom).symm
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
      have rootRead := fixedReads original
      have parameter : fixed edge = originalFixed original := by
        change generalCutFixedPhaseFromFree data wf selection d
          originalFixed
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
          originalFixed
          (definition73RestrictStarPhase d (Free)
            (terminalFreeStepState data wf schedule last hlast presentations top step).1)
          (generalCutOutputFixedEdge data wf selection false edge) = _
        unfold generalCutFixedPhaseFromFree
        rw [tag]
        rfl
      exact project.trans ((congrArg past owner).trans (anchor.symm.trans parameter.symm))

/-- EACH actual native extended step reads ALL next fixed coordinates as
its SAME standard copied tuple. Frozen/readback inputs are discharged. -/
theorem next_standard_all_fixed_native_readback
    {d : ℕ} (rootData : MoleculeData) (rootWf : rootData.WellFormed)
    (rootSchedule : rootData.incidence.Definition73AtomLinearization) (rootLast : Fin rootData.incidence.atomCount)
    (rootTerminal : rootLast.val + 1 = rootData.incidence.atomCount)
    (rootFixedAreTop : ∀ edge : rootData.incidence.Edge,
      edge ∈ rootData.incidence.fixedEndEdges → rootData.incidence.IsTopEnd edge)
    (nextSchedule : (generalCutOutputData rootData rootWf {rootSchedule.atomAt rootLast} false).incidence.Definition73AtomLinearization)
    (nextLast : Fin (generalCutOutputData rootData rootWf {rootSchedule.atomAt rootLast} false).incidence.atomCount)
    (nextTerminal : nextLast.val + 1 = (generalCutOutputData rootData rootWf {rootSchedule.atomAt rootLast} false).incidence.atomCount)
    (selectedC : (generalCutOutputData rootData rootWf {rootSchedule.atomAt rootLast} false).incidence.atomKind
      (nextSchedule.atomAt nextLast) = .C)
    (presentations : (generalCutOutputData rootData rootWf {rootSchedule.atomAt rootLast} false).incidence.Definition73AtomBranchPresentationFamily)
    (originalFixed : Definition73FixedPhaseConfiguration d (generalCutOutputData rootData rootWf {rootSchedule.atomAt rootLast} false).incidence)
    (other : Section14FirstCutComplementVolume.OtherPhase rootData rootWf rootSchedule rootLast d)
    (small : Definition73LinePhaseConfiguration d
      (generalCutOutputData (generalCutOutputData rootData rootWf {rootSchedule.atomAt rootLast} false)
        (generalCutOutputData_wellFormed rootData rootWf {rootSchedule.atomAt rootLast} false) {nextSchedule.atomAt nextLast} true).incidence)
    (clock : ℝ) :
    let source := generalCutOutputData rootData rootWf {rootSchedule.atomAt rootLast} false
    let sourceWf := generalCutOutputData_wellFormed rootData rootWf {rootSchedule.atomAt rootLast} false
    let target := generalCutOutputData source sourceWf {nextSchedule.atomAt nextLast} false
    let top := (Section14FirstCutAllFixedSource.allFixedSplit rootData rootWf rootSchedule rootLast rootTerminal rootFixedAreTop).symm (originalFixed, other)
    let step : ℝ × Definition73LinePhaseConfiguration d source.incidence :=
      (clock, lineExtend (terminalFreeLineEmbedding source sourceWf nextSchedule nextLast nextTerminal) top small)
    let fixed := firstCutStandardFixed source sourceWf nextSchedule nextLast nextTerminal presentations originalFixed top step
    ∀ edge : Definition73FixedEdge target.incidence,
      firstCutLive source sourceWf nextSchedule nextLast fixed step.2 (target.incidence.lineOfEdge edge.val) = fixed edge := by
  dsimp only
  apply standard_fixed_readback_of_pins _ _ nextSchedule nextLast nextTerminal presentations originalFixed _ small clock
  · intro original
    have read := Section14FirstCutAllFixedSource.allFixedSplit_apply rootData rootWf rootSchedule rootLast rootTerminal rootFixedAreTop
      ((Section14FirstCutAllFixedSource.allFixedSplit rootData rootWf rootSchedule rootLast rootTerminal rootFixedAreTop).symm (originalFixed, other))
    rw [MeasurableEquiv.apply_symm_apply] at read
    exact (congrArg (fun pair => pair.1 original) read).symm
  · exact Section14NextCutNativePins.next_cut_native_standard_bottom_pin rootData rootWf rootSchedule rootLast
      rootTerminal rootFixedAreTop nextSchedule nextLast nextTerminal selectedC presentations originalFixed other small clock

/-- EACH actual native extended step reads the SAME source owner on
EVERY target line, with all standard BOTTOM pins discharged internally. -/
theorem next_standard_live_projection
    {d : ℕ} (rootData : MoleculeData) (rootWf : rootData.WellFormed)
    (rootSchedule : rootData.incidence.Definition73AtomLinearization) (rootLast : Fin rootData.incidence.atomCount)
    (rootTerminal : rootLast.val + 1 = rootData.incidence.atomCount)
    (rootFixedAreTop : ∀ edge : rootData.incidence.Edge,
      edge ∈ rootData.incidence.fixedEndEdges → rootData.incidence.IsTopEnd edge)
    (nextSchedule : (generalCutOutputData rootData rootWf {rootSchedule.atomAt rootLast} false).incidence.Definition73AtomLinearization)
    (nextLast : Fin (generalCutOutputData rootData rootWf {rootSchedule.atomAt rootLast} false).incidence.atomCount)
    (nextTerminal : nextLast.val + 1 = (generalCutOutputData rootData rootWf {rootSchedule.atomAt rootLast} false).incidence.atomCount)
    (selectedC : (generalCutOutputData rootData rootWf {rootSchedule.atomAt rootLast} false).incidence.atomKind
      (nextSchedule.atomAt nextLast) = .C)
    (presentations : (generalCutOutputData rootData rootWf {rootSchedule.atomAt rootLast} false).incidence.Definition73AtomBranchPresentationFamily)
    (originalFixed : Definition73FixedPhaseConfiguration d (generalCutOutputData rootData rootWf {rootSchedule.atomAt rootLast} false).incidence)
    (other : Section14FirstCutComplementVolume.OtherPhase rootData rootWf rootSchedule rootLast d)
    (small : Definition73LinePhaseConfiguration d
      (generalCutOutputData (generalCutOutputData rootData rootWf {rootSchedule.atomAt rootLast} false)
        (generalCutOutputData_wellFormed rootData rootWf {rootSchedule.atomAt rootLast} false) {nextSchedule.atomAt nextLast} true).incidence)
    (clock : ℝ) :
    let source := generalCutOutputData rootData rootWf {rootSchedule.atomAt rootLast} false
    let sourceWf := generalCutOutputData_wellFormed rootData rootWf {rootSchedule.atomAt rootLast} false
    let top := (Section14FirstCutAllFixedSource.allFixedSplit rootData rootWf rootSchedule rootLast rootTerminal rootFixedAreTop).symm (originalFixed, other)
    let step : ℝ × Definition73LinePhaseConfiguration d source.incidence :=
      (clock, lineExtend (terminalFreeLineEmbedding source sourceWf nextSchedule nextLast nextTerminal) top small)
    let fixed := firstCutStandardFixed source sourceWf nextSchedule nextLast nextTerminal presentations originalFixed top step
    firstCutLive source sourceWf nextSchedule nextLast fixed step.2 =
      fun line => step.2 (outputOldLine source sourceWf {nextSchedule.atomAt nextLast} false line) := by
  dsimp only
  apply standard_live_projection_of_pins _ _ nextSchedule nextLast nextTerminal presentations originalFixed _ _
  exact Section14NextCutNativePins.next_cut_native_standard_bottom_pin rootData rootWf rootSchedule rootLast
    rootTerminal rootFixedAreTop nextSchedule nextLast nextTerminal selectedC presentations originalFixed other small clock

end
end Boltzmann.Molecule.Section14NextCutFixedNativeInputs
