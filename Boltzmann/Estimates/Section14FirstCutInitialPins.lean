module

public import Boltzmann.Estimates.Section14FirstCutOverlapKernel
public import Boltzmann.Molecule.Definition814TerminalFreeStepBottomReadback

/-!
# Standard copied first-cut inputs initialize the pending O pins

At EACH supplied original fixed tuple and actual selected-step live
output, the SAME free state determines every created fixed input through
its actual class anchor. Every true fixed bottom reads that step's SAME
original line phase. This initializes the backward-prefix pending O pins
before any test or source law. No contact or slice-AE premise is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14FirstCutInitialPins

open Classical Definition812OrderedCut
open RawIncidence.OvSegment AffectedSegmentPorts GeneralCutRaw GeneralCutFixedData GeneralCutAnchors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputCarriers
open MoleculeData.GeneralCutOrderedCoordinates
open MoleculeData.GeneralCutOutputFactors
open TerminalFixedLineEmbedding
open MoleculeData.GeneralCutAnchorFree
open TerminalCutSchedule TerminalFixedLine TerminalFreeLineEmbedding TerminalFreeBackwardKernel
open TerminalFreeStepBottomReadback Section14FirstCutInternalBottom Section14FirstCutOverlapKernel
open ActualInternalCopyRoute BackwardPrefixSuccessor

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)
  (hlast : last.val + 1 = data.incidence.atomCount)

local notation "selection" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wf selection)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wf selection false)
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wf selection true)
local notation "fixedPath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutOutputData_wellFormed data wf selection false)
local notation "fixedSchedule" => terminalOutputSchedule data wf schedule last false
local notation "fixedP" => terminalFixedPresentations data wf schedule last

variable {d : ℕ}

/-- Standard all-fixed tuple from the actual free state of the selected
step, with supplied inherited original fixed inputs. -/
def firstCutStandardFixed
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (top : Definition73LinePhaseConfiguration d data.incidence)
    (step : ℝ × Definition73LinePhaseConfiguration d data.incidence) :
    Definition73FixedPhaseConfiguration d (Fixed) := fun edge =>
  generalCutFixedPhaseFromFree data wf selection d originalFixed
    (definition73RestrictStarPhase d (Free)
      (terminalFreeStepState data wf schedule last hlast presentations top step).1)
    (generalCutOutputFixedEdge data wf selection false edge)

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

/-- The actual internal-copy branch reads its SAME free anchor, without
 requiring inherited original fixed edges to be TOP. This is consumed by
 the next actual ALL-fixed remainder cut. -/
theorem first_cut_standard_internal_bottom_pin
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (top : Definition73LinePhaseConfiguration d data.incidence)
    (step : ℝ × Definition73LinePhaseConfiguration d data.incidence)
    (edge : Definition73FixedEdge Fixed)
    (entry : Σ edgeClass : AffectedOriginalClass hp selection,
      InternalUnselected (affectedSelectedIndices hp ha selection edgeClass))
    (copyRead : internalFixedCopy data wf selection entry =
      generalCutOutputFixedEdge data wf selection false edge) :
    firstCutStandardFixed data wf schedule last hlast presentations originalFixed top step edge =
      step.2 (outputOldLine data wf selection false ((Fixed).lineOfEdge edge.val)) := by
  let r := generalCutOutputRealization data wf selection false
  let copy : AffectedFixedCopy hp ha selection entry.1 :=
    ⟨entry.2.val, entry.2.property.2.2⟩
  have namedCopy : internalFixedCopy data wf selection entry =
      (generalCutFixedEdgeEquiv hp ha selection).symm (Sum.inr ⟨entry.1, copy⟩) := by
    apply Subtype.ext
    exact (generalCutFixedEdgeEquiv_symm_new_val hp ha selection entry.1 copy).symm
  have fixedOwner : outputOldLine data wf selection false ((Fixed).lineOfEdge edge.val) =
      data.incidence.lineOfEdge (canonicalOriginalSegment hp entry.1.val).firstEdge := by
    rw [outputOldLine_lineOfEdge]
    have copyEdge := congrArg Subtype.val copyRead
    change (internalFixedCopy data wf selection entry).val = (r.edgeEquiv.symm edge.val).val at copyEdge
    change (generalCutRaw hp ha selection).lineOfEdge (r.edgeEquiv.symm edge.val).val = _
    rw [← copyEdge]
    change (generalCutRaw hp ha selection).lineOfEdge
      (generalCutEdgeNaming hp ha selection (Sum.inr ⟨entry.1, Sum.inr copy⟩)) = _
    rw [generalCutRaw_lineOfEdge_named]
    rfl
  change generalCutFixedPhaseFromFree data wf selection d originalFixed
    (definition73RestrictStarPhase d (Free)
      (terminalFreeStepState data wf schedule last hlast presentations top step).1)
    (generalCutOutputFixedEdge data wf selection false edge) = _
  rw [← copyRead, namedCopy, generalCutFixedPhaseFromFree_new]
  change (terminalFreeStepState data wf schedule last hlast presentations top step).1
      (generalCutAnchorFreeStar data wf selection entry.1).val = _
  rw [terminalFreeStepState_anchor, free_anchor_owner, fixedOwner]

/-- EVERY actual fixed bottom is pinned by the standard same-class free
anchor to the supplied step's original live owner, pointwise. -/
theorem first_cut_standard_fixed_bottom_pin
    (fixedAreTop : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (top : Definition73LinePhaseConfiguration d data.incidence)
    (step : ℝ × Definition73LinePhaseConfiguration d data.incidence)
    (edge : Definition73FixedEdge Fixed) (bottom : (Fixed).IsBottomEnd edge.val) :
    firstCutStandardFixed data wf schedule last hlast presentations originalFixed top step edge =
      step.2 (outputOldLine data wf selection false ((Fixed).lineOfEdge edge.val)) := by
  let r := generalCutOutputRealization data wf selection false
  let oldBottom := r.bottomEndEquiv.symm ⟨edge.val, bottom⟩
  have mapped := r.bottomEndEquiv_edge oldBottom
  rw [Equiv.apply_symm_apply] at mapped
  have decoded : oldBottom.val.val = (r.edgeEquiv.symm edge.val).val := by
    have read := congrArg (fun e => (r.edgeEquiv.symm e).val) mapped
    simpa only [Equiv.symm_apply_apply] using read.symm
  have wholeBottom : (Whole).IsBottomEnd
      (generalCutOutputFixedEdge data wf selection false edge).val := by
    change (Whole).IsBottomEnd (r.edgeEquiv.symm edge.val).val
    exact decoded ▸ oldBottom.val.property
  obtain ⟨entry, copyRead⟩ := first_cut_fixed_bottom_internal data wf schedule last hlast fixedAreTop
    (generalCutOutputFixedEdge data wf selection false edge) wholeBottom
  exact first_cut_standard_internal_bottom_pin data wf schedule last hlast presentations
    originalFixed top step edge entry copyRead

/-- The actual standard copied tuple initializes every pending range at
that SAME selected-step live output, before any observable is chosen. -/
theorem first_cut_standard_pending_pins
    (fixedAreTop : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (top : Definition73LinePhaseConfiguration d data.incidence)
    (step : ℝ × Definition73LinePhaseConfiguration d data.incidence) (count : ℕ) :
    PendingOverlapPins data wf schedule last presentations count
      (firstCutStandardFixed data wf schedule last hlast presentations originalFixed top step) step.2 := by
  intro index _ _ line _ member
  have pin := first_cut_standard_fixed_bottom_pin data wf schedule last hlast fixedAreTop
    presentations originalFixed top step
    ⟨((fixedPath).lineEnds.bottomEndOf line).val, member⟩ ((fixedPath).lineEnds.bottomEndOf line).property
  simpa only [RawIncidence.LineEndWellFormed.lineOfEdge_bottomEndOf] using pin

end
end Boltzmann.Molecule.Section14FirstCutInitialPins
