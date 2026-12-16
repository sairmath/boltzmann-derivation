module

public import Boltzmann.Molecule.Definition814TerminalOutputTopVolume
public import Boltzmann.Molecule.Definition814TerminalFreeFixedBoundary

/-!
# Exact free-output top chart for a terminal all-C cut

The actual free-line restriction commutes with the existing original and
free-output top charts. Its supplied fixed-top tuple is the literal
restriction of the SAME original input; its complementary tuple is the
actual free block of the proved native output split.

The inherited-top owner identity is proved from the actual endpoint
embeddings, not from an arbitrary equal-cardinality coordinate matching.
Every original empty line remains in the free block. No original
fixed-ends-are-top, fullness, positivity, contact, kernel or source-measure
premise is introduced. These are pointwise coordinate identities only.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TerminalFreeTopSplit

open Classical MeasureTheory
open RawIncidence.OvSegment GeneralCutInheritedEnds
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open RetainedFixedTopDisintegration TerminalCutTopCoordinates
open TerminalOutputComplementTop TerminalOutputTopVolume
open TerminalFreeLineEmbedding TerminalFreeFixedBoundary LiveLineRestriction

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)
  (hlast : last.val + 1 = data.incidence.atomCount)

local notation "hp" => wellFormed.linePathWellFormed
local notation "ha" => wellFormed.parentAcyclic
local notation "chosen" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wellFormed chosen true)
local notation "freePath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed data wellFormed chosen true)
local notation "fixedPath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed data wellFormed chosen false)
local notation "embedding" => terminalFreeLineEmbedding data wellFormed schedule last hlast

/-- The actual inherited output-top construction and the actual free
old-line embedding read the SAME original complementary line. -/
theorem terminalFree_inheritedComplement_owner
    (line : AllocatedOriginalComplementTop data wellFormed chosen true) :
    embedding (inheritedOutputComplementLine data wellFormed chosen true line).val =
      line.val.val := by
  let output := inheritedOutputComplementLine data wellFormed chosen true line
  have original := terminalFreeLineEmbedding_topEnd
    data wellFormed schedule last hlast output.val
  have inherited :
      ((generalCutOutputRealization data wellFormed chosen true).topEndEquiv.symm
        ((freePath).lineEnds.topEndOf output.val)).val =
      generalCutTopEndEmbedding hp ha chosen
        (wellFormed.linePathWellFormed.lineEnds.topEndOf line.val.val) := by
    change ((generalCutOutputRealization data wellFormed chosen true).topEndEquiv.symm
      ((freePath).lineEnds.topEndOf
        (inheritedOutputComplementLine data wellFormed chosen true line).val)).val = _
    rw [inheritedOutputComplementLine_top, inheritedOutputTop_readback]
  have tops : wellFormed.lineEndWellFormed.topEndOf (embedding output.val) =
      wellFormed.lineEndWellFormed.topEndOf line.val.val :=
    (generalCutTopEndEmbedding hp ha chosen).injective (original.symm.trans inherited)
  have owners := congrArg (fun top : data.incidence.TopEnd =>
    data.incidence.lineOfEdge top.val) tops
  simpa only [RawIncidence.LineEndWellFormed.lineOfEdge_topEndOf] using owners

variable (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
  {d : ℕ}

local notation "split" => terminalOutputComplementTopSplit data wellFormed schedule last hlast allC d

/-- For every original top configuration, both blocks of the actual
free output's OWN top chart commute with actual line restriction. -/
theorem terminalFree_topSplit_restrict
    (top : Definition73LinePhaseConfiguration d data.incidence) :
    topSplit freePath (lineRestrict embedding top) =
      (terminalFreeFixedTop data wellFormed schedule last hlast
        (topSplit hp top).1,
       (split (topSplit hp top).2).1) := by
  apply Prod.ext
  · simp only [topSplit_apply]
    funext edge
    change top (embedding ((Free).lineOfEdge edge.val.val)) =
      top (data.incidence.lineOfEdge
        (wellFormed.lineEndWellFormed.topEndOf
          (embedding ((Free).lineOfEdge edge.val.val))).val)
    rw [wellFormed.lineEndWellFormed.lineOfEdge_topEndOf]
  · simp only [topSplit_apply]
    funext output
    obtain ⟨line, rfl⟩ :=
      (terminalFreeComplementLineEquiv data wellFormed schedule last hlast allC).surjective output
    have owner := terminalFree_inheritedComplement_owner data wellFormed schedule last hlast
      (freeAllocatedOriginalComplementEquiv data wellFormed chosen line)
    have phase := terminalOutputComplementTopSplit_free data wellFormed schedule last hlast allC
      (fun source : ComplementTopLine hp => top source.val) line
    change top (embedding
        (inheritedOutputComplementLine data wellFormed chosen true
          (freeAllocatedOriginalComplementEquiv data wellFormed chosen line)).val) =
      (split (fun source : ComplementTopLine hp => top source.val)).1
        (inheritedOutputComplementLine data wellFormed chosen true
          (freeAllocatedOriginalComplementEquiv data wellFormed chosen line))
    exact (congrArg top owner).trans phase.symm

/-- The original fixed-top tuple remains the SAME supplied parameter;
only its actual output index restriction is taken. -/
theorem terminalFree_topSplit_originalInput
    (fixed : FixedTopPhase d data.incidence) (other : ComplementTopPhase d hp) :
    topSplit freePath
        (lineRestrict embedding ((topSplit hp).symm (fixed, other))) =
      (terminalFreeFixedTop data wellFormed schedule last hlast fixed,
       (split other).1) := by
  have identity := terminalFree_topSplit_restrict data wellFormed schedule last hlast allC
    ((topSplit hp).symm (fixed, other))
  rw [MeasurableEquiv.apply_symm_apply] at identity
  exact identity

/-- The actual restricted original top is the free output's existing
inverse chart, not a new parameterized replacement top state. -/
theorem terminalFree_restrict_originalInput
    (fixed : FixedTopPhase d data.incidence) (other : ComplementTopPhase d hp) :
    lineRestrict embedding ((topSplit hp).symm (fixed, other)) =
      (topSplit freePath).symm
        (terminalFreeFixedTop data wellFormed schedule last hlast fixed,
         (split other).1) := by
  apply (topSplit freePath).injective
  rw [terminalFree_topSplit_originalInput, MeasurableEquiv.apply_symm_apply]

/-- After the proved native output-volume split, the free chart contains
only the actual free complementary tuple and the original fixed input.
The actual fixed-output complementary tuple does not enter this top. -/
theorem terminalFree_restrict_nativeOutputInput
    (fixed : FixedTopPhase d data.incidence)
    (freeOther : ComplementTopPhase d freePath)
    (fixedOther : ComplementTopPhase d fixedPath) :
    lineRestrict embedding
        ((topSplit hp).symm (fixed, (split).symm (freeOther, fixedOther))) =
      (topSplit freePath).symm
        (terminalFreeFixedTop data wellFormed schedule last hlast fixed, freeOther) := by
  rw [terminalFree_restrict_originalInput data wellFormed schedule last hlast allC,
    MeasurableEquiv.apply_symm_apply]

end

end Boltzmann.Molecule.TerminalFreeTopSplit
