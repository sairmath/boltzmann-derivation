module

public import Boltzmann.Molecule.ActualInternalCopyRoute
public import Boltzmann.Molecule.Definition814CompressedOriginalBondDiagonal

/-!
# Internal own-copy readback on actual compressed coordinates


The internal omitted simple pair keeps its literal affected-class and
omitted-atom identities. Its free member reads an original bond in that
class; its own fixed copy reads the class's canonical original bond anchor.
The existing OriginalAffectedBondDiagonal therefore gives FULL phase
equality, not merely a separate bound for either velocity.

The existing causal compressed decoder proves this diagonal at every
compressed coordinate after restoration of any selected signed clocks.
Applying that producer gives the equality below with the SAME decoded
original source, schedule, branch presentations and restored clock labels.
No global all-O copy premise, dimension or positivity restriction, source
measure comparison, or equality for arbitrary original assignments is used.

This is a local Figure 16 representation identity. It does not identify
an arbitrary whole-terminal execution with a decoded compressed source,
equate the singleton-lowest-C anchor with an external input, or claim the
global exploration contraction. All cut carriers and empty components
remain unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.CompressedInternalCopyReadback

open Classical Definition812OrderedCut
open RawIncidence.OvSegment AffectedSegmentPorts GeneralCutRaw GeneralCutLinePath
open GeneralCutAnchors GeneralCutFixedData GeneralCutPhaseReader
open ActualInternalCopyRoute CompressedPrefixCoordinates SelectedClockRestoration
open TerminalOriginalPhaseReadback

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "M" => data.incidence
local notation "hp" => wellFormed.linePathWellFormed
local notation "ha" => wellFormed.parentAcyclic

/-- The actual internal free member and its OWN fixed copy read the same
full phase on the existing original affected-bond diagonal. -/
theorem internal_phase_eq_of_originalAffectedBondDiagonal {d : ℕ}
    (source : Definition73AllEdgePhaseConfiguration d (M))
    (diagonal : OriginalAffectedBondDiagonal hp selection d source)
    (entry : Σ edgeClass : AffectedOriginalClass hp selection,
      InternalUnselected (affectedSelectedIndices hp ha selection edgeClass)) :
    generalCutPhaseReader hp ha selection d source
        (internalFreeEdge data wellFormed selection entry) =
      generalCutPhaseReader hp ha selection d source
        (internalFixedCopy data wellFormed selection entry).val := by
  rcases entry with ⟨edgeClass, internal⟩
  change generalCutPhaseReader hp ha selection d source
      (generalCutEdgeNaming hp ha selection
        (Sum.inr ⟨edgeClass, Sum.inl (Sum.inr (Sum.inr internal))⟩)) =
    generalCutPhaseReader hp ha selection d source
      (generalCutEdgeNaming hp ha selection
        (Sum.inr ⟨edgeClass, Sum.inr
          (⟨internal.val, internal.property.2.2⟩ : AffectedFixedCopy hp ha selection edgeClass)⟩))
  rw [generalCutPhaseReader_named_nonfixed, generalCutPhaseReader_named_new_fixed]
  exact diagonal edgeClass _ _

/-- Every actual compressed terminal coordinate and every restored clock
tuple give this full-phase readback, including coordinates of zero fibers.
The clock selection is arbitrary and need not equal the consumed mask. -/
theorem internal_phase_eq_decoded_restored {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (compressed : CompressedPrefix d schedule hp presentations selection (M).atomCount le_rfl)
    (clockSelection : Finset (Fin (M).atomCount)) (clocks : clockSelection → ℝ)
    (entry : Σ edgeClass : AffectedOriginalClass hp selection,
      InternalUnselected (affectedSelectedIndices hp ha selection edgeClass)) :
    let history := decodeCompressedPrefix schedule hp presentations selection
      (M).atomCount le_rfl compressed
    let source := terminalOriginalState schedule hp presentations
      (restoreClocks clockSelection clocks history)
    generalCutPhaseReader hp ha selection d source.1
        (internalFreeEdge data wellFormed selection entry) =
      generalCutPhaseReader hp ha selection d source.1
        (internalFixedCopy data wellFormed selection entry).val := by
  dsimp only
  exact internal_phase_eq_of_originalAffectedBondDiagonal data wellFormed selection _
    (CompressedOriginalBondDiagonal.originalAffectedBondDiagonal_decoded_restored
      schedule hp presentations selection compressed clockSelection clocks) entry

end

end Boltzmann.Molecule.CompressedInternalCopyReadback
