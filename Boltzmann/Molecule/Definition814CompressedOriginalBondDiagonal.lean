module

public import Boltzmann.Molecule.Definition814DecodedConsumedPhaseRecovery
public import Boltzmann.Molecule.Definition73TerminalOriginalPhaseReadback

/-!
# Original consumed bond equations at every compressed coordinate

The consumed original Bool branches of the causal decoder have the SAME
incoming and outgoing phases at their actual original atoms. The two
EXISTING inverse history charts turn these equations into original-edge
equalities. Restoring ANY subset of signed original clocks changes none of
these phases, while retaining those clocks in the complete original state.

Actual mask membership derives O-kind. Thus precisely the consumed printed
top-minus-bottom residuals vanish, for every real radius parameter. Their
existing equivalence with OriginalAffectedBondDiagonal supplies the whole
original affected-bond diagonal, without a second chain argument.

These are pointwise statements at every compressed terminal coordinate,
including coordinates of zero source fibers. There is no source, contact,
fullness, acyclicity, positivity or dimension premise. No independent cut
law, singular-measure comparison or fixed-end composition is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.CompressedOriginalBondDiagonal

open Classical
open ActualMaskedBranchRemainder ConsumedMaskScheduleGrouping
open MaskedOverlapLocalDisintegration SelectedClockRestoration
open RawIncidence.OvSegment.OriginalChainBranchResidual
open RawIncidence.OvSegment.GeneralCutPhaseReader
open CompressedPrefixCoordinates DecodedConsumedPhaseRecovery
open TerminalOriginalPhaseReadback

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)
  (compressed : CompressedPrefix d schedule hpath presentations selection M.atomCount le_rfl)

/-- Every consumed ORIGINAL branch has equal top and bottom phases after
the existing terminal and all-edge inverse charts, with branch order intact. -/
theorem consumedBranch_phases_decoded (coordinate : M.Atom × Bool)
    (member : coordinate ∈ actualConsumedMask hpath presentations selection) :
    let history := decodeCompressedPrefix schedule hpath presentations selection
      M.atomCount le_rfl compressed
    (terminalOriginalState schedule hpath presentations history).1
        (branchTopEdge presentations coordinate) =
      (terminalOriginalState schedule hpath presentations history).1
        (branchBottomEdge presentations coordinate) := by
  dsimp only
  rcases coordinate with ⟨atom, branch⟩
  let history := decodeCompressedPrefix schedule hpath presentations selection
    M.atomCount le_rfl compressed
  have branchMember : branch ∈ branchesAtIndex schedule hpath presentations selection
      (schedule.indexOf atom) := by
    apply (mem_branchesAtIndex schedule hpath presentations selection
      (schedule.indexOf atom) branch).mpr
    simpa only [schedule.atomAt_indexOf] using member
  have castIndex : Fin.castLE (Nat.le_refl M.atomCount) (schedule.indexOf atom) =
      schedule.indexOf atom := by
    apply Fin.ext
    rfl
  have copied := decodeCompressedPrefix_consumed schedule hpath presentations selection
    M.atomCount le_rfl compressed (schedule.indexOf atom) branch
      (by simpa only [castIndex] using branchMember)
  have outgoing := terminalOriginalState_outgoing
    schedule hpath presentations (schedule.indexOf atom) history
  have incoming := terminalOriginalState_incoming
    schedule hpath presentations (schedule.indexOf atom) history
  rw [schedule.atomAt_indexOf atom] at outgoing incoming
  have phaseCopy :
      pairCoordinates d ((presentations atom).outgoingPhasePair
        (terminalOriginalState schedule hpath presentations history).1) branch =
      pairCoordinates d ((presentations atom).incomingPhasePair
        (terminalOriginalState schedule hpath presentations history).1) branch := by
    rw [outgoing, incoming]
    exact copied
  cases branch <;> exact phaseCopy

/-- Arbitrary restored clocks preserve the exact consumed original-edge
equations. The clock selection need not equal the consumed-atom selection. -/
theorem consumedBranch_phases_decoded_restored
    (clockSelection : Finset (Fin M.atomCount)) (clocks : clockSelection → ℝ)
    (coordinate : M.Atom × Bool)
    (member : coordinate ∈ actualConsumedMask hpath presentations selection) :
    let history := decodeCompressedPrefix schedule hpath presentations selection
      M.atomCount le_rfl compressed
    (terminalOriginalState schedule hpath presentations
        (restoreClocks clockSelection clocks history)).1 (branchTopEdge presentations coordinate) =
      (terminalOriginalState schedule hpath presentations
        (restoreClocks clockSelection clocks history)).1
          (branchBottomEdge presentations coordinate) := by
  dsimp only
  simp only [terminalOriginalState_restoreClocks_phases]
  exact consumedBranch_phases_decoded
    schedule hpath presentations selection compressed coordinate member

/-- Precisely the consumed printed residual vanishes. Its original
O-kind follows from mask membership; no scalar contact is asserted. -/
theorem branchPrintedResidual_decoded_restored
    (clockSelection : Finset (Fin M.atomCount)) (clocks : clockSelection → ℝ)
    (epsilon : ℝ) (coordinate : M.Atom × Bool)
    (member : coordinate ∈ actualConsumedMask hpath presentations selection) :
    let history := decodeCompressedPrefix schedule hpath presentations selection
      M.atomCount le_rfl compressed
    branchPrintedResidual presentations epsilon
      (terminalOriginalState schedule hpath presentations
        (restoreClocks clockSelection clocks history)) coordinate = 0 := by
  dsimp only
  have kind : M.atomKind coordinate.1 = .O :=
    (consumedBranches_spec hpath presentations selection
      ((mem_actualConsumedMask hpath presentations selection coordinate).mp member)).1
  rw [branchPrintedResidual_of_overlap presentations epsilon _ coordinate kind, sub_eq_zero]
  exact consumedBranch_phases_decoded_restored
    schedule hpath presentations selection compressed clockSelection clocks coordinate member

/-- EVERY compressed terminal coordinate and EVERY restored clock tuple
satisfy the existing original affected-bond diagonal, even on zero fibers
and with empty masks or zero/one-bond classes. No measure premise is used. -/
theorem originalAffectedBondDiagonal_decoded_restored
    (clockSelection : Finset (Fin M.atomCount)) (clocks : clockSelection → ℝ) :
    let history := decodeCompressedPrefix schedule hpath presentations selection
      M.atomCount le_rfl compressed
    OriginalAffectedBondDiagonal hpath selection d
      (terminalOriginalState schedule hpath presentations
        (restoreClocks clockSelection clocks history)).1 := by
  dsimp only
  apply (actualConsumedEquations_iff_originalAffectedBondDiagonal
    hpath presentations selection (0 : ℝ) _).mp
  intro coordinate member
  exact branchPrintedResidual_decoded_restored
    schedule hpath presentations selection compressed clockSelection clocks 0 coordinate member

end

end Boltzmann.Molecule.CompressedOriginalBondDiagonal
