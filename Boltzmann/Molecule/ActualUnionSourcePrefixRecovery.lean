module

public import Boltzmann.Molecule.ActualMaskPrefixCoordinates
public import Boltzmann.Molecule.OriginalUnionStarSource
public import Boltzmann.Molecule.Definition73TerminalOriginalPhaseReadback

/-!
# Exact causal recovery on the original union-vector source


For two selections of the SAME original atom carrier, the scheduled mask
is literally their union of consumed atom/Bool coordinates. Membership
retains the original schedule and ordered branch labels. Every member is
an O branch; consequently every C atom has an empty scheduled mask.

The independently constructed original union-vector source supplies both
sets of consumed equations on ONE block-AE set. At epsilon zero these
equations give equality of the original outgoing and incoming phases on
precisely the omitted branches. The existing terminal-history readbacks
turn those equalities into the actual causal-prefix agreement required by
the existing mask-parametric right inverse. Thus decode after compress
recovers the ENTIRE original terminal history, simultaneously for ALL
original fixed phase tuples and signed atom clocks. Original bottom,
unconsumed, inherited and isolated-empty coordinates are not discarded.

No compatibility, diagonal, source-support or acceptance premise is
supplied. This is coordinate recovery on this explicit union source only:
no radial factor, volume transport, nested source equality or limit is
asserted, and the source is not identified with the first-cut source.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualUnionSourcePrefixRecovery

open Classical MeasureTheory ActualMaskedBranchRemainder OriginalUnionStarSource
open ActualMaskPrefixCoordinates MaskedOverlapLocalDisintegration
open TerminalOriginalPhaseReadback
open RawIncidence.OvSegment.OriginalChainBranchResidual

noncomputable section

variable {M : RawIncidence}

/-- Literal union-mask coordinates at the SAME original scheduled atom. -/
def unionBranchesAtIndex (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (first second : Finset M.Atom) (index : Fin M.atomCount) : Finset Bool :=
  Finset.univ.filter fun branch =>
    (schedule.atomAt index, branch) ∈ actualConsumedMask hpath presentations first ∪
      actualConsumedMask hpath presentations second

theorem mem_unionBranchesAtIndex (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (first second : Finset M.Atom) (index : Fin M.atomCount) (branch : Bool) :
    branch ∈ unionBranchesAtIndex schedule hpath presentations first second index ↔
      (schedule.atomAt index, branch) ∈ actualConsumedMask hpath presentations first ∪
        actualConsumedMask hpath presentations second := by
  simp only [unionBranchesAtIndex, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Actual neighbor provenance, not an O-kind approximation to the mask. -/
theorem atomKind_eq_overlap_of_mem (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (first second : Finset M.Atom) (index : Fin M.atomCount) (branch : Bool)
    (member : branch ∈ unionBranchesAtIndex schedule hpath presentations first second index) :
    M.atomKind (schedule.atomAt index) = .O := by
  have unionMember := (mem_unionBranchesAtIndex schedule hpath presentations
    first second index branch).mp member
  rcases Finset.mem_union.mp unionMember with firstMember | secondMember
  · exact (consumedBranches_spec hpath presentations first
      ((mem_actualConsumedMask hpath presentations first _).mp firstMember)).1
  · exact (consumedBranches_spec hpath presentations second
      ((mem_actualConsumedMask hpath presentations second _).mp secondMember)).1

/-- No C vector coordinate is removed, including at an empty union. -/
theorem unionBranchesAtIndex_eq_empty_of_collision
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (first second : Finset M.Atom) (index : Fin M.atomCount)
    (collision : M.atomKind (schedule.atomAt index) = .C) :
    unionBranchesAtIndex schedule hpath presentations first second index = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro branch member
  have overlap := atomKind_eq_overlap_of_mem schedule hpath presentations
    first second index branch member
  rw [collision] at overlap
  cases overlap

private theorem ordered_branch_eq_of_zero {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (coordinate : M.Atom × Bool) (overlap : M.atomKind coordinate.1 = .O)
    (zero : branchPrintedResidual presentations 0 state coordinate = 0) :
    pairCoordinates d ((presentations coordinate.1).outgoingPhasePair state.1) coordinate.2 =
      pairCoordinates d ((presentations coordinate.1).incomingPhasePair state.1) coordinate.2 := by
  rw [branchPrintedResidual_of_overlap presentations 0 state coordinate overlap] at zero
  have equal := sub_eq_zero.mp zero
  rcases coordinate with ⟨atom, branch⟩
  cases branch <;> exact equal

/-- The OWN union source gives exact recovery, on one AE set before all
fixed parameters and signed clocks. No phase equation is assumed here. -/
theorem ae_decode_compress_original_history
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (first second : Finset M.Atom) (d : ℕ) :
    ∀ᵐ block ∂blockMeasure hpath first second hacyclic d,
      ∀ fixed : Definition73FixedPhaseConfiguration d M, ∀ times : M.Atom → ℝ,
        let history := schedule.definition73GrowingHistoryTerminalMeasurableEquiv
          (definition73AtomOutputHistoryMeasurableEquiv hpath presentations
            (allEdgeReader hpath first second d fixed block, times))
        decodeCompressedPrefix schedule hpath presentations
          (unionBranchesAtIndex schedule hpath presentations first second)
          M.atomCount (Nat.le_refl M.atomCount)
          (compressPrefix schedule hpath presentations
            (unionBranchesAtIndex schedule hpath presentations first second)
            M.atomCount (Nat.le_refl M.atomCount) history) = history := by
  filter_upwards [ae_blockMeasure_consumedEquations hpath first second hacyclic d presentations]
    with block equations
  intro fixed times
  let state : Definition73AllEdgeRealAssociatedVariables d M :=
    (allEdgeReader hpath first second d fixed block, times)
  let history : Definition73GrowingHistoryPrefix d M M.atomCount :=
    schedule.definition73GrowingHistoryTerminalMeasurableEquiv
      (definition73AtomOutputHistoryMeasurableEquiv hpath presentations state)
  have recovered : terminalOriginalState schedule hpath presentations history = state := by
    change (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
      (schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm
        (schedule.definition73GrowingHistoryTerminalMeasurableEquiv
          (definition73AtomOutputHistoryMeasurableEquiv hpath presentations state))) = state
    rw [schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm_apply_apply]
    exact (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm_apply_apply state
  apply decodeCompressedPrefix_compressPrefix_of_consumed_agree
  intro position branch consumed
  have indexEq : Fin.castLE (Nat.le_refl M.atomCount) position = position := by
    apply Fin.ext
    rfl
  rw [indexEq] at consumed
  have overlap := atomKind_eq_overlap_of_mem schedule hpath presentations
    first second position branch consumed
  have unionMember := (mem_unionBranchesAtIndex schedule hpath presentations
    first second position branch).mp consumed
  have zero : branchPrintedResidual presentations 0 state (schedule.atomAt position, branch) = 0 := by
    rcases Finset.mem_union.mp unionMember with firstMember | secondMember
    · exact (equations fixed 0 times).1 _ firstMember
    · exact (equations fixed 0 times).2 _ secondMember
  have same := ordered_branch_eq_of_zero presentations state
    (schedule.atomAt position, branch) overlap zero
  have outgoing := terminalOriginalState_outgoing schedule hpath presentations position history
  have incoming := terminalOriginalState_incoming schedule hpath presentations position history
  rw [recovered] at outgoing incoming
  exact (congrArg (fun pair : PhasePoint d × PhasePoint d => pairCoordinates d pair branch)
    outgoing.symm).trans
      (same.trans (congrArg
        (fun pair : PhasePoint d × PhasePoint d => pairCoordinates d pair branch) incoming))

end

end Boltzmann.Molecule.ActualUnionSourcePrefixRecovery
