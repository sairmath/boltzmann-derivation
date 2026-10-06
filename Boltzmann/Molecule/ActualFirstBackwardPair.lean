module

public import Boltzmann.Molecule.Definition73BackwardPrefixJoint
public import Boltzmann.Molecule.Definition93ActualReverseLivePairIntegral

/-!
# The actual first backward history in native ordered-pair coordinates

Unroll only the existing count-one backward recursion. Its genuine zero
history reconstructs every original bottom phase from the drawn previous
live tuple, then append0 stores the actual current top pair and unchanged
signed time. The C specialization invokes the existing native pair formula.
Only the two actual owner lines are replaced; all spectators remain.

The SAME arbitrary complete-history Q is retained. No future/source law,
contact support, positive radius/dimension, local mass-one assumption, or
new reversal theorem is introduced. The deterministic count-zero Dirac is
evaluated literally; the actual reverse contact mass is never normalized.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFirstBackwardPair

open Classical MeasureTheory ProbabilityTheory
open BackwardPrefixBase BackwardPrefixSuccessor BackwardPrefixJoint
open ActualReverseLivePairIntegral CollisionJointReversal
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The genuine count-one fiber retains the complete reconstructed bottom
and first full output/time. Only the deterministic zero-history integral
is evaluated; the reverse live fiber remains exactly its original measure. -/
theorem lintegral_backwardPrefix_one
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (bound : 1 ≤ M.atomCount) (epsilon : ℝ)
    (top : Definition73LinePhaseConfiguration d M)
    {Q : Definition73GrowingHistoryPrefix d M 1 → ℝ≥0∞} (hQ : Measurable Q) :
    let index : Fin M.atomCount := ⟨0, Nat.lt_of_lt_of_le (Nat.lt_succ_self 0) bound⟩
    (∫⁻ history, Q history
      ∂backwardPrefixKernel schedule path presentations epsilon 1 bound top) =
      ∫⁻ step, Q (definition73GrowingHistoryAppend 0
        (backwardZeroHistory path step.2,
          (actualTopOutputPair schedule presentations index top, step.1)))
        ∂actualReverseLiveKernel schedule path presentations index epsilon top := by
  dsimp only
  let index : Fin M.atomCount := ⟨0, Nat.lt_of_lt_of_le (Nat.lt_succ_self 0) bound⟩
  letI := isSFiniteKernel_backwardPrefixZero (d := d) path
  rw [backwardPrefixKernel_succ, backwardPrefixKernel_zero]
  have law := lintegral_backwardPrefixSuccessor schedule path presentations index epsilon
    (backwardPrefixZero path) top (Q := fun pair => Q pair.2)
    (hQ.comp measurable_snd)
  calc
    _ = ∫⁻ step, ∫⁻ past, Q (definition73GrowingHistoryAppend 0
          (past, (actualTopOutputPair schedule presentations index top, step.1)))
          ∂backwardPrefixZero path step.2
          ∂actualReverseLiveKernel schedule path presentations index epsilon top := law
    _ = _ := by
      apply lintegral_congr
      intro step
      have htest : Measurable (fun past : Definition73GrowingHistoryPrefix d M 0 =>
          Q (definition73GrowingHistoryAppend 0
            (past, (actualTopOutputPair schedule presentations index top, step.1)))) :=
        hQ.comp ((measurable_definition73GrowingHistoryAppend 0).comp
          (measurable_id.prodMk measurable_const))
      rw [backwardPrefixZero, Kernel.deterministic_apply]
      exact lintegral_dirac' _ htest

/-- The actual first C fiber is the existing ordered reverseContactKernel
at its actual top pair. The displayed literal update restores the previous
owners while retaining every original spectator before reconstructing all
bottom labels and appending the SAME original signed time and top pair. -/
theorem lintegral_backwardPrefix_one_C_pair
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (bound : 1 ≤ M.atomCount)
    (kind : M.atomKind (schedule.atomAt
      ⟨0, Nat.lt_of_lt_of_le (Nat.lt_succ_self 0) bound⟩) = .C)
    (epsilon : ℝ) (top : Definition73LinePhaseConfiguration d M)
    {Q : Definition73GrowingHistoryPrefix d M 1 → ℝ≥0∞} (hQ : Measurable Q) :
    let index : Fin M.atomCount := ⟨0, Nat.lt_of_lt_of_le (Nat.lt_succ_self 0) bound⟩
    let owners := actualBottomOwnerPair schedule presentations index
    (∫⁻ history, Q history
      ∂backwardPrefixKernel schedule path presentations epsilon 1 bound top) =
      ∫⁻ output, Q (definition73GrowingHistoryAppend 0
        (backwardZeroHistory path
          (Function.update (Function.update top owners.1 output.2.1) owners.2 output.2.2),
          (actualTopOutputPair schedule presentations index top, output.1)))
        ∂reverseContactKernel d epsilon (actualTopOutputPair schedule presentations index top) := by
  dsimp only
  let index : Fin M.atomCount := ⟨0, Nat.lt_of_lt_of_le (Nat.lt_succ_self 0) bound⟩
  let T : ℝ × Definition73LinePhaseConfiguration d M → ℝ≥0∞ := fun step =>
    Q (definition73GrowingHistoryAppend 0
      (backwardZeroHistory path step.2,
        (actualTopOutputPair schedule presentations index top, step.1)))
  have hT : Measurable T :=
    hQ.comp ((measurable_definition73GrowingHistoryAppend 0).comp
      (((measurable_backwardZeroHistory path).comp measurable_snd).prodMk
        (measurable_const.prodMk measurable_fst)))
  rw [lintegral_backwardPrefix_one schedule path presentations bound epsilon top hQ]
  have law := lintegral_actualReverseLiveKernel_pair schedule path presentations index epsilon top hT
  have actualKind : M.atomKind (schedule.atomAt index) = .C := kind
  simpa only [actualKind, T] using law

end

end Boltzmann.Molecule.ActualFirstBackwardPair
