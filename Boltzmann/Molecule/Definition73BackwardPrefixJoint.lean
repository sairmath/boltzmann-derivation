module

public import Boltzmann.Molecule.Definition73BackwardPrefixBase
public import Boltzmann.Molecule.Definition73BackwardPrefixSuccessor
public import Boltzmann.Molecule.Definition73PastHistoryJointReversal
public import Boltzmann.Molecule.Definition73GrowingPrefixForwardJoint

/-!
# Constructed backward kernels for the actual growing histories

Locked source: Definition 7.3, (7.3)--(7.4), Proposition 7.5 and Remark 7.7,
printed pages 64--67. The backward prefix is constructed by finite recursion
on the SAME original atom schedule. Count zero reconstructs the original
bottom tuple through its exact line equivalence. Each successor uses the
actual C reverse or O unchanged-time law, retains the current top, recovers
the previous live state, and appends the actual ordered output and time to
the complete earlier history.

S-finiteness is proved inductively for the actual constructed kernels;
no nonzero/unit mass or desired joint identity is stored in their definition.
The proved full JOINT reconstruction identifies the EXISTING forward prefix
source, from original bottom volume, with native all-line volume followed
by this constructed backward kernel. All bottom labels and all past
outputs/times are kept, including atom-free lines. This is not a fixed-input
density, a physical prescription theorem, unrestricted Delta or cut gluing.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.BackwardPrefixJoint

open Classical MeasureTheory ProbabilityTheory
open LiveLineJointReversal BackwardPrefixBase
open BackwardPrefixSuccessor PastHistoryJointReversal
open GrowingPrefixForwardJoint
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

local notation "Lines" => Definition73LinePhaseConfiguration d M

/-- Finite recursion on the original bounded schedule. No distributional
identity is assumed or used to choose any step of the backward kernel. -/
def backwardPrefixKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    (count : ℕ) → count ≤ M.atomCount →
      Kernel Lines (Definition73GrowingHistoryPrefix d M count)
  | 0, _ => backwardPrefixZero hpath
  | count + 1, hcount =>
      backwardPrefixSuccessor schedule hpath presentations
        ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) hcount⟩ epsilon
          (backwardPrefixKernel schedule hpath presentations epsilon count
            (Nat.le_trans (Nat.le_succ count) hcount))

theorem backwardPrefixKernel_zero
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (hzero : 0 ≤ M.atomCount) :
    backwardPrefixKernel (d := d) schedule hpath presentations epsilon 0 hzero =
      backwardPrefixZero hpath := rfl

theorem backwardPrefixKernel_succ
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (count : ℕ) (hcount : count + 1 ≤ M.atomCount) :
    backwardPrefixKernel (d := d) schedule hpath presentations epsilon (count + 1) hcount =
      backwardPrefixSuccessor schedule hpath presentations
        ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) hcount⟩ epsilon
          (backwardPrefixKernel schedule hpath presentations epsilon count
            (Nat.le_trans (Nat.le_succ count) hcount)) := rfl

/-- Actual s-finiteness propagates from the deterministic original-bottom
base through every real contact/history composition. No Markov assumption. -/
theorem isSFiniteKernel_backwardPrefixKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (count : ℕ) (hcount : count ≤ M.atomCount) :
    IsSFiniteKernel (backwardPrefixKernel (d := d)
      schedule hpath presentations epsilon count hcount) := by
  revert hcount
  induction count with
  | zero =>
    intro hcount
    rw [backwardPrefixKernel_zero]
    exact isSFiniteKernel_backwardPrefixZero hpath
  | succ count ih =>
    intro hcount
    rw [backwardPrefixKernel_succ]
    letI := ih (Nat.le_trans (Nat.le_succ count) hcount)
    exact isSFiniteKernel_backwardPrefixSuccessor schedule hpath presentations _ epsilon _

/-- Lift the SAME joint test through the actual next atom's original kind,
retaining the ENTIRE previous history at its recovered previous live state.
The C positivity conditions are exactly those of the proved contact reversal;
O does not reverse its clock. -/
theorem lintegral_actualAtomPastHistory_reversal
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)
    (B : Kernel Lines (Definition73GrowingHistoryPrefix d M index.val)) [IsSFiniteKernel B]
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Phi : (ℝ × (Lines × Lines)) × Definition73GrowingHistoryPrefix d M index.val → ℝ≥0∞}
    (hPhi : Measurable Phi) :
    let owners := actualBottomOwnerPair schedule presentations index
    let distinct := actualBottomOwnerPair_distinct schedule hpath presentations index
    (∫⁻ previous : Lines, ∫⁻ history, ∫⁻ output,
        Phi ((output.1, (previous, output.2)), history)
          ∂forwardLiveLineKernel owners.1 owners.2 distinct
            (M.atomKind (schedule.atomAt index)) epsilon previous ∂B previous) =
      ∫⁻ top : Lines, ∫⁻ output, ∫⁻ history,
        Phi ((output.1, (output.2, top)), history)
          ∂B output.2 ∂actualReverseLiveKernel schedule hpath presentations index epsilon top := by
  dsimp only
  cases kindEq : M.atomKind (schedule.atomAt index) with
  | C =>
    rw [actualReverseLiveKernel_of_C schedule hpath presentations index epsilon kindEq]
    exact lintegral_collisionLiveLine_pastHistory _ _ _ B hd he hPhi
  | O =>
    rw [actualReverseLiveKernel_of_O schedule hpath presentations index epsilon kindEq]
    exact lintegral_overlapLiveLine_pastHistory _ _ _ B epsilon volume hPhi

/-- Exact full JOINT backward reconstruction of the EXISTING actual prefix
source at every bounded count. The right-hand kernel is the explicit finite
recursion above, not a supplied marginal or disintegration certificate.
Every original bottom label and every visited ordered output/time remain
in the SAME history paired with the actual live reader. -/
theorem actualPrefixMeasure_joint_eq_backwardPrefixKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (count : ℕ) (hcount : count ≤ M.atomCount) :
    (actualPrefixMeasure (d := d) schedule hpath presentations epsilon count hcount).map
        (fun history : Definition73GrowingHistoryPrefix d M count =>
          (schedule.definition73GrowingLivePhaseReader hpath presentations count hcount history,
            history)) =
      (volume : Measure Lines) ⊗ₘ
        backwardPrefixKernel schedule hpath presentations epsilon count hcount := by
  letI : SigmaFinite (volume : Measure Lines) := by
    change SigmaFinite (Measure.pi fun _ : M.Line => (volume : Measure (PhasePoint d)))
    exact Measure.pi.sigmaFinite _
  revert hcount
  induction count with
  | zero =>
    intro hcount
    exact actualZeroHistoryMeasure_joint_eq_backwardPrefixZero
      schedule hpath presentations epsilon hcount
  | succ count ih =>
    intro hcount
    let index : Fin M.atomCount :=
      ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) hcount⟩
    let B := backwardPrefixKernel (d := d) schedule hpath presentations epsilon count
      (Nat.le_trans (Nat.le_succ count) hcount)
    letI : IsSFiniteKernel B :=
      isSFiniteKernel_backwardPrefixKernel schedule hpath presentations epsilon count _
    have hjoint := ih (Nat.le_trans (Nat.le_succ count) hcount)
    rw [backwardPrefixKernel_succ]
    apply Measure.ext_of_lintegral _
    intro Q hQ
    have hgraph : Measurable (fun history : Definition73GrowingHistoryPrefix d M (count + 1) =>
        (schedule.definition73GrowingLivePhaseReader hpath presentations (count + 1) hcount history,
          history)) :=
      (schedule.measurable_definition73GrowingLivePhaseReader
        hpath presentations (count + 1) hcount).prodMk measurable_id
    rw [lintegral_map hQ hgraph]
    rw [lintegral_actualPrefixMeasure_succ_of_joint
      schedule hpath presentations index epsilon B hjoint hQ]
    rw [lintegral_nativeJoint_backwardPrefixSuccessor
      schedule hpath presentations index epsilon B hQ]
    let Phi : (ℝ × (Lines × Lines)) ×
        Definition73GrowingHistoryPrefix d M index.val → ℝ≥0∞ := fun data =>
      Q (data.1.2.2, definition73GrowingHistoryAppend index.val
        (data.2, (actualTopOutputPair schedule presentations index data.1.2.2, data.1.1)))
    have hPhi : Measurable Phi := by
      have htop : Measurable (fun data : (ℝ × (Lines × Lines)) ×
          Definition73GrowingHistoryPrefix d M index.val => data.1.2.2) := by fun_prop
      have htime : Measurable (fun data : (ℝ × (Lines × Lines)) ×
          Definition73GrowingHistoryPrefix d M index.val => data.1.1) := by fun_prop
      exact hQ.comp (htop.prodMk
        ((measurable_definition73GrowingHistoryAppend index.val).comp
          (measurable_snd.prodMk
            (((measurable_actualTopOutputPair schedule presentations index).comp htop).prodMk
              htime))))
    exact lintegral_actualAtomPastHistory_reversal
      schedule hpath presentations index B hd he hPhi

end

end Boltzmann.Molecule.BackwardPrefixJoint
