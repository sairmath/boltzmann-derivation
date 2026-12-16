module

public import Boltzmann.Molecule.Section14BackwardPrefixTwist
public import Boltzmann.Molecule.Section14BackwardFixedSpectators

/-!
# Proposition 14.2: cancel the last visited atom in the actual backward recursion

Retain every original bottom, every earlier output and time, and the last
signed time; forget only the last output pair. The unchanged actual prefix
and the pointwise two-free-top identity then cancel the changed C/O step.
Every other top line remains fixed. A parentless highest atom can be put
last by Section14LastAtomSchedule, making this the full history recursion.
No physical prescribed-flow or quotient-integral realization is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory BackwardPrefixSuccessor BackwardPrefixJoint
open FixedTopLiveLineSurface LiveLineJointReversal
open scoped ENNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- Keep the entire earlier history and the last signed time. -/
def section14PastWithLastTime {count : ℕ}
    (history : Definition73GrowingHistoryPrefix d M (count + 1)) :
    Definition73GrowingHistoryPrefix d M count × ℝ :=
  ((history.1, fun index => history.2 index.castSucc), (history.2 (Fin.last count)).2)

theorem measurable_section14PastWithLastTime (count : ℕ) :
    Measurable (section14PastWithLastTime (d := d) (M := M) (count := count)) := by
  unfold section14PastWithLastTime
  fun_prop

private theorem pastTime_append (count : ℕ)
    (past : Definition73GrowingHistoryPrefix d M count)
    (pair : PhasePoint d × PhasePoint d) (time : ℝ) :
    section14PastWithLastTime (definition73GrowingHistoryAppend count (past, (pair, time))) =
      (past, time) := by
  simp only [section14PastWithLastTime, definition73GrowingHistoryAppend,
    Fin.snoc_castSucc, Fin.snoc_last]

private theorem successor_pastTime
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)
    (epsilon : ℝ)
    (previous : Kernel (Definition73LinePhaseConfiguration d M)
      (Definition73GrowingHistoryPrefix d M index.val)) [IsSFiniteKernel previous]
    (top : Definition73LinePhaseConfiguration d M)
    {Phi : Definition73GrowingHistoryPrefix d M index.val × ℝ → ℝ≥0∞}
    (hPhi : Measurable Phi) :
    (∫⁻ history, Phi (section14PastWithLastTime history)
      ∂backwardPrefixSuccessor schedule path presentations index epsilon previous top) =
      ∫⁻ step, ∫⁻ past, Phi (past, step.1) ∂previous step.2
        ∂actualReverseLiveKernel schedule path presentations index epsilon top := by
  have htest : Measurable (fun pair : Definition73LinePhaseConfiguration d M ×
      Definition73GrowingHistoryPrefix d M (index.val + 1) =>
      Phi (section14PastWithLastTime pair.2)) :=
    hPhi.comp ((measurable_section14PastWithLastTime index.val).comp measurable_snd)
  rw [lintegral_backwardPrefixSuccessor schedule path presentations index epsilon previous top htest]
  simp only [pastTime_append]

private theorem reverse_step_average
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (current : M.Atom) (hd : 0 < d) {epsilon : ℝ} (positiveEpsilon : 0 < epsilon)
    (spectators : Spectators d
      (actualBottomOwnerPair schedule presentations (schedule.indexOf current)).1
      (actualBottomOwnerPair schedule presentations (schedule.indexOf current)).2)
    {Q : ℝ × Definition73LinePhaseConfiguration d M → ℝ≥0∞} (hQ : Measurable Q) :
    let index := schedule.indexOf current
    let owners := actualBottomOwnerPair schedule presentations index
    let distinct := actualBottomOwnerPair_distinct schedule path presentations index
    (∫⁻ top : PhasePoint d × PhasePoint d, ∫⁻ step, Q step
      ∂actualReverseLiveKernel schedule path presentations index epsilon
        (topState owners.1 owners.2 distinct top.2 spectators top.1)) =
      ∫⁻ top : PhasePoint d × PhasePoint d, ∫⁻ step, Q step
      ∂actualReverseLiveKernel (schedule.section14Twist current)
        (M.section14TwistAt_linePath path current)
        (fun atom => (presentations atom).section14Twist current) index epsilon
        (topState owners.1 owners.2 distinct top.2 spectators top.1) := by
  dsimp only
  let index := schedule.indexOf current
  let twisted := schedule.section14Twist current
  let twistedPath := M.section14TwistAt_linePath path current
  let twistedPresentations := fun atom => (presentations atom).section14Twist current
  have selected : schedule.atomAt index = current := schedule.atomAt_indexOf current
  have selectedTwisted : twisted.atomAt index = current := selected
  have averaged := section14_two_top_backward_fixed_spectators hd positiveEpsilon
    (actualBottomOwnerPair schedule presentations index).1
    (actualBottomOwnerPair schedule presentations index).2
    (actualBottomOwnerPair_distinct schedule path presentations index) spectators hQ
  cases kind : M.atomKind current with
  | C =>
      have originalKind : M.atomKind (schedule.atomAt index) = .C := selected ▸ kind
      have twistedKind : (M.section14TwistAt current).atomKind (twisted.atomAt index) = .O := by
        rw [selectedTwisted]
        dsimp only [RawIncidence.section14TwistAt]
        rw [ite_eq_left rfl, kind]
        rfl
      rw [actualReverseLiveKernel_of_C schedule path presentations index epsilon originalKind,
        actualReverseLiveKernel_of_O twisted twistedPath twistedPresentations index epsilon twistedKind]
      exact averaged
  | O =>
      have originalKind : M.atomKind (schedule.atomAt index) = .O := selected ▸ kind
      have twistedKind : (M.section14TwistAt current).atomKind (twisted.atomAt index) = .C := by
        rw [selectedTwisted]
        dsimp only [RawIncidence.section14TwistAt]
        rw [ite_eq_left rfl, kind]
        rfl
      rw [actualReverseLiveKernel_of_O schedule path presentations index epsilon originalKind,
        actualReverseLiveKernel_of_C twisted twistedPath twistedPresentations index epsilon twistedKind]
      exact averaged.symm

private theorem prefix_pastTime
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)
    (epsilon : ℝ) (top : Definition73LinePhaseConfiguration d M)
    {Phi : Definition73GrowingHistoryPrefix d M index.val × ℝ → ℝ≥0∞}
    (hPhi : Measurable Phi) :
    (∫⁻ history, Phi (section14PastWithLastTime history)
      ∂backwardPrefixKernel schedule path presentations epsilon (index.val + 1)
        (Nat.succ_le_of_lt index.isLt) top) =
      ∫⁻ step, ∫⁻ past, Phi (past, step.1)
        ∂backwardPrefixKernel schedule path presentations epsilon index.val
          (Nat.le_of_lt index.isLt) step.2
        ∂actualReverseLiveKernel schedule path presentations index epsilon top := by
  letI := isSFiniteKernel_backwardPrefixKernel (d := d)
    schedule path presentations epsilon index.val (Nat.le_of_lt index.isLt)
  rw [backwardPrefixKernel_succ]
  exact successor_pastTime schedule path presentations index epsilon _ top hPhi

private theorem twisted_prefix_pastTime
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (current : M.Atom)
    (epsilon : ℝ) (top : Definition73LinePhaseConfiguration d M)
    {Phi : Definition73GrowingHistoryPrefix d M (schedule.indexOf current).val × ℝ → ℝ≥0∞}
    (hPhi : Measurable Phi) :
    let index := schedule.indexOf current
    (∫⁻ history, Phi (section14PastWithLastTime history)
      ∂backwardPrefixKernel (schedule.section14Twist current)
        (M.section14TwistAt_linePath path current)
        (fun atom => (presentations atom).section14Twist current) epsilon (index.val + 1)
        (Nat.succ_le_of_lt index.isLt) top) =
      ∫⁻ step, ∫⁻ past, Phi (past, step.1)
        ∂backwardPrefixKernel schedule path presentations epsilon index.val
          (Nat.le_of_lt index.isLt) step.2
        ∂actualReverseLiveKernel (schedule.section14Twist current)
          (M.section14TwistAt_linePath path current)
          (fun atom => (presentations atom).section14Twist current) index epsilon top := by
  dsimp only
  refine (prefix_pastTime (schedule.section14Twist current)
    (M.section14TwistAt_linePath path current)
    (fun atom => (presentations atom).section14Twist current)
    (schedule.indexOf current) epsilon top hPhi).trans ?_
  apply lintegral_congr
  intro step
  have earlierLaw := section14_backward_prefix_before_twist (d := d)
    schedule path presentations current epsilon (schedule.indexOf current).val
    (Nat.le_of_lt (schedule.indexOf current).isLt) (le_refl _)
  exact congrArg (fun B : Kernel (Definition73LinePhaseConfiguration d M)
    (Definition73GrowingHistoryPrefix d M (schedule.indexOf current).val) =>
      ∫⁻ past, Phi (past, step.1) ∂B step.2) earlierLaw.symm

private theorem reverse_average_with_actual_past
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (current : M.Atom) (hd : 0 < d) {epsilon : ℝ} (positiveEpsilon : 0 < epsilon)
    (spectators : Spectators d
      (actualBottomOwnerPair schedule presentations (schedule.indexOf current)).1
      (actualBottomOwnerPair schedule presentations (schedule.indexOf current)).2)
    {Phi : Definition73GrowingHistoryPrefix d M (schedule.indexOf current).val × ℝ → ℝ≥0∞}
    (hPhi : Measurable Phi) :
    let index := schedule.indexOf current
    let owners := actualBottomOwnerPair schedule presentations index
    let distinct := actualBottomOwnerPair_distinct schedule path presentations index
    let B := backwardPrefixKernel (d := d) schedule path presentations epsilon index.val
      (Nat.le_of_lt index.isLt)
    (∫⁻ top : PhasePoint d × PhasePoint d, ∫⁻ step, ∫⁻ past, Phi (past, step.1) ∂B step.2
      ∂actualReverseLiveKernel schedule path presentations index epsilon
        (topState owners.1 owners.2 distinct top.2 spectators top.1)) =
      ∫⁻ top : PhasePoint d × PhasePoint d, ∫⁻ step, ∫⁻ past, Phi (past, step.1) ∂B step.2
      ∂actualReverseLiveKernel (schedule.section14Twist current)
        (M.section14TwistAt_linePath path current)
        (fun atom => (presentations atom).section14Twist current) index epsilon
        (topState owners.1 owners.2 distinct top.2 spectators top.1) := by
  dsimp only
  let index := schedule.indexOf current
  let B := backwardPrefixKernel (d := d) schedule path presentations epsilon index.val
    (Nat.le_of_lt index.isLt)
  letI : IsSFiniteKernel B :=
    isSFiniteKernel_backwardPrefixKernel schedule path presentations epsilon index.val _
  have measurableTest : Measurable (fun step : ℝ × Definition73LinePhaseConfiguration d M =>
      ∫⁻ past, Phi (past, step.1) ∂B step.2) := by
    have joint : Measurable (fun pair : (ℝ × Definition73LinePhaseConfiguration d M) ×
        Definition73GrowingHistoryPrefix d M index.val => Phi (pair.2, pair.1.1)) :=
      hPhi.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
    exact joint.lintegral_kernel_prod_right' (κ := B.comap Prod.snd measurable_snd)
  exact reverse_step_average schedule path presentations current hd positiveEpsilon
    spectators measurableTest

/-- The same actual backward prefix, including all old history, cancels
at the changed atom after both of its top phases are integrated. All
complementary original lines remain pointwise fixed. -/
theorem section14_backward_prefix_twist_two_top_average
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (current : M.Atom) (hd : 0 < d) {epsilon : ℝ} (positiveEpsilon : 0 < epsilon)
    (spectators : Spectators d
      (actualBottomOwnerPair schedule presentations (schedule.indexOf current)).1
      (actualBottomOwnerPair schedule presentations (schedule.indexOf current)).2)
    {Phi : Definition73GrowingHistoryPrefix d M (schedule.indexOf current).val × ℝ → ℝ≥0∞}
    (hPhi : Measurable Phi) :
    let index := schedule.indexOf current
    let owners := actualBottomOwnerPair schedule presentations index
    let distinct := actualBottomOwnerPair_distinct schedule path presentations index
    (∫⁻ top : PhasePoint d × PhasePoint d, ∫⁻ history : Definition73GrowingHistoryPrefix d M (index.val + 1),
      Phi (section14PastWithLastTime history)
        ∂backwardPrefixKernel schedule path presentations epsilon (index.val + 1)
          (Nat.succ_le_of_lt index.isLt)
          (topState owners.1 owners.2 distinct top.2 spectators top.1)) =
      ∫⁻ top : PhasePoint d × PhasePoint d, ∫⁻ history : Definition73GrowingHistoryPrefix d M (index.val + 1),
      Phi (section14PastWithLastTime history)
        ∂backwardPrefixKernel (schedule.section14Twist current)
          (M.section14TwistAt_linePath path current)
          (fun atom => (presentations atom).section14Twist current) epsilon (index.val + 1)
          (Nat.succ_le_of_lt index.isLt)
          (topState owners.1 owners.2 distinct top.2 spectators top.1) := by
  dsimp only
  let index := schedule.indexOf current
  let owners := actualBottomOwnerPair schedule presentations index
  let distinct := actualBottomOwnerPair_distinct schedule path presentations index
  have first := lintegral_congr (μ := (volume : Measure (PhasePoint d × PhasePoint d)))
    (fun top : PhasePoint d × PhasePoint d => prefix_pastTime
      schedule path presentations index epsilon
      (topState owners.1 owners.2 distinct top.2 spectators top.1) hPhi)
  have second := lintegral_congr (μ := (volume : Measure (PhasePoint d × PhasePoint d)))
    (fun top : PhasePoint d × PhasePoint d => twisted_prefix_pastTime
      schedule path presentations current epsilon
      (topState owners.1 owners.2 distinct top.2 spectators top.1) hPhi)
  exact first.trans ((reverse_average_with_actual_past schedule path presentations current
    hd positiveEpsilon spectators hPhi).trans second.symm)

end

end Boltzmann.Molecule
