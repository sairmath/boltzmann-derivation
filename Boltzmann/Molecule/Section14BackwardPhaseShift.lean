module

public import Boltzmann.Molecule.Section14LivePhaseShift
public import Boltzmann.Molecule.Definition73BackwardPrefixJoint

/-!
# The actual backward history under a common root phase translation

Translate every original bottom and recorded output phase while keeping
every atom clock. Induction on the existing backward recursion proves the
map identity at every supplied top configuration. The successor uses the
proved C/O live-line law. This is needed to localize the original joint
source limit at the single root before (14.28)/P6.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory BackwardPrefixJoint
open BackwardPrefixBase BackwardPrefixSuccessor
open scoped ENNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The common root phase translation on the existing complete
original history, retaining all bottom and past output coordinates. -/
def section14HistoryPhaseShift (count : ℕ) (offset : PhasePoint d)
    (history : Definition73GrowingHistoryPrefix d M count) :
    Definition73GrowingHistoryPrefix d M count :=
  (fun edge => (· + offset) (history.1 edge),
    fun index => (((· + offset) (history.2 index).1.1,
      (· + offset) (history.2 index).1.2), (history.2 index).2))

theorem measurable_section14HistoryPhaseShift (count : ℕ) (offset : PhasePoint d) :
    Measurable (section14HistoryPhaseShift (d := d) (M := M) count offset) := by
  unfold section14HistoryPhaseShift
  fun_prop

private theorem append_shift (count : ℕ) (offset : PhasePoint d)
    (past : Definition73GrowingHistoryPrefix d M count)
    (pair : PhasePoint d × PhasePoint d) (time : ℝ) :
    section14HistoryPhaseShift (count + 1) offset
        (definition73GrowingHistoryAppend count (past, (pair, time))) =
      definition73GrowingHistoryAppend count (section14HistoryPhaseShift count offset past,
        (((· + offset) pair.1, (· + offset) pair.2),
          time)) := by
  apply Prod.ext
  · rfl
  · funext index
    refine Fin.lastCases ?_ (fun earlier => ?_) index
    · simp only [section14HistoryPhaseShift, definition73GrowingHistoryAppend, Fin.snoc_last]
    · simp only [section14HistoryPhaseShift, definition73GrowingHistoryAppend, Fin.snoc_castSucc]

private theorem map_successor
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)
    (epsilon : ℝ) (offset : PhasePoint d)
    (previous : Kernel (Definition73LinePhaseConfiguration d M)
      (Definition73GrowingHistoryPrefix d M index.val)) [IsSFiniteKernel previous]
    (previousLaw : ∀ input,
      (previous input).map (section14HistoryPhaseShift index.val offset) =
        previous (fun line => (· + offset) (input line)))
    (input : Definition73LinePhaseConfiguration d M) :
    (backwardPrefixSuccessor schedule path presentations index epsilon previous input).map
        (section14HistoryPhaseShift (index.val + 1) offset) =
      backwardPrefixSuccessor schedule path presentations index epsilon previous
        (fun line => (· + offset) (input line)) := by
  let shifted : Definition73LinePhaseConfiguration d M :=
    fun line => (· + offset) (input line)
  let stepShift : ℝ × Definition73LinePhaseConfiguration d M →
      ℝ × Definition73LinePhaseConfiguration d M := fun step =>
    (step.1, fun line => (· + offset) (step.2 line))
  have stepMeas : Measurable stepShift := by
    dsimp only [stepShift]
    fun_prop
  apply Measure.ext_of_lintegral _
  intro Q hQ
  rw [lintegral_map hQ (measurable_section14HistoryPhaseShift _ offset)]
  have left := lintegral_backwardPrefixSuccessor schedule path presentations index epsilon previous input
    (Q := fun pair => Q (section14HistoryPhaseShift (index.val + 1) offset pair.2))
    (hQ.comp ((measurable_section14HistoryPhaseShift _ offset).comp measurable_snd))
  have right := lintegral_backwardPrefixSuccessor schedule path presentations index epsilon previous shifted
    (Q := fun pair => Q pair.2) (hQ.comp measurable_snd)
  rw [left, right]
  let F : ℝ × Definition73LinePhaseConfiguration d M → ℝ≥0∞ := fun step =>
    ∫⁻ past, Q (definition73GrowingHistoryAppend index.val
      (past, (actualTopOutputPair schedule presentations index shifted, step.1))) ∂previous step.2
  have hF : Measurable F := by
    have joint : Measurable (fun pair : (ℝ × Definition73LinePhaseConfiguration d M) ×
        Definition73GrowingHistoryPrefix d M index.val =>
        Q (definition73GrowingHistoryAppend index.val
          (pair.2, (actualTopOutputPair schedule presentations index shifted, pair.1.1)))) :=
      hQ.comp ((measurable_definition73GrowingHistoryAppend index.val).comp
        (measurable_snd.prodMk (measurable_const.prodMk (measurable_fst.comp measurable_fst))))
    exact joint.lintegral_kernel_prod_right' (κ := previous.comap Prod.snd measurable_snd)
  have stepLaw := section14_actualReverseLiveKernel_phaseShift schedule path presentations index
    epsilon offset input
  change (actualReverseLiveKernel schedule path presentations index epsilon input).map stepShift =
    actualReverseLiveKernel schedule path presentations index epsilon shifted at stepLaw
  change _ = ∫⁻ step, F step ∂actualReverseLiveKernel schedule path presentations index epsilon shifted
  rw [← stepLaw, lintegral_map hF stepMeas]
  apply lintegral_congr
  intro step
  dsimp only [F, stepShift]
  rw [← previousLaw step.2]
  have appended : Measurable (fun past : Definition73GrowingHistoryPrefix d M index.val =>
      Q (definition73GrowingHistoryAppend index.val
        (past, (actualTopOutputPair schedule presentations index shifted, step.1)))) :=
    hQ.comp ((measurable_definition73GrowingHistoryAppend index.val).comp
      (measurable_id.prodMk measurable_const))
  rw [lintegral_map appended (measurable_section14HistoryPhaseShift _ offset)]
  apply lintegral_congr
  intro past
  apply congrArg Q
  exact append_shift index.val offset past (actualTopOutputPair schedule presentations index input) step.1

/-- The original finite backward recursion transports at every top
configuration, with the whole original history and exact coefficient one. -/
theorem section14_backwardPrefixKernel_phaseShift
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (offset : PhasePoint d) (count : ℕ) (bound : count ≤ M.atomCount)
    (input : Definition73LinePhaseConfiguration d M) :
    (backwardPrefixKernel schedule path presentations epsilon count bound input).map
        (section14HistoryPhaseShift count offset) =
      backwardPrefixKernel schedule path presentations epsilon count bound
        (fun line => (· + offset) (input line)) := by
  revert bound input
  induction count with
  | zero =>
      intro bound input
      change (Measure.dirac (backwardZeroHistory path input)).map (section14HistoryPhaseShift 0 offset) =
        Measure.dirac (backwardZeroHistory path (fun line => (· + offset) (input line)))
      rw [Measure.map_dirac' (measurable_section14HistoryPhaseShift 0 offset)]
      apply congrArg Measure.dirac
      apply Prod.ext
      · rfl
      · funext index
        exact Fin.elim0 index
  | succ count ih =>
      intro bound input
      rw [backwardPrefixKernel_succ]
      letI := isSFiniteKernel_backwardPrefixKernel (d := d) schedule path presentations epsilon count
        (Nat.le_trans (Nat.le_succ count) bound)
      exact map_successor schedule path presentations
        ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) bound⟩ epsilon offset
        (backwardPrefixKernel schedule path presentations epsilon count
          (Nat.le_trans (Nat.le_succ count) bound))
        (ih (Nat.le_trans (Nat.le_succ count) bound)) input

end
end Boltzmann.Molecule
