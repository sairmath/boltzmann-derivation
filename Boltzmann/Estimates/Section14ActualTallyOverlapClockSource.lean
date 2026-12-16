module

public import Boltzmann.Estimates.Section14ActualTallyRawSource
public import Boltzmann.Estimates.Section14PhysicalActualTallyRawSource
public import Boltzmann.Molecule.Definition73GrowingHistoryTimeCovariance
public import Boltzmann.Molecule.Definition73OverlapClockKernel
public import Boltzmann.Molecule.ActualTwoSidedUnionClassSource

/-!
# The actual full tally source with all O clocks deferred

The complete physical tally source needed by 14.28 is the same original
raw-boundary source at every supplied BOTTOM. Construct a genuine finite
history source using the unchanged collision steps, while each O step
copies its own original incoming ordered phase pair. Its intermediate zero
clock is a coordinate scaffold, with no contact or chronology assertion.

An independently constructed finite word then draws every O clock from
its actual radial law weighted by exactly one incoming flux, and restores
that signed clock at its literal original index. The newest clock acts
first. Past-clock covariance of the genuine next step, unchanged causal
incoming readers under append, and Tonelli prove the finite whole-source
identity. Neither future killing mass nor phase correlations are removed.

The same actual collision source supplies the correlated seed of every
original BOTTOM and every actual C ordered output and signed clock. An
independently constructed finite causal replay restores all O phase copies
from this seed. A proved source AE readback identifies the full ghost law
with this seeded copy fiber before the original O clocks are restored.

The genuine original union-class translated Dirac fibers now act at the
actual selected free anchors of this SAME correlated seed. Pointwise
O-only causal constancy proves their complete class restoration law,
keeping selected, retained, untouched and fixed coordinates unchanged.
The actual physical consumer carries the original Gaussian/layerBeta/V
and speed-weighted mixed Q and case mask under its original root marginal.

The original terminal inverse charts restore every edge phase and atom
time before the arbitrary full observable. This consumes the SAME complete
actual tally source, including non-singleton cuts and empty leaves. There
is no independent phase-root volume, normalization, caller source-law
premise or exceptional-fiber transfer. All dimensions and real radii are
allowed. Chronological/window restrictions remain inside the complete Q.

This is the actual C/O source transport needed before class-copy/native
cut composition. It does not itself identify the terminal native gain word
or prove 14.28, signed T/TError budgets, or positive Proposition 6.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ActualTallyOverlapClockSource

open Classical MeasureTheory ProbabilityTheory
open GrowingHistoryTimeCovariance OverlapClockKernel
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private def takePrefix {total : ℕ} (count : ℕ) (bound : count ≤ total)
    (history : Definition73GrowingHistoryPrefix d M total) :
    Definition73GrowingHistoryPrefix d M count :=
  (history.1, fun index => history.2 (Fin.castLE bound index))

private theorem measurable_takePrefix {total : ℕ} (count : ℕ) (bound : count ≤ total) :
    Measurable (takePrefix (d := d) (M := M) count bound) := by
  apply Measurable.prodMk measurable_fst
  exact Measurable.of_eval fun index =>
    (measurable_pi_apply (Fin.castLE bound index)).comp measurable_snd

private def rememberedIncoming
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (total : ℕ) (bound : total ≤ M.atomCount)
    (index : Fin total) (history : Definition73GrowingHistoryPrefix d M total) :
    PhasePoint d × PhasePoint d :=
  schedule.definition73CausalHistoryIncomingPhasePair path p
    ⟨index.val, lt_of_lt_of_le index.isLt bound⟩
    (definition73GrowingHistoryPhaseProjection index.val
      (takePrefix index.val (Nat.le_of_lt index.isLt) history))

private theorem measurable_rememberedIncoming
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (total : ℕ) (bound : total ≤ M.atomCount)
    (index : Fin total) :
    Measurable (rememberedIncoming (d := d) schedule path p total bound index) :=
  (schedule.measurable_definition73CausalHistoryIncomingPhasePair path p
    ⟨index.val, lt_of_lt_of_le index.isLt bound⟩).comp
    ((measurable_definition73GrowingHistoryPhaseProjection index.val).comp
      (measurable_takePrefix index.val (Nat.le_of_lt index.isLt)))

private def pastClockKernel
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (total : ℕ) (bound : total ≤ M.atomCount) (index : Fin total) :
    Kernel (Definition73GrowingHistoryPrefix d M total)
      (Definition73GrowingHistoryPrefix d M total) :=
  if M.atomKind (schedule.atomAt ⟨index.val, lt_of_lt_of_le index.isLt bound⟩) = .O then
    (Kernel.id ×ₖ (overlapClockKernel d).comap
      (fun history => (epsilon, rememberedIncoming schedule path p total bound index history))
      (measurable_const.prodMk (measurable_rememberedIncoming schedule path p total bound index))).map
      (fun pair => pastClockReplace index pair.2 pair.1)
  else Kernel.id

private theorem pastClockKernel_sfinite
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (total : ℕ) (bound : total ≤ M.atomCount) (index : Fin total) :
    IsSFiniteKernel (pastClockKernel (d := d) schedule path p epsilon total bound index) := by
  letI := isSFiniteKernel_overlapClockKernel d
  unfold pastClockKernel
  split_ifs <;> infer_instance

-- Restore the newest O clock first, then the earlier O clocks. This order
-- matches the finite source induction without an extra interchange of clocks.
private def deferredClockWord
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (total : ℕ) (bound : total ≤ M.atomCount) :
    (count : ℕ) → count ≤ total →
      Kernel (Definition73GrowingHistoryPrefix d M total)
        (Definition73GrowingHistoryPrefix d M total)
  | 0, _ => Kernel.id
  | count + 1, hcount =>
      deferredClockWord schedule path p epsilon total bound count (by omega) ∘ₖ
        pastClockKernel schedule path p epsilon total bound ⟨count, by omega⟩

private theorem deferredClockWord_sfinite
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (total : ℕ) (bound : total ≤ M.atomCount) (count : ℕ) (hcount : count ≤ total) :
    IsSFiniteKernel (deferredClockWord (d := d) schedule path p epsilon total bound count hcount) := by
  revert hcount
  induction count with
  | zero => intro hcount; dsimp only [deferredClockWord]; infer_instance
  | succ count ih =>
      intro hcount
      letI := ih (by omega)
      letI := pastClockKernel_sfinite (d := d) schedule path p epsilon total bound ⟨count, by omega⟩
      dsimp only [deferredClockWord]
      infer_instance

private def clocklessStep
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount) (epsilon : ℝ) :
    Kernel (Definition73GrowingHistoryPrefix d M index.val)
      (Definition73GrowingHistoryPrefix d M (index.val + 1)) :=
  if M.atomKind (schedule.atomAt index) = .O then
    Kernel.deterministic
      (fun history => definition73GrowingHistoryAppend index.val
        (history, (schedule.definition73CausalHistoryIncomingPhasePair path p index
          (definition73GrowingHistoryPhaseProjection index.val history), 0)))
      ((measurable_definition73GrowingHistoryAppend index.val).comp
        (measurable_id.prodMk
          (((schedule.measurable_definition73CausalHistoryIncomingPhasePair path p index).comp
            (measurable_definition73GrowingHistoryPhaseProjection index.val)).prodMk measurable_const)))
  else schedule.definition73GrowingHistoryStepKernel path p index epsilon

private def clocklessPrefix
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    (count : ℕ) → count ≤ M.atomCount →
      Kernel (Definition73BottomEndPhaseConfiguration d M)
        (Definition73GrowingHistoryPrefix d M count)
  | 0, _ => Kernel.deterministic
      (fun bottom => (bottom, fun index : Fin 0 => Fin.elim0 index))
      (measurable_id.prodMk measurable_const)
  | count + 1, bound =>
      clocklessStep schedule path p ⟨count, by omega⟩ epsilon ∘ₖ
        clocklessPrefix schedule path p epsilon count (by omega)

private theorem takePrefix_append {total : ℕ} (count : ℕ) (bound : count ≤ total)
    (history : Definition73GrowingHistoryPrefix d M total)
    (output : Definition73LocalPhaseTimeOutput d) :
    takePrefix count (bound.trans (Nat.le_succ total))
        (definition73GrowingHistoryAppend total (history, output)) =
      takePrefix count bound history := by
  apply Prod.ext
  · rfl
  · funext index
    change Fin.snoc (α := fun _ => Definition73LocalPhaseTimeOutput d) history.2 output
        (Fin.castLE (bound.trans (Nat.le_succ total)) index) =
      history.2 (Fin.castLE bound index)
    have same : Fin.castLE (bound.trans (Nat.le_succ total)) index =
        (Fin.castLE bound index).castSucc := rfl
    rw [same, Fin.snoc_castSucc]

private theorem rememberedIncoming_append
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (total : ℕ)
    (bound : total + 1 ≤ M.atomCount) (index : Fin total)
    (history : Definition73GrowingHistoryPrefix d M total)
    (output : Definition73LocalPhaseTimeOutput d) :
    rememberedIncoming schedule path p (total + 1) bound index.castSucc
        (definition73GrowingHistoryAppend total (history, output)) =
      rememberedIncoming schedule path p total (by omega) index history := by
  unfold rememberedIncoming
  simp only [Fin.val_castSucc]
  rw [takePrefix_append index.val (Nat.le_of_lt index.isLt)]

private theorem lintegral_pastClockKernel
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (total : ℕ) (bound : total ≤ M.atomCount) (index : Fin total)
    (kind : M.atomKind (schedule.atomAt ⟨index.val, lt_of_lt_of_le index.isLt bound⟩) = .O)
    (history : Definition73GrowingHistoryPrefix d M total)
    {Q : Definition73GrowingHistoryPrefix d M total → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ later, Q later ∂pastClockKernel schedule path p epsilon total bound index history) =
      ∫⁻ time, Q (pastClockReplace index time history)
        ∂overlapClockKernel d (epsilon, rememberedIncoming schedule path p total bound index history) := by
  letI := isSFiniteKernel_overlapClockKernel d
  have hm : Measurable (fun pair : Definition73GrowingHistoryPrefix d M total × ℝ =>
      pastClockReplace index pair.2 pair.1) :=
    (measurable_pastClockReplace_joint index).comp (measurable_snd.prodMk measurable_fst)
  let clock := (overlapClockKernel d).comap
    (fun history : Definition73GrowingHistoryPrefix d M total =>
      (epsilon, rememberedIncoming schedule path p total bound index history))
    (measurable_const.prodMk (measurable_rememberedIncoming schedule path p total bound index))
  rw [pastClockKernel, ite_eq_left kind, Kernel.lintegral_map _ hm history hQ]
  exact Kernel.lintegral_id_prod (hQ.comp hm) clock history

private theorem clocklessStep_sfinite
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount) (epsilon : ℝ) :
    IsSFiniteKernel (clocklessStep (d := d) schedule path p index epsilon) := by
  unfold clocklessStep
  split_ifs
  · infer_instance
  · exact schedule.isSFiniteKernel_definition73GrowingHistoryStepKernel path p index epsilon

private theorem clocklessPrefix_sfinite
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (count : ℕ) (bound : count ≤ M.atomCount) :
    IsSFiniteKernel (clocklessPrefix (d := d) schedule path p epsilon count bound) := by
  revert bound
  induction count with
  | zero => intro bound; dsimp only [clocklessPrefix]; infer_instance
  | succ count ih =>
      intro bound
      letI := ih (by omega)
      letI := clocklessStep_sfinite (d := d) schedule path p ⟨count, by omega⟩ epsilon
      dsimp only [clocklessPrefix]
      infer_instance

private theorem trueStep_commutes_pastClock
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (next : Fin M.atomCount) (epsilon : ℝ)
    (index : Fin next.val) :
    schedule.definition73GrowingHistoryStepKernel (d := d) path p next epsilon ∘ₖ
        pastClockKernel schedule path p epsilon next.val (Nat.le_of_lt next.isLt) index =
      pastClockKernel schedule path p epsilon (next.val + 1) (by omega) index.castSucc ∘ₖ
        schedule.definition73GrowingHistoryStepKernel path p next epsilon := by
  letI := isSFiniteKernel_overlapClockKernel d
  let oldBound : next.val ≤ M.atomCount := Nat.le_of_lt next.isLt
  let newBound : next.val + 1 ≤ M.atomCount := by omega
  let step := schedule.definition73GrowingHistoryStepKernel (d := d) path p next epsilon
  let oldClock := pastClockKernel (d := d) schedule path p epsilon next.val oldBound index
  let newClock := pastClockKernel (d := d) schedule path p epsilon (next.val + 1) newBound index.castSucc
  letI : IsSFiniteKernel step := schedule.isSFiniteKernel_definition73GrowingHistoryStepKernel
    path p next epsilon
  letI : IsSFiniteKernel oldClock := pastClockKernel_sfinite schedule path p epsilon next.val oldBound index
  letI : IsSFiniteKernel newClock := pastClockKernel_sfinite schedule path p epsilon
    (next.val + 1) newBound index.castSucc
  by_cases kind : M.atomKind
      (schedule.atomAt ⟨index.val, lt_of_lt_of_le index.isLt oldBound⟩) = .O
  · have newKind : M.atomKind (schedule.atomAt
        ⟨index.castSucc.val, lt_of_lt_of_le index.castSucc.isLt newBound⟩) = .O := kind
    apply Kernel.ext
    intro history
    apply Measure.ext_of_lintegral
    intro Q hQ
    rw [Kernel.lintegral_comp _ _ _ hQ, Kernel.lintegral_comp _ _ _ hQ]
    have oldFormula := lintegral_pastClockKernel schedule path p epsilon next.val oldBound index
      kind history (hQ.lintegral_kernel (κ := step))
    refine oldFormula.trans ?_
    let clock := overlapClockKernel d
      (epsilon, rememberedIncoming schedule path p next.val oldBound index history)
    let test := fun pair : Definition73GrowingHistoryPrefix d M (next.val + 1) × ℝ =>
      Q (pastClockReplace index.castSucc pair.2 pair.1)
    have htest : Measurable test := hQ.comp
      ((measurable_pastClockReplace_joint index.castSucc).comp
        (measurable_snd.prodMk measurable_fst))
    have innerMeas : Measurable (fun later : Definition73GrowingHistoryPrefix d M (next.val + 1) =>
        ∫⁻ time, Q (pastClockReplace index.castSucc time later) ∂clock) :=
      htest.lintegral_prod_right'
    have sourceProfile : Measurable
        (fun later : Definition73GrowingHistoryPrefix d M (next.val + 1) =>
          ∫⁻ result, Q result ∂newClock later) := hQ.lintegral_kernel
    have happend : Measurable (fun output : Definition73LocalPhaseTimeOutput d =>
        definition73GrowingHistoryAppend next.val (history, output)) :=
      (measurable_definition73GrowingHistoryAppend next.val).comp
        (measurable_const.prodMk measurable_id)
    calc
      _ = ∫⁻ time, ∫⁻ later, Q (pastClockReplace index.castSucc time later)
          ∂step history ∂clock := by
        apply lintegral_congr
        intro time
        have law := growingHistoryStepKernel_pastClockReplace schedule path p next epsilon index time history
        rw [law, lintegral_map hQ (measurable_pastClockReplace index.castSucc time)]
      _ = ∫⁻ later, ∫⁻ time, Q (pastClockReplace index.castSucc time later)
          ∂clock ∂step history := (lintegral_lintegral_swap htest.aemeasurable).symm
      _ = _ := by
        change (∫⁻ later, (∫⁻ time, Q (pastClockReplace index.castSucc time later) ∂clock)
          ∂schedule.definition73GrowingHistoryStepKernel path p next epsilon history) =
          ∫⁻ later, (∫⁻ result, Q result ∂newClock later)
            ∂schedule.definition73GrowingHistoryStepKernel path p next epsilon history
        rw [schedule.definition73GrowingHistoryStepKernel_apply,
          lintegral_map innerMeas happend, lintegral_map sourceProfile happend]
        apply lintegral_congr
        intro output
        have formula := lintegral_pastClockKernel schedule path p epsilon (next.val + 1) newBound
          index.castSucc newKind (definition73GrowingHistoryAppend next.val (history, output)) hQ
        rw [rememberedIncoming_append schedule path p next.val newBound index history output] at formula
        exact formula.symm
  · have newKind : M.atomKind (schedule.atomAt
        ⟨index.castSucc.val, lt_of_lt_of_le index.castSucc.isLt newBound⟩) ≠ .O := kind
    simp only [pastClockKernel, ite_eq_right kind, ite_eq_right newKind, Kernel.comp_id, Kernel.id_comp]

private theorem takePrefix_self {total : ℕ}
    (history : Definition73GrowingHistoryPrefix d M total) :
    takePrefix total le_rfl history = history := by
  apply Prod.ext
  · rfl
  · funext index; rfl

private theorem rememberedIncoming_append_last
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (next : Fin M.atomCount)
    (history : Definition73GrowingHistoryPrefix d M next.val)
    (output : Definition73LocalPhaseTimeOutput d) :
    rememberedIncoming schedule path p (next.val + 1) (by omega) (Fin.last next.val)
        (definition73GrowingHistoryAppend next.val (history, output)) =
      schedule.definition73CausalHistoryIncomingPhasePair path p next
        (definition73GrowingHistoryPhaseProjection next.val history) := by
  unfold rememberedIncoming
  simp only [Fin.val_last]
  rw [takePrefix_append next.val le_rfl, takePrefix_self]

private theorem trueStep_eq_lastClock_after_clockless
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (next : Fin M.atomCount) (epsilon : ℝ) :
    schedule.definition73GrowingHistoryStepKernel (d := d) path p next epsilon =
      pastClockKernel schedule path p epsilon (next.val + 1) (by omega) (Fin.last next.val) ∘ₖ
        clocklessStep schedule path p next epsilon := by
  let newBound : next.val + 1 ≤ M.atomCount := by omega
  let lastClock := pastClockKernel (d := d) schedule path p epsilon
    (next.val + 1) newBound (Fin.last next.val)
  letI : IsSFiniteKernel lastClock := pastClockKernel_sfinite schedule path p epsilon
    (next.val + 1) newBound (Fin.last next.val)
  letI := clocklessStep_sfinite (d := d) schedule path p next epsilon
  by_cases kind : M.atomKind (schedule.atomAt next) = .O
  · have lastKind : M.atomKind (schedule.atomAt
        ⟨(Fin.last next.val).val, lt_of_lt_of_le (Fin.last next.val).isLt newBound⟩) = .O := kind
    apply Kernel.ext
    intro history
    apply Measure.ext_of_lintegral
    intro Q hQ
    let incoming := schedule.definition73CausalHistoryIncomingPhasePair path p next
      (definition73GrowingHistoryPhaseProjection next.val history)
    let seed := definition73GrowingHistoryAppend next.val (history, (incoming, (0 : ℝ)))
    have happend : Measurable (fun output : Definition73LocalPhaseTimeOutput d =>
        definition73GrowingHistoryAppend next.val (history, output)) :=
      (measurable_definition73GrowingHistoryAppend next.val).comp
        (measurable_const.prodMk measurable_id)
    have localLaw : schedule.definition73GrowingHistoryLocalKernel path p next epsilon history =
        definition73PhaseTimeRegularContactKernel d .O (epsilon, incoming) := by
      simp only [RawIncidence.Definition73AtomLinearization.definition73GrowingHistoryLocalKernel,
        Kernel.comap_apply, RawIncidence.Definition73AtomLinearization.definition73CausalHistoryPrefixKernel,
        kind]
      rfl
    have source :
        (∫⁻ result, Q result ∂schedule.definition73GrowingHistoryStepKernel path p next epsilon history) =
          ∫⁻ time, Q (definition73GrowingHistoryAppend next.val (history, (incoming, time)))
            ∂overlapClockKernel d (epsilon, incoming) := by
      rw [schedule.definition73GrowingHistoryStepKernel_apply,
        lintegral_map hQ happend, localLaw, phaseTimeRegularOverlap_eq_map_clock]
      exact lintegral_map (hQ.comp happend) (measurable_const.prodMk measurable_id)
    have ghostLaw : clocklessStep schedule path p next epsilon history = Measure.dirac seed := by
      rw [clocklessStep, ite_eq_left kind, Kernel.deterministic_apply]
    have clockLaw := lintegral_pastClockKernel schedule path p epsilon (next.val + 1) newBound
      (Fin.last next.val) lastKind seed hQ
    dsimp only [seed] at clockLaw
    rw [rememberedIncoming_append_last schedule path p next history (incoming, (0 : ℝ))] at clockLaw
    rw [Kernel.lintegral_comp _ _ _ hQ, ghostLaw, lintegral_dirac' seed (hQ.lintegral_kernel (κ := lastClock))]
    refine source.trans (Eq.trans ?_ clockLaw.symm)
    apply lintegral_congr
    intro time
    exact congrArg Q (pastClockReplace_append_last time history (incoming, (0 : ℝ))).symm
  · have lastKind : M.atomKind (schedule.atomAt
        ⟨(Fin.last next.val).val, lt_of_lt_of_le (Fin.last next.val).isLt newBound⟩) ≠ .O := kind
    simp only [clocklessStep, ite_eq_right kind, pastClockKernel, ite_eq_right lastKind, Kernel.id_comp]

private theorem trueStep_commutes_clockWord
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (next : Fin M.atomCount) (epsilon : ℝ)
    (count : ℕ) (bound : count ≤ next.val) :
    schedule.definition73GrowingHistoryStepKernel (d := d) path p next epsilon ∘ₖ
        deferredClockWord schedule path p epsilon next.val (Nat.le_of_lt next.isLt) count bound =
      deferredClockWord schedule path p epsilon (next.val + 1) (by omega) count (by omega) ∘ₖ
        schedule.definition73GrowingHistoryStepKernel path p next epsilon := by
  revert bound
  induction count with
  | zero => intro bound; simp only [deferredClockWord, Kernel.comp_id, Kernel.id_comp]
  | succ count ih =>
      intro bound
      let step := schedule.definition73GrowingHistoryStepKernel (d := d) path p next epsilon
      let oldBound := Nat.le_of_lt next.isLt
      let newBound : next.val + 1 ≤ M.atomCount := by omega
      let index : Fin next.val := ⟨count, by omega⟩
      let oldWord := deferredClockWord (d := d) schedule path p epsilon next.val oldBound count (by omega)
      let newWord := deferredClockWord (d := d) schedule path p epsilon (next.val + 1) newBound count (by omega)
      let oldClock := pastClockKernel (d := d) schedule path p epsilon next.val oldBound index
      let newClock := pastClockKernel (d := d) schedule path p epsilon (next.val + 1) newBound index.castSucc
      letI : IsSFiniteKernel step := schedule.isSFiniteKernel_definition73GrowingHistoryStepKernel path p next epsilon
      letI : IsSFiniteKernel oldWord := deferredClockWord_sfinite schedule path p epsilon next.val oldBound count (by omega)
      letI : IsSFiniteKernel newWord := deferredClockWord_sfinite schedule path p epsilon (next.val + 1) newBound count (by omega)
      letI : IsSFiniteKernel oldClock := pastClockKernel_sfinite schedule path p epsilon next.val oldBound index
      letI : IsSFiniteKernel newClock := pastClockKernel_sfinite schedule path p epsilon (next.val + 1) newBound index.castSucc
      change step ∘ₖ (oldWord ∘ₖ oldClock) = (newWord ∘ₖ newClock) ∘ₖ step
      calc
        _ = (step ∘ₖ oldWord) ∘ₖ oldClock := by rw [Kernel.comp_assoc]
        _ = (newWord ∘ₖ step) ∘ₖ oldClock := by rw [ih (by omega)]
        _ = newWord ∘ₖ (step ∘ₖ oldClock) := by rw [Kernel.comp_assoc]
        _ = newWord ∘ₖ (newClock ∘ₖ step) := by
          rw [trueStep_commutes_pastClock schedule path p next epsilon index]
        _ = _ := by rw [Kernel.comp_assoc]

private theorem originalPrefix_eq_restored_clockless
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (count : ℕ) (bound : count ≤ M.atomCount) :
    schedule.definition73GrowingHistoryPrefixKernel (d := d) path p epsilon count bound =
      deferredClockWord schedule path p epsilon count bound count le_rfl ∘ₖ
        clocklessPrefix schedule path p epsilon count bound := by
  revert bound
  induction count with
  | zero =>
      intro bound
      simp only [deferredClockWord, clocklessPrefix,
        RawIncidence.Definition73AtomLinearization.definition73GrowingHistoryPrefixKernel_zero,
        Kernel.id_comp]
  | succ count ih =>
      intro bound
      let next : Fin M.atomCount := ⟨count, by omega⟩
      let earlierBound : count ≤ M.atomCount := by omega
      let step := schedule.definition73GrowingHistoryStepKernel (d := d) path p next epsilon
      let oldWord := deferredClockWord (d := d) schedule path p epsilon count earlierBound count le_rfl
      let grownWord := deferredClockWord (d := d) schedule path p epsilon (count + 1) bound count (by omega)
      let newClock := pastClockKernel (d := d) schedule path p epsilon (count + 1) bound (Fin.last count)
      let pastSource := clocklessPrefix (d := d) schedule path p epsilon count earlierBound
      let ghost := clocklessStep (d := d) schedule path p next epsilon
      letI : IsSFiniteKernel step := schedule.isSFiniteKernel_definition73GrowingHistoryStepKernel path p next epsilon
      letI : IsSFiniteKernel oldWord := deferredClockWord_sfinite schedule path p epsilon count earlierBound count le_rfl
      letI : IsSFiniteKernel grownWord := deferredClockWord_sfinite schedule path p epsilon (count + 1) bound count (by omega)
      letI : IsSFiniteKernel newClock := pastClockKernel_sfinite schedule path p epsilon (count + 1) bound (Fin.last count)
      letI : IsSFiniteKernel pastSource := clocklessPrefix_sfinite schedule path p epsilon count earlierBound
      letI : IsSFiniteKernel ghost := clocklessStep_sfinite schedule path p next epsilon
      rw [schedule.definition73GrowingHistoryPrefixKernel_succ, ih]
      change step ∘ₖ (oldWord ∘ₖ pastSource) = (grownWord ∘ₖ newClock) ∘ₖ (ghost ∘ₖ pastSource)
      calc
        _ = (step ∘ₖ oldWord) ∘ₖ pastSource := by rw [Kernel.comp_assoc]
        _ = (grownWord ∘ₖ step) ∘ₖ pastSource := by
          rw [trueStep_commutes_clockWord schedule path p next epsilon count le_rfl]
        _ = (grownWord ∘ₖ (newClock ∘ₖ ghost)) ∘ₖ pastSource := by
          have factor : step = newClock ∘ₖ ghost :=
            trueStep_eq_lastClock_after_clockless schedule path p next epsilon
          rw [factor]
        _ = _ := by simp only [Kernel.comp_assoc]

/-- The actual full tally source, at every original supplied BOTTOM, is
constructed from the genuine C steps and unchanged incoming O phase copies,
then ALL true O radial clocks weighted by one flux, before any full-state Q.
The original terminal decoder restores every phase and signed clock. -/
theorem actual_tally_raw_source_defer_all_overlap_clocks {d : ℕ}
    (data : MoleculeData) (wf : data.WellFormed)
    (T : data.incidence.proposition1217Tally)
    (schedule : data.incidence.Definition73AtomLinearization)
    (p : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    let collisionSource := clocklessPrefix (d := d) schedule wf.linePathWellFormed p epsilon
      data.incidence.atomCount le_rfl
    let clocks := deferredClockWord (d := d) schedule wf.linePathWellFormed p epsilon
      data.incidence.atomCount le_rfl data.incidence.atomCount le_rfl
    let restore := (definition73AtomOutputHistoryMeasurableEquiv (d := d)
      wf.linePathWellFormed p).symm ∘ schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm
    IsSFiniteKernel collisionSource ∧ IsSFiniteKernel clocks ∧
      Section14ActualTallyRawSource.actual_tally_raw_source data wf T schedule p epsilon =
        (clocks ∘ₖ collisionSource).map restore ∧
      ∀ (bottom : Definition73BottomEndPhaseConfiguration d data.incidence)
        (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞),
        Measurable Q →
        (∫⁻ state, Q state
          ∂Section14ActualTallyRawSource.actual_tally_raw_source data wf T schedule p epsilon bottom) =
          ∫⁻ history, ∫⁻ later, Q (restore later) ∂clocks history ∂collisionSource bottom := by
  dsimp only
  let collisionSource := clocklessPrefix (d := d) schedule wf.linePathWellFormed p epsilon
    data.incidence.atomCount le_rfl
  let clocks := deferredClockWord (d := d) schedule wf.linePathWellFormed p epsilon
    data.incidence.atomCount le_rfl data.incidence.atomCount le_rfl
  let restore := (definition73AtomOutputHistoryMeasurableEquiv (d := d)
    wf.linePathWellFormed p).symm ∘ schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm
  letI : IsSFiniteKernel collisionSource := clocklessPrefix_sfinite schedule wf.linePathWellFormed
    p epsilon data.incidence.atomCount le_rfl
  letI : IsSFiniteKernel clocks := deferredClockWord_sfinite schedule wf.linePathWellFormed
    p epsilon data.incidence.atomCount le_rfl data.incidence.atomCount le_rfl
  have hrestore : Measurable restore :=
    (definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed p).symm.measurable.comp
      schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm.measurable
  have law : Section14ActualTallyRawSource.actual_tally_raw_source (d := d)
      data wf T schedule p epsilon = (clocks ∘ₖ collisionSource).map restore := by
    rw [Section14ActualTallyRawSource.actual_tally_raw_source_eq_original,
      ← schedule.definition73GrowingHistoryPrefixKernel_terminal_map_state wf.linePathWellFormed p epsilon,
      originalPrefix_eq_restored_clockless schedule wf.linePathWellFormed p epsilon]
  refine ⟨inferInstance, inferInstance, law, ?_⟩
  intro bottom Q hQ
  rw [law, Kernel.lintegral_map _ hrestore bottom hQ]
  exact Kernel.lintegral_comp clocks collisionSource bottom (hQ.comp hrestore)

private def ghostCopyGood
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (count : ℕ) (bound : count ≤ M.atomCount)
    (history : Definition73GrowingHistoryPrefix d M count) : Prop :=
  ∀ index : Fin count,
    M.atomKind (schedule.atomAt ⟨index.val, lt_of_lt_of_le index.isLt bound⟩) = .O →
      history.2 index = (rememberedIncoming schedule path p count bound index history, 0)

private theorem measurableSet_ghostCopyGood
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (count : ℕ) (bound : count ≤ M.atomCount) :
    MeasurableSet {history : Definition73GrowingHistoryPrefix d M count |
      ghostCopyGood schedule path p count bound history} := by
  unfold ghostCopyGood
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro index
  by_cases kind : M.atomKind (schedule.atomAt ⟨index.val, lt_of_lt_of_le index.isLt bound⟩) = .O
  · simp only [kind, true_implies]
    exact measurableSet_eq_fun ((measurable_pi_apply index).comp measurable_snd)
      ((measurable_rememberedIncoming schedule path p count bound index).prodMk measurable_const)
  · simp only [kind, false_implies, Set.ofPred_true]
    exact MeasurableSet.univ

private theorem ghostCopyGood_append
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (next : Fin M.atomCount)
    (history : Definition73GrowingHistoryPrefix d M next.val)
    (good : ghostCopyGood schedule path p next.val (Nat.le_of_lt next.isLt) history)
    (output : Definition73LocalPhaseTimeOutput d)
    (newCopy : M.atomKind (schedule.atomAt next) = .O →
      output = (schedule.definition73CausalHistoryIncomingPhasePair path p next
        (definition73GrowingHistoryPhaseProjection next.val history), 0)) :
    ghostCopyGood schedule path p (next.val + 1) (by omega)
      (definition73GrowingHistoryAppend next.val (history, output)) := by
  intro index
  refine Fin.lastCases ?_ (fun earlier => ?_) index
  · intro kind
    have currentKind : M.atomKind (schedule.atomAt next) = .O := kind
    rw [rememberedIncoming_append_last]
    simpa only [definition73GrowingHistoryAppend, Fin.snoc_last] using newCopy currentKind
  · intro kind
    rw [rememberedIncoming_append]
    simpa only [definition73GrowingHistoryAppend, Fin.snoc_castSucc] using good earlier kind

private theorem ae_clocklessStep_ghostCopyGood
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (next : Fin M.atomCount) (epsilon : ℝ)
    (history : Definition73GrowingHistoryPrefix d M next.val)
    (good : ghostCopyGood schedule path p next.val (Nat.le_of_lt next.isLt) history) :
    ∀ᵐ later ∂clocklessStep (d := d) schedule path p next epsilon history,
      ghostCopyGood schedule path p (next.val + 1) (by omega) later := by
  have hset := measurableSet_ghostCopyGood (d := d) schedule path p (next.val + 1) (by omega)
  by_cases kind : M.atomKind (schedule.atomAt next) = .O
  · rw [clocklessStep, ite_eq_left kind, Kernel.deterministic_apply]
    apply (ae_dirac_iff hset).mpr
    exact ghostCopyGood_append schedule path p next history good _ (fun _ => rfl)
  · rw [clocklessStep, ite_eq_right kind, schedule.definition73GrowingHistoryStepKernel_apply]
    have happend : Measurable (fun output : Definition73LocalPhaseTimeOutput d =>
        definition73GrowingHistoryAppend next.val (history, output)) :=
      (measurable_definition73GrowingHistoryAppend next.val).comp
        (measurable_const.prodMk measurable_id)
    apply (ae_map_iff happend.aemeasurable hset).mpr
    exact Filter.Eventually.of_forall fun output =>
      ghostCopyGood_append schedule path p next history good output
        (fun overlap => False.elim (kind overlap))

private theorem ae_clocklessPrefix_ghostCopyGood
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (count : ℕ) (bound : count ≤ M.atomCount)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    ∀ᵐ history ∂clocklessPrefix (d := d) schedule path p epsilon count bound bottom,
      ghostCopyGood schedule path p count bound history := by
  revert bound
  induction count with
  | zero =>
      intro bound
      rw [clocklessPrefix, Kernel.deterministic_apply]
      apply (ae_dirac_iff (measurableSet_ghostCopyGood schedule path p 0 bound)).mpr
      intro index
      exact Fin.elim0 index
  | succ count ih =>
      intro bound
      let next : Fin M.atomCount := ⟨count, by omega⟩
      letI := clocklessPrefix_sfinite (d := d) schedule path p epsilon count (by omega)
      letI := clocklessStep_sfinite (d := d) schedule path p next epsilon
      rw [clocklessPrefix]
      apply Kernel.ae_comp_of_ae_ae (measurableSet_ghostCopyGood schedule path p (count + 1) bound)
      filter_upwards [ih (by omega)] with history hhistory
      exact ae_clocklessStep_ghostCopyGood schedule path p next epsilon history hhistory

private abbrev CollisionAtom (M : RawIncidence) := {atom : M.Atom // M.atomKind atom ≠ .O}
private abbrev CollisionSeed (d : ℕ) (M : RawIncidence) :=
  Definition73BottomEndPhaseConfiguration d M ×
    (CollisionAtom M → Definition73LocalPhaseTimeOutput d)

private def readCollisionSeed (schedule : M.Definition73AtomLinearization)
    (history : Definition73GrowingHistoryPrefix d M M.atomCount) : CollisionSeed d M :=
  (history.1, fun atom => history.2 (schedule.indexOf atom.val))

private theorem measurable_readCollisionSeed (schedule : M.Definition73AtomLinearization) :
    Measurable (readCollisionSeed (d := d) schedule) := by
  apply Measurable.prodMk measurable_fst
  exact Measurable.of_eval fun atom =>
    (measurable_pi_apply (schedule.indexOf atom.val)).comp measurable_snd

private def restoreCollisionSeed
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) :
    (count : ℕ) → count ≤ M.atomCount → CollisionSeed d M →
      Definition73GrowingHistoryPrefix d M count
  | 0, _, seed => (seed.1, fun index : Fin 0 => Fin.elim0 index)
  | count + 1, bound, seed =>
      let next : Fin M.atomCount := ⟨count, by omega⟩
      let earlier := restoreCollisionSeed schedule path p count (by omega) seed
      if kind : M.atomKind (schedule.atomAt next) = .O then
        definition73GrowingHistoryAppend count
          (earlier, (schedule.definition73CausalHistoryIncomingPhasePair path p next
            (definition73GrowingHistoryPhaseProjection count earlier), 0))
      else definition73GrowingHistoryAppend count (earlier, seed.2 ⟨schedule.atomAt next, kind⟩)

private theorem measurable_restoreCollisionSeed
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (count : ℕ) (bound : count ≤ M.atomCount) :
    Measurable (restoreCollisionSeed (d := d) schedule path p count bound) := by
  revert bound
  induction count with
  | zero => intro bound; exact measurable_fst.prodMk measurable_const
  | succ count ih =>
      intro bound
      let next : Fin M.atomCount := ⟨count, by omega⟩
      let earlier := restoreCollisionSeed (d := d) schedule path p count (by omega)
      have hprevious : Measurable earlier := ih (by omega)
      have happend := measurable_definition73GrowingHistoryAppend (d := d) (M := M) count
      dsimp only [restoreCollisionSeed]
      split_ifs with kind
      · exact happend.comp (hprevious.prodMk
          (((schedule.measurable_definition73CausalHistoryIncomingPhasePair path p next).comp
            ((measurable_definition73GrowingHistoryPhaseProjection count).comp hprevious)).prodMk
              measurable_const))
      · exact happend.comp (hprevious.prodMk
          ((measurable_pi_apply (⟨schedule.atomAt next, kind⟩ : CollisionAtom M)).comp measurable_snd))

private theorem takePrefix_succ_as_append
    (history : Definition73GrowingHistoryPrefix d M M.atomCount)
    (count : ℕ) (bound : count + 1 ≤ M.atomCount) :
    takePrefix (count + 1) bound history =
      definition73GrowingHistoryAppend count
        (takePrefix count (by omega) history, history.2 ⟨count, by omega⟩) := by
  apply Prod.ext
  · rfl
  · funext index
    refine Fin.lastCases ?_ (fun earlier => ?_) index
    · simp only [takePrefix, definition73GrowingHistoryAppend, Fin.snoc_last]
      rfl
    · simp only [takePrefix, definition73GrowingHistoryAppend, Fin.snoc_castSucc]
      rfl

private theorem restoreCollisionSeed_read_prefix
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily)
    (history : Definition73GrowingHistoryPrefix d M M.atomCount)
    (good : ghostCopyGood schedule path p M.atomCount le_rfl history)
    (count : ℕ) (bound : count ≤ M.atomCount) :
    restoreCollisionSeed schedule path p count bound (readCollisionSeed schedule history) =
      takePrefix count bound history := by
  revert bound
  induction count with
  | zero =>
      intro bound
      apply Prod.ext
      · rfl
      · funext index; exact Fin.elim0 index
  | succ count ih =>
      intro bound
      let next : Fin M.atomCount := ⟨count, by omega⟩
      rw [restoreCollisionSeed]
      rw [ih, takePrefix_succ_as_append history count bound]
      by_cases kind : M.atomKind (schedule.atomAt next) = .O
      · rw [dite_eq_left kind]
        congr 1
        have output := good next kind
        dsimp only [rememberedIncoming] at output
        exact congrArg (fun value => (takePrefix count (by omega) history, value)) output.symm
      · rw [dite_eq_right kind]
        congr 1
        apply Prod.ext
        · rfl
        · change history.2 (schedule.indexOf (schedule.atomAt next)) = history.2 next
          rw [schedule.indexOf_atomAt]

private theorem restoreCollisionSeed_read
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily)
    (history : Definition73GrowingHistoryPrefix d M M.atomCount)
    (good : ghostCopyGood schedule path p M.atomCount le_rfl history) :
    restoreCollisionSeed schedule path p M.atomCount le_rfl (readCollisionSeed schedule history) = history := by
  rw [restoreCollisionSeed_read_prefix schedule path p history good, takePrefix_self]

private theorem clocklessPrefix_eq_seeded_copy_fiber
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    clocklessPrefix (d := d) schedule path p epsilon M.atomCount le_rfl =
      Kernel.deterministic (restoreCollisionSeed schedule path p M.atomCount le_rfl)
        (measurable_restoreCollisionSeed schedule path p M.atomCount le_rfl) ∘ₖ
          (clocklessPrefix schedule path p epsilon M.atomCount le_rfl).map
            (readCollisionSeed schedule) := by
  rw [Kernel.deterministic_comp_eq_map]
  apply Kernel.ext
  intro bottom
  rw [Kernel.map_apply _ (measurable_restoreCollisionSeed schedule path p M.atomCount le_rfl),
    Kernel.map_apply _ (measurable_readCollisionSeed schedule),
    Measure.map_map (measurable_restoreCollisionSeed schedule path p M.atomCount le_rfl)
      (measurable_readCollisionSeed schedule)]
  have readback :
      (restoreCollisionSeed schedule path p M.atomCount le_rfl ∘ readCollisionSeed schedule) =ᵐ[
        clocklessPrefix (d := d) schedule path p epsilon M.atomCount le_rfl bottom] id := by
    filter_upwards [ae_clocklessPrefix_ghostCopyGood schedule path p epsilon M.atomCount le_rfl bottom]
      with history hhistory
    exact restoreCollisionSeed_read schedule path p history hhistory
  rw [Measure.map_congr readback, Measure.map_id]

/-- The complete actual tally is generated from the SAME correlated C
seed source, a separately constructed finite serial phase-copy fiber, and
ALL original O clocks. The seed keeps every original BOTTOM and actual C
ordered output/time; it is never replaced by independent phase volume. -/
theorem actual_tally_raw_source_seeded_serial_copies {d : ℕ}
    (data : MoleculeData) (wf : data.WellFormed)
    (T : data.incidence.proposition1217Tally)
    (schedule : data.incidence.Definition73AtomLinearization)
    (p : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    let seeds := (clocklessPrefix (d := d) schedule wf.linePathWellFormed p epsilon
      data.incidence.atomCount le_rfl).map (readCollisionSeed schedule)
    let serialCopies := Kernel.deterministic
      (restoreCollisionSeed (d := d) schedule wf.linePathWellFormed p data.incidence.atomCount le_rfl)
      (measurable_restoreCollisionSeed schedule wf.linePathWellFormed p data.incidence.atomCount le_rfl)
    let clocks := deferredClockWord (d := d) schedule wf.linePathWellFormed p epsilon
      data.incidence.atomCount le_rfl data.incidence.atomCount le_rfl
    let restore := (definition73AtomOutputHistoryMeasurableEquiv (d := d)
      wf.linePathWellFormed p).symm ∘ schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm
    IsSFiniteKernel seeds ∧ IsSFiniteKernel serialCopies ∧ IsSFiniteKernel clocks ∧
      Section14ActualTallyRawSource.actual_tally_raw_source data wf T schedule p epsilon =
        ((clocks ∘ₖ serialCopies) ∘ₖ seeds).map restore ∧
      ∀ (bottom : Definition73BottomEndPhaseConfiguration d data.incidence)
        (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞),
        Measurable Q →
        (∫⁻ state, Q state
          ∂Section14ActualTallyRawSource.actual_tally_raw_source data wf T schedule p epsilon bottom) =
          ∫⁻ seed, ∫⁻ later, Q (restore later)
            ∂clocks (restoreCollisionSeed schedule wf.linePathWellFormed p
              data.incidence.atomCount le_rfl seed) ∂seeds bottom := by
  dsimp only
  let collisionSource := clocklessPrefix (d := d) schedule wf.linePathWellFormed p epsilon
    data.incidence.atomCount le_rfl
  let seeds := collisionSource.map (readCollisionSeed schedule)
  let serialCopies := Kernel.deterministic
    (restoreCollisionSeed (d := d) schedule wf.linePathWellFormed p data.incidence.atomCount le_rfl)
    (measurable_restoreCollisionSeed schedule wf.linePathWellFormed p data.incidence.atomCount le_rfl)
  let clocks := deferredClockWord (d := d) schedule wf.linePathWellFormed p epsilon
    data.incidence.atomCount le_rfl data.incidence.atomCount le_rfl
  let restore := (definition73AtomOutputHistoryMeasurableEquiv (d := d)
    wf.linePathWellFormed p).symm ∘ schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm
  letI : IsSFiniteKernel collisionSource := clocklessPrefix_sfinite schedule wf.linePathWellFormed
    p epsilon data.incidence.atomCount le_rfl
  letI : IsSFiniteKernel seeds := inferInstance
  letI : IsSFiniteKernel serialCopies := inferInstance
  letI : IsSFiniteKernel clocks := deferredClockWord_sfinite schedule wf.linePathWellFormed
    p epsilon data.incidence.atomCount le_rfl data.incidence.atomCount le_rfl
  have hrestore : Measurable restore :=
    (definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed p).symm.measurable.comp
      schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm.measurable
  have seededSource : collisionSource = serialCopies ∘ₖ seeds :=
    clocklessPrefix_eq_seeded_copy_fiber schedule wf.linePathWellFormed p epsilon
  have law : Section14ActualTallyRawSource.actual_tally_raw_source (d := d)
      data wf T schedule p epsilon = ((clocks ∘ₖ serialCopies) ∘ₖ seeds).map restore := by
    have original := (actual_tally_raw_source_defer_all_overlap_clocks
      (d := d) data wf T schedule p epsilon).2.2.1
    change Section14ActualTallyRawSource.actual_tally_raw_source data wf T schedule p epsilon =
      (clocks ∘ₖ collisionSource).map restore at original
    rw [seededSource, ← Kernel.comp_assoc] at original
    exact original
  refine ⟨inferInstance, inferInstance, inferInstance, law, ?_⟩
  intro bottom Q hQ
  rw [law, Kernel.lintegral_map _ hrestore bottom hQ]
  change (∫⁻ later, (Q ∘ restore) later ∂((clocks ∘ₖ serialCopies) ∘ₖ seeds) bottom) =
    ∫⁻ seed, ∫⁻ later, (Q ∘ restore) later
      ∂clocks (restoreCollisionSeed schedule wf.linePathWellFormed p
        data.incidence.atomCount le_rfl seed) ∂seeds bottom
  rw [Kernel.lintegral_comp (clocks ∘ₖ serialCopies) seeds bottom (hQ.comp hrestore)]
  apply lintegral_congr
  intro seed
  rw [Kernel.lintegral_comp clocks serialCopies seed (hQ.comp hrestore), Kernel.deterministic_apply]
  exact lintegral_dirac' _ (hQ.comp hrestore).lintegral_kernel

private theorem ghostCopyGood_restoreCollisionSeed
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily)
    (count : ℕ) (bound : count ≤ M.atomCount) (seed : CollisionSeed d M) :
    ghostCopyGood schedule path p count bound (restoreCollisionSeed schedule path p count bound seed) := by
  revert bound
  induction count with
  | zero => intro bound index; exact Fin.elim0 index
  | succ count ih =>
      intro bound
      let next : Fin M.atomCount := ⟨count, by omega⟩
      rw [restoreCollisionSeed]
      split_ifs with kind
      · exact ghostCopyGood_append schedule path p next _ (ih (by omega)) _ (fun _ => rfl)
      · exact ghostCopyGood_append schedule path p next _ (ih (by omega)) _
          (fun overlap => False.elim (kind overlap))

private def collisionSeedState
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (seed : CollisionSeed d M) :
    Definition73AllEdgeRealAssociatedVariables d M :=
  (definition73AtomOutputHistoryMeasurableEquiv path p).symm
    (schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm
      (restoreCollisionSeed schedule path p M.atomCount le_rfl seed))

private theorem measurable_collisionSeedState
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) :
    Measurable (collisionSeedState (d := d) schedule path p) :=
  (definition73AtomOutputHistoryMeasurableEquiv path p).symm.measurable.comp
    (schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm.measurable.comp
      (measurable_restoreCollisionSeed schedule path p M.atomCount le_rfl))

private theorem terminal_causalPrefix_eq_rememberedPrefix
    (schedule : M.Definition73AtomLinearization) (index : Fin M.atomCount)
    (history : Definition73GrowingHistoryPrefix d M M.atomCount) :
    schedule.definition73CausalHistoryPrefixProjection index
        (schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm history) =
      definition73GrowingHistoryPhaseProjection index.val
        (takePrefix index.val (Nat.le_of_lt index.isLt) history) := by
  apply Prod.ext
  · rfl
  · funext earlier
    change (history.2 (schedule.indexOf (schedule.atomAt
      ⟨earlier.val, Nat.lt_trans earlier.isLt index.isLt⟩))).1 =
      (history.2 (Fin.castLE (Nat.le_of_lt index.isLt) earlier)).1
    rw [schedule.indexOf_atomAt]
    rfl

private theorem decodedHistory_incoming_eq_rememberedIncoming
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)
    (history : Definition73GrowingHistoryPrefix d M M.atomCount) :
    (p (schedule.atomAt index)).incomingPhasePair
        ((definition73AtomOutputHistoryMeasurableEquiv path p).symm
          (schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm history)).1 =
      rememberedIncoming schedule path p M.atomCount le_rfl index history := by
  have incoming := schedule.incomingPhasePair_historyEquiv_symm_eq_causalPrefix path p index
    (schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm history)
  rw [terminal_causalPrefix_eq_rememberedPrefix] at incoming
  exact incoming

private theorem decodedHistory_outgoing_eq_recorded
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)
    (history : Definition73GrowingHistoryPrefix d M M.atomCount) :
    (p (schedule.atomAt index)).outgoingPhasePair
        ((definition73AtomOutputHistoryMeasurableEquiv path p).symm
          (schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm history)).1 =
      (history.2 index).1 := by
  have coordinates := definition73AtomOutputHistoryMeasurableEquiv_symm_coordinates path p
    (schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm history)
  have output := congrArg (fun pair : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d) => (pair.2 (schedule.atomAt index)).1) coordinates
  simpa only [RawIncidence.Definition73AtomBranchPresentation.kernelOutputCoordinates,
    RawIncidence.Definition73AtomLinearization.definition73GrowingHistoryTerminalMeasurableEquiv_symm_apply,
    schedule.indexOf_atomAt] using output

private theorem collisionSeedState_overlap_copies
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (seed : CollisionSeed d M)
    (atom : M.Atom) (kind : M.atomKind atom = .O) :
    (p atom).outgoingPhasePair (collisionSeedState schedule path p seed).1 =
      (p atom).incomingPhasePair (collisionSeedState schedule path p seed).1 := by
  obtain ⟨index, rfl⟩ := schedule.atomAt.surjective atom
  have copied := ghostCopyGood_restoreCollisionSeed schedule path p M.atomCount le_rfl seed index kind
  have phases := congrArg Prod.fst copied
  have incoming := decodedHistory_incoming_eq_rememberedIncoming schedule path p index
    (restoreCollisionSeed schedule path p M.atomCount le_rfl seed)
  have outgoing := decodedHistory_outgoing_eq_recorded schedule path p index
    (restoreCollisionSeed schedule path p M.atomCount le_rfl seed)
  exact outgoing.trans (phases.trans incoming.symm)

private theorem serialAt_of_presentation_pair
    {atom : M.Atom} {lower upper : M.Port}
    (serial : M.Definition73SerialPairAt atom lower upper) :
    M.SerialAt atom (M.portEdge lower) (M.portEdge upper) := by
  refine ⟨RawIncidence.edgeAtAtomOnBottom_portEdge serial.1, ?_, serial.2.2⟩
  rw [M.edgeAtAtomOnSide_iff]
  exact ⟨upper, ((M.mem_topPortsAt atom upper).mp serial.2.1).1,
    ((M.mem_topPortsAt atom upper).mp serial.2.1).2, rfl⟩

private theorem collisionSeedState_phase_eq_oSerialNext
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (seed : CollisionSeed d M)
    {lower upper : M.Edge} (next : M.OSerialNext lower upper) :
    (collisionSeedState schedule path p seed).1 lower =
      (collisionSeedState schedule path p seed).1 upper := by
  rcases next with ⟨atom, kind, serial⟩
  have output := collisionSeedState_overlap_copies schedule path p seed atom kind
  rcases (M.edgeAtAtomOnSide_iff atom .bottom lower).mp serial.1 with
    ⟨port, atomEq, sideEq, edgeEq⟩
  have member := (M.mem_bottomPortsAt atom port).mpr ⟨atomEq, sideEq⟩
  rcases (p atom).bottom_exhaustive port member with first | second
  · have lowerEq : lower = M.portEdge (p atom).bottomFirst := by rw [← edgeEq, first]
    have edges := M.serialAt_edges_eq_of_same_atom_line path
      (line := M.lineOfEdge lower) rfl (by rw [lowerEq]) serial
      (serialAt_of_presentation_pair (p atom).first_serial)
    rw [edges.1, edges.2]
    exact congrArg Prod.fst output.symm
  · have lowerEq : lower = M.portEdge (p atom).bottomSecond := by rw [← edgeEq, second]
    have edges := M.serialAt_edges_eq_of_same_atom_line path
      (line := M.lineOfEdge lower) rfl (by rw [lowerEq]) serial
      (serialAt_of_presentation_pair (p atom).second_serial)
    rw [edges.1, edges.2]
    exact congrArg Prod.snd output.symm

private theorem collisionSeedState_phase_eq_sameMaximalOvSegment
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (seed : CollisionSeed d M)
    {first second : M.Edge} (same : M.SameMaximalOvSegment first second) :
    (collisionSeedState schedule path p seed).1 first =
      (collisionSeedState schedule path p seed).1 second := by
  induction same with
  | refl => rfl
  | tail _ step ih =>
      apply ih.trans
      rcases step with forward | backward
      · exact collisionSeedState_phase_eq_oSerialNext schedule path p seed forward
      · exact (collisionSeedState_phase_eq_oSerialNext schedule path p seed backward).symm

private def collisionSeedStarBlock {d : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (first second : Finset data.incidence.Atom)
    (schedule : data.incidence.Definition73AtomLinearization)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (seed : CollisionSeed d data.incidence) :
    OriginalUnionStarSource.UnionPhaseBlocks wf.linePathWellFormed first second d :=
  (OriginalUnionStarSource.starPhaseEquiv wf.linePathWellFormed first second d).symm
    (definition73RestrictStarPhase d data.incidence
      (collisionSeedState schedule wf.linePathWellFormed p seed).1)

private theorem measurable_collisionSeedStarBlock {d : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (first second : Finset data.incidence.Atom)
    (schedule : data.incidence.Definition73AtomLinearization)
    (p : data.incidence.Definition73AtomBranchPresentationFamily) :
    Measurable (collisionSeedStarBlock (d := d) data wf first second schedule p) :=
  (OriginalUnionStarSource.starPhaseEquiv wf.linePathWellFormed first second d).symm.measurable.comp
    ((measurable_definition73RestrictStarPhase d data.incidence).comp
      (measurable_collisionSeedState schedule wf.linePathWellFormed p).fst)

private theorem collisionSeed_classCopy_eq_original {d : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (first second : Finset data.incidence.Atom)
    (schedule : data.incidence.Definition73AtomLinearization)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (seed : CollisionSeed d data.incidence) :
    ActualTwoSidedUnionClassSource.copies data wf first second d
        (ActualTwoSidedUnionClassSource.classSplit data wf first second d
          (collisionSeedStarBlock data wf first second schedule p seed).2).1 =
      (ActualTwoSidedUnionClassSource.classSplit data wf first second d
        (collisionSeedStarBlock data wf first second schedule p seed).2).2.1 := by
  funext edgeClass bond
  let segment := RawIncidence.OvSegment.AffectedSegmentPorts.canonicalOriginalSegment
    wf.linePathWellFormed edgeClass.val.val
  let anchor := ActualTwoSidedUnionClassSource.freeAnchor data wf first second edgeClass
  change (collisionSeedState schedule wf.linePathWellFormed p seed).1 anchor.val.val.val =
    (collisionSeedState schedule wf.linePathWellFormed p seed).1 bond.val.val.val
  apply collisionSeedState_phase_eq_sameMaximalOvSegment schedule wf.linePathWellFormed p seed
  exact data.incidence.sameMaximalOvSegment_trans
    (data.incidence.sameMaximalOvSegment_symm (segment.sameMaximalOvSegment_firstEdge_of_mem
      ((RawIncidence.OvSegment.mem_bondsInSegment segment anchor.val.val).mp anchor.val.property)))
    (segment.sameMaximalOvSegment_firstEdge_of_mem
      ((RawIncidence.OvSegment.mem_bondsInSegment segment bond.val.val).mp bond.val.property))

private def nativeClassCopyKernel {d : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (first second : Finset data.incidence.Atom)
    (schedule : data.incidence.Definition73AtomLinearization)
    (p : data.incidence.Definition73AtomBranchPresentationFamily) :
    Kernel (CollisionSeed d data.incidence)
      (ActualTwoSidedUnionClassSource.CopyClassPhases data wf first second d) where
  toFun seed := ActualTwoSidedUnionClassSource.copyProduct data wf first second d
    (ActualTwoSidedUnionClassSource.classSplit data wf first second d
      (collisionSeedStarBlock data wf first second schedule p seed).2).1
  measurable' := by
    simp_rw [ActualTwoSidedUnionClassSource.copyProduct_eq_dirac]
    exact Measure.measurable_dirac.comp
      ((ActualTwoSidedUnionClassSource.measurable_copies data wf first second d).comp
        ((ActualTwoSidedUnionClassSource.measurable_classSplit data wf first second d).comp
          (measurable_collisionSeedStarBlock data wf first second schedule p).snd).fst)

private theorem nativeClassCopyKernel_eq_actual_dirac {d : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (first second : Finset data.incidence.Atom)
    (schedule : data.incidence.Definition73AtomLinearization)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (seed : CollisionSeed d data.incidence) :
    nativeClassCopyKernel data wf first second schedule p seed =
      Measure.dirac (ActualTwoSidedUnionClassSource.classSplit data wf first second d
        (collisionSeedStarBlock data wf first second schedule p seed).2).2.1 := by
  change ActualTwoSidedUnionClassSource.copyProduct data wf first second d _ = _
  rw [ActualTwoSidedUnionClassSource.copyProduct_eq_dirac,
    collisionSeed_classCopy_eq_original data wf first second schedule p seed]

private theorem nativeClassCopyKernel_markov {d : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (first second : Finset data.incidence.Atom)
    (schedule : data.incidence.Definition73AtomLinearization)
    (p : data.incidence.Definition73AtomBranchPresentationFamily) :
    IsMarkovKernel (nativeClassCopyKernel (d := d) data wf first second schedule p) := by
  constructor
  intro seed
  rw [nativeClassCopyKernel_eq_actual_dirac]
  infer_instance

private def nativeClassCopyRestore {d : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (first second : Finset data.incidence.Atom)
    (schedule : data.incidence.Definition73AtomLinearization)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (pair : CollisionSeed d data.incidence ×
      ActualTwoSidedUnionClassSource.CopyClassPhases data wf first second d) :
    Definition73GrowingHistoryPrefix d data.incidence data.incidence.atomCount :=
  let state := collisionSeedState schedule wf.linePathWellFormed p pair.1
  let block := collisionSeedStarBlock data wf first second schedule p pair.1
  let split := ActualTwoSidedUnionClassSource.classSplit data wf first second d block.2
  let joined := ActualTwoSidedUnionClassSource.classJoin data wf first second d
    (split.1, pair.2, split.2.2)
  let phases := OriginalUnionStarSource.allEdgeReader wf.linePathWellFormed first second d
    (definition73RestrictFixedPhase d data.incidence state.1) (block.1, joined)
  schedule.definition73GrowingHistoryTerminalMeasurableEquiv
    (definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed p (phases, state.2))

private theorem measurable_nativeClassCopyRestore {d : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (first second : Finset data.incidence.Atom)
    (schedule : data.incidence.Definition73AtomLinearization)
    (p : data.incidence.Definition73AtomBranchPresentationFamily) :
    Measurable (nativeClassCopyRestore (d := d) data wf first second schedule p) := by
  let Pair := CollisionSeed d data.incidence ×
    ActualTwoSidedUnionClassSource.CopyClassPhases data wf first second d
  have hstate : Measurable (fun pair : Pair => collisionSeedState schedule wf.linePathWellFormed p pair.1) :=
    (measurable_collisionSeedState schedule wf.linePathWellFormed p).comp measurable_fst
  have hblock : Measurable (fun pair : Pair => collisionSeedStarBlock data wf first second schedule p pair.1) :=
    (measurable_collisionSeedStarBlock data wf first second schedule p).comp measurable_fst
  have hsplit := (ActualTwoSidedUnionClassSource.measurable_classSplit data wf first second d).comp hblock.snd
  have hjoin := (ActualTwoSidedUnionClassSource.measurable_classJoin data wf first second d).comp
    (hsplit.fst.prodMk (measurable_snd.prodMk hsplit.snd.snd))
  have hstar := (OriginalUnionStarSource.starPhaseEquiv wf.linePathWellFormed first second d).measurable.comp
    (hblock.fst.prodMk hjoin)
  have hfixed := (measurable_definition73RestrictFixedPhase d data.incidence).comp hstate.fst
  have hphases := (definition73StarFixedPhaseMeasurableEquiv d data.incidence).measurable.comp
    (hstar.prodMk hfixed)
  exact schedule.definition73GrowingHistoryTerminalMeasurableEquiv.measurable.comp
    ((definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed p).measurable.comp
      (hphases.prodMk hstate.snd))

private theorem nativeClassCopyRestore_actual_copy {d : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (first second : Finset data.incidence.Atom)
    (schedule : data.incidence.Definition73AtomLinearization)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (seed : CollisionSeed d data.incidence) :
    nativeClassCopyRestore data wf first second schedule p
        (seed, (ActualTwoSidedUnionClassSource.classSplit data wf first second d
          (collisionSeedStarBlock data wf first second schedule p seed).2).2.1) =
      restoreCollisionSeed schedule wf.linePathWellFormed p data.incidence.atomCount le_rfl seed := by
  unfold nativeClassCopyRestore
  dsimp only
  rw [ActualTwoSidedUnionClassSource.classJoin_split]
  have phases : OriginalUnionStarSource.allEdgeReader wf.linePathWellFormed first second d
      (definition73RestrictFixedPhase d data.incidence
        (collisionSeedState schedule wf.linePathWellFormed p seed).1)
      (collisionSeedStarBlock data wf first second schedule p seed) =
      (collisionSeedState schedule wf.linePathWellFormed p seed).1 := by
    unfold OriginalUnionStarSource.allEdgeReader
    change definition73GlueFixedPhase d data.incidence
      (definition73RestrictFixedPhase d data.incidence
        (collisionSeedState schedule wf.linePathWellFormed p seed).1)
      ((OriginalUnionStarSource.starPhaseEquiv wf.linePathWellFormed first second d)
        (collisionSeedStarBlock data wf first second schedule p seed)) = _
    rw [collisionSeedStarBlock,
      (OriginalUnionStarSource.starPhaseEquiv wf.linePathWellFormed first second d).apply_symm_apply]
    change (definition73StarFixedPhaseMeasurableEquiv d data.incidence)
      ((definition73StarFixedPhaseMeasurableEquiv d data.incidence).symm
        (collisionSeedState schedule wf.linePathWellFormed p seed).1) = _
    exact (definition73StarFixedPhaseMeasurableEquiv d data.incidence).apply_symm_apply _
  rw [phases]
  unfold collisionSeedState
  rw [(definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed p).apply_symm_apply,
    schedule.definition73GrowingHistoryTerminalMeasurableEquiv.apply_symm_apply]

private def nativeClassHistoryKernel {d : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (first second : Finset data.incidence.Atom)
    (schedule : data.incidence.Definition73AtomLinearization)
    (p : data.incidence.Definition73AtomBranchPresentationFamily) :
    Kernel (CollisionSeed d data.incidence)
      (Definition73GrowingHistoryPrefix d data.incidence data.incidence.atomCount) :=
  (Kernel.id ×ₖ nativeClassCopyKernel data wf first second schedule p).map
    (nativeClassCopyRestore data wf first second schedule p)

private theorem nativeClassHistoryKernel_sfinite {d : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (first second : Finset data.incidence.Atom)
    (schedule : data.incidence.Definition73AtomLinearization)
    (p : data.incidence.Definition73AtomBranchPresentationFamily) :
    IsSFiniteKernel (nativeClassHistoryKernel (d := d) data wf first second schedule p) := by
  letI := nativeClassCopyKernel_markov (d := d) data wf first second schedule p
  unfold nativeClassHistoryKernel
  infer_instance

private theorem lintegral_nativeClassHistoryKernel {d : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (first second : Finset data.incidence.Atom)
    (schedule : data.incidence.Definition73AtomLinearization)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (seed : CollisionSeed d data.incidence)
    {Q : Definition73GrowingHistoryPrefix d data.incidence data.incidence.atomCount → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ history, Q history ∂nativeClassHistoryKernel data wf first second schedule p seed) =
      ∫⁻ copies, Q (nativeClassCopyRestore data wf first second schedule p (seed, copies))
        ∂ActualTwoSidedUnionClassSource.copyProduct data wf first second d
          (ActualTwoSidedUnionClassSource.classSplit data wf first second d
            (collisionSeedStarBlock data wf first second schedule p seed).2).1 := by
  letI := nativeClassCopyKernel_markov (d := d) data wf first second schedule p
  have hm := measurable_nativeClassCopyRestore (d := d) data wf first second schedule p
  rw [nativeClassHistoryKernel, Kernel.lintegral_map _ hm seed hQ]
  exact Kernel.lintegral_id_prod (hQ.comp hm)
    (nativeClassCopyKernel data wf first second schedule p) seed

private theorem nativeClassHistoryKernel_eq_serialCopies {d : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (first second : Finset data.incidence.Atom)
    (schedule : data.incidence.Definition73AtomLinearization)
    (p : data.incidence.Definition73AtomBranchPresentationFamily) :
    nativeClassHistoryKernel (d := d) data wf first second schedule p =
      Kernel.deterministic
        (restoreCollisionSeed schedule wf.linePathWellFormed p data.incidence.atomCount le_rfl)
        (measurable_restoreCollisionSeed schedule wf.linePathWellFormed p data.incidence.atomCount le_rfl) := by
  apply Kernel.ext
  intro seed
  apply Measure.ext_of_lintegral
  intro Q hQ
  have hcopy : Measurable (fun copies =>
      Q (nativeClassCopyRestore data wf first second schedule p (seed, copies))) :=
    hQ.comp ((measurable_nativeClassCopyRestore data wf first second schedule p).comp
      (measurable_const.prodMk measurable_id))
  rw [lintegral_nativeClassHistoryKernel data wf first second schedule p seed hQ,
    ActualTwoSidedUnionClassSource.copyProduct_eq_dirac,
    collisionSeed_classCopy_eq_original data wf first second schedule p seed,
    lintegral_dirac' _ hcopy, Kernel.deterministic_apply, lintegral_dirac' _ hQ,
    nativeClassCopyRestore_actual_copy data wf first second schedule p seed]

/-- The SAME actual full tally source consumes the original union-class
translated Dirac copies at their genuine free anchors. The actual correlated
C seed law, every retained and untouched coordinate and all original clocks
remain. No independent retained-class volume or source law is supplied. -/
theorem actual_tally_raw_source_native_class_copies {d : ℕ}
    (data : MoleculeData) (wf : data.WellFormed)
    (T : data.incidence.proposition1217Tally)
    (first second : Finset data.incidence.Atom)
    (schedule : data.incidence.Definition73AtomLinearization)
    (p : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    let seeds := (clocklessPrefix (d := d) schedule wf.linePathWellFormed p epsilon
      data.incidence.atomCount le_rfl).map (readCollisionSeed schedule)
    let classes := nativeClassHistoryKernel (d := d) data wf first second schedule p
    let clocks := deferredClockWord (d := d) schedule wf.linePathWellFormed p epsilon
      data.incidence.atomCount le_rfl data.incidence.atomCount le_rfl
    let restore := (definition73AtomOutputHistoryMeasurableEquiv (d := d)
      wf.linePathWellFormed p).symm ∘ schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm
    IsSFiniteKernel seeds ∧ IsSFiniteKernel classes ∧ IsSFiniteKernel clocks ∧
      Section14ActualTallyRawSource.actual_tally_raw_source data wf T schedule p epsilon =
        ((clocks ∘ₖ classes) ∘ₖ seeds).map restore ∧
      ∀ (bottom : Definition73BottomEndPhaseConfiguration d data.incidence)
        (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞),
        Measurable Q →
        (∫⁻ state, Q state
          ∂Section14ActualTallyRawSource.actual_tally_raw_source data wf T schedule p epsilon bottom) =
          ∫⁻ seed, ∫⁻ copies, ∫⁻ later, Q (restore later)
            ∂clocks (nativeClassCopyRestore data wf first second schedule p (seed, copies))
            ∂ActualTwoSidedUnionClassSource.copyProduct data wf first second d
              (ActualTwoSidedUnionClassSource.classSplit data wf first second d
                (collisionSeedStarBlock data wf first second schedule p seed).2).1
            ∂seeds bottom := by
  dsimp only
  let collisionSource := clocklessPrefix (d := d) schedule wf.linePathWellFormed p epsilon
    data.incidence.atomCount le_rfl
  let seeds := collisionSource.map (readCollisionSeed schedule)
  let classes := nativeClassHistoryKernel (d := d) data wf first second schedule p
  let serialCopies := Kernel.deterministic
    (restoreCollisionSeed (d := d) schedule wf.linePathWellFormed p data.incidence.atomCount le_rfl)
    (measurable_restoreCollisionSeed schedule wf.linePathWellFormed p data.incidence.atomCount le_rfl)
  let clocks := deferredClockWord (d := d) schedule wf.linePathWellFormed p epsilon
    data.incidence.atomCount le_rfl data.incidence.atomCount le_rfl
  let restore := (definition73AtomOutputHistoryMeasurableEquiv (d := d)
    wf.linePathWellFormed p).symm ∘ schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm
  letI : IsSFiniteKernel collisionSource := clocklessPrefix_sfinite schedule wf.linePathWellFormed
    p epsilon data.incidence.atomCount le_rfl
  letI : IsSFiniteKernel seeds := inferInstance
  letI : IsSFiniteKernel classes := nativeClassHistoryKernel_sfinite data wf first second schedule p
  letI : IsSFiniteKernel clocks := deferredClockWord_sfinite schedule wf.linePathWellFormed
    p epsilon data.incidence.atomCount le_rfl data.incidence.atomCount le_rfl
  have hrestore : Measurable restore :=
    (definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed p).symm.measurable.comp
      schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm.measurable
  have classSource : classes = serialCopies := nativeClassHistoryKernel_eq_serialCopies data wf first second schedule p
  have law : Section14ActualTallyRawSource.actual_tally_raw_source (d := d)
      data wf T schedule p epsilon = ((clocks ∘ₖ classes) ∘ₖ seeds).map restore := by
    have original := (actual_tally_raw_source_seeded_serial_copies
      (d := d) data wf T schedule p epsilon).2.2.2.1
    change Section14ActualTallyRawSource.actual_tally_raw_source data wf T schedule p epsilon =
      ((clocks ∘ₖ serialCopies) ∘ₖ seeds).map restore at original
    rw [← classSource] at original
    exact original
  refine ⟨inferInstance, inferInstance, inferInstance, law, ?_⟩
  intro bottom Q hQ
  rw [law, Kernel.lintegral_map _ hrestore bottom hQ]
  change (∫⁻ later, (Q ∘ restore) later ∂((clocks ∘ₖ classes) ∘ₖ seeds) bottom) = _
  rw [Kernel.lintegral_comp (clocks ∘ₖ classes) seeds bottom (hQ.comp hrestore)]
  apply lintegral_congr
  intro seed
  rw [Kernel.lintegral_comp clocks classes seed (hQ.comp hrestore)]
  exact lintegral_nativeClassHistoryKernel data wf first second schedule p seed
    (hQ.comp hrestore).lintegral_kernel

section PhysicalConsumer

open HardSphere Kinetic RetainedFixedTopDisintegration Section14RootSegment

private def physicalWeightedInput {dimension : ℕ} (source : MoleculeData)
    (tau : PositiveLayerWidth) (root : source.incidence.Edge) (speed rootWeight : ℝ)
    (f remainder : PhasePoint dimension → ℝ) (V : Finset source.incidence.Edge)
    (state : Definition73AllEdgeRealAssociatedVariables dimension source.incidence) : ℝ≥0∞ :=
  if ∀ edge : source.incidence.Edge, ‖(state.1 edge).2‖ ≤ speed then
    ENNReal.ofReal (Real.exp (rootWeight * ‖(state.1 root).2‖ ^ 2) *
      |source.section14SubleadingInputQ tau f remainder V state|)
  else 0

private theorem measurable_physicalWeightedInput {dimension : ℕ} (source : MoleculeData)
    (tau : PositiveLayerWidth) (root : source.incidence.Edge) (speed rootWeight : ℝ)
    (f remainder : PhasePoint dimension → ℝ) (V : Finset source.incidence.Edge)
    (measurableF : Measurable f) (measurableR : Measurable remainder) :
    Measurable (physicalWeightedInput source tau root speed rootWeight f remainder V) := by
  have cutoff : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables dimension source.incidence |
      ∀ edge : source.incidence.Edge, ‖(state.1 edge).2‖ ≤ speed} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun edge => measurableSet_le (by fun_prop) measurable_const
  have gaussian : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables dimension source.incidence =>
      Real.exp (rootWeight * ‖(state.1 root).2‖ ^ 2)) := by fun_prop
  exact (ENNReal.measurable_ofReal.comp
    (gaussian.fun_mul (measurable_subleadingInputQ source tau f remainder measurableF measurableR V).abs)).ite
      cutoff measurable_const

variable (parameters : MoleculeData.Definition320TParameters) (molecule : LabeledMolecule)
  (member : MoleculeData.ExactIsTRepresentative parameters molecule)
  (hasAtom : Nonempty molecule.data.incidence.Atom)

local notation "Unique" => And.left (And.right (And.right (And.right member)))
local notation "Connected" => section14_exact_T_connected member
local notation "Boundary" => molecule.section14RootBoundary Unique Connected hasAtom
local notation "Root" => molecule.section14RootSegmentFixedTop Unique Connected hasAtom
local notation "Target" => molecule.section14RegularizedData Unique Connected hasAtom
  (And.left (And.right (And.right member)))
local notation "TargetWf" => molecule.section14RegularizedData_wellFormed Unique Connected hasAtom
  (And.left (And.right (And.right member)))
  (Eq.trans (And.left member) (Eq.symm (And.left (And.right member))))

/-- The original Gaussian/layerBeta/V/speed-weighted mixed physical input
and SAME case mask consume the genuine native class copies. The outer
BOTTOM marginal is still the original root source, and all C seed mass,
original phases and signed O clocks remain inside the SAME full Q. -/
theorem original_mixed_input_actual_tally_native_class_source
    (T : (Target).incidence.proposition1217Tally)
    (first second : Finset (Target).incidence.Atom)
    (originalSchedule : (Boundary).data.incidence.Definition73AtomLinearization)
    (original : (Boundary).data.incidence.Definition73AtomBranchPresentationFamily)
    (dimension : ℕ) {epsilon : ℝ} (positive : 0 < epsilon)
    (fixed : FixedTopPhase dimension (Boundary).data.incidence)
    (tau : PositiveLayerWidth) (speed beta : ℝ)
    (f remainder : PhasePoint dimension → ℝ) (V : Finset (Boundary).data.incidence.Edge)
    (measurableF : Measurable f) (measurableR : Measurable remainder)
    (mask : Definition73AllEdgeRealAssociatedVariables dimension (Target).incidence → ℝ≥0∞)
    (measurableMask : Measurable mask) :
    let Q := physicalWeightedInput (Boundary).data tau (Root).1.1 speed
      (Boltzmann.layerBeta parameters.L beta parameters.ell) f remainder V
    let schedule := Section14RootSegment.schedule Root originalSchedule
    let p := presentations Root original
    let native := retainedFixedTopKernel schedule (TargetWf).linePathWellFormed p epsilon
      (fun _ => fixed Root)
    let seeds := (clocklessPrefix (d := dimension) schedule (TargetWf).linePathWellFormed p epsilon
      (Target).incidence.atomCount le_rfl).map (readCollisionSeed schedule)
    let clocks := deferredClockWord (d := dimension) schedule (TargetWf).linePathWellFormed p epsilon
      (Target).incidence.atomCount le_rfl (Target).incidence.atomCount le_rfl
    let restore := (definition73AtomOutputHistoryMeasurableEquiv (d := dimension)
      (TargetWf).linePathWellFormed p).symm ∘ schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm
    (∫⁻ state, Q state * mask (stateCopy Root state)
      ∂retainedFixedTopKernel originalSchedule (Boundary).wellFormed.linePathWellFormed original epsilon fixed) =
      ∫⁻ bottom, ∫⁻ seed, ∫⁻ copies, ∫⁻ later,
        Q (stateRecover Root (restore later)) * mask (restore later)
        ∂clocks (nativeClassCopyRestore Target TargetWf first second schedule p (seed, copies))
        ∂ActualTwoSidedUnionClassSource.copyProduct Target TargetWf first second dimension
          (ActualTwoSidedUnionClassSource.classSplit Target TargetWf first second dimension
            (collisionSeedStarBlock Target TargetWf first second schedule p seed).2).1
        ∂seeds bottom
        ∂(native.map (fun state => definition73BottomEndPhaseRestriction state.1)) := by
  intro Q schedule p native seeds clocks restore
  have measurableQ := measurable_physicalWeightedInput (Boundary).data tau (Root).1.1 speed
    (Boltzmann.layerBeta parameters.L beta parameters.ell) f remainder V measurableF measurableR
  let test := fun state : Definition73AllEdgeRealAssociatedVariables dimension (Target).incidence =>
    Q (stateRecover Root state) * mask state
  have measurableTest : Measurable test :=
    (measurableQ.comp (measurable_stateRecover Root dimension)).fun_mul measurableMask
  have physical := Section14PhysicalActualTallyRawSource.original_mixed_input_actual_tally_raw_source
    parameters molecule member hasAtom T originalSchedule original dimension positive fixed
    tau speed beta f remainder V measurableF measurableR mask measurableMask
  change (∫⁻ state, Q state * mask (stateCopy Root state)
      ∂retainedFixedTopKernel originalSchedule (Boundary).wellFormed.linePathWellFormed original epsilon fixed) =
    ∫⁻ bottom, ∫⁻ state, test state
      ∂Section14ActualTallyRawSource.actual_tally_raw_source Target TargetWf T schedule p epsilon bottom
      ∂(native.map (fun state => definition73BottomEndPhaseRestriction state.1)) at physical
  rw [physical]
  apply lintegral_congr
  intro bottom
  exact (actual_tally_raw_source_native_class_copies (d := dimension)
    Target TargetWf T first second schedule p epsilon).2.2.2.2 bottom test measurableTest

end PhysicalConsumer

end
end Boltzmann.Molecule.Section14ActualTallyOverlapClockSource
