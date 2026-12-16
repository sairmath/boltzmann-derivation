module

public import Boltzmann.Molecule.Definition73CollisionJointReversal
public import Boltzmann.Molecule.Definition73GrowingLiveKernelSquare

/-!
# Exact native all-line joint reversal of one actual local update

Locked source: Definition 7.3(1)--(2), (7.3)--(7.4), and Remark 7.7.
The existing ordered two-line chart isolates the actual two distinct
particle-line owners and retains EVERY complementary original line. The
genuine forward and reverse C contact kernels are lifted through this
chart, retaining the real event time as well as the full line state.

The SAME measurable nonnegative test sees the complete input line state,
the signed time, and the complete output line state. The native all-line
volume identity follows from the proved pair identity and exact native
complement-volume Tonelli. No singular prefix is replaced by volume, no
prefix marginal is assumed, and neither local zero fibers nor spectator
coordinates are erased. The actual growing-history consumer explicitly
converts its `(phase pair,time)` output order to `(time,all-line state)`.

The O variant retains its genuine overlap contact law and original time;
it does not use C velocity/time reversal. Backward-prefix recursion, mixed
fixed-bottom parameters, global cut assembly and unrestricted Delta remain
outside this one-step result.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LiveLineJointReversal

open Classical MeasureTheory ProbabilityTheory CollisionJointReversal
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (first second : M.Line) (distinct : first ≠ second)

local notation "Pair" => PhasePoint d × PhasePoint d
local notation "Lines" => Definition73LinePhaseConfiguration d M
local notation "Rest" => {line : M.Line // ¬ (line = first ∨ line = second)} → PhasePoint d
local notation "chart" => definition73TwoLinePhaseMeasurableEquiv (d := d) first second distinct

private def liftPairKernel (kernel : Kernel Pair (ℝ × Pair)) [IsSFiniteKernel kernel] :
    Kernel Lines (ℝ × Lines) :=
  ((kernel ∥ₖ (Kernel.id : Kernel Rest Rest)).comap (chart) (chart).measurable).map
    (fun pair : (ℝ × Pair) × Rest => (pair.1.1, (chart).symm (pair.1.2, pair.2)))

private theorem measurable_liftReader :
    Measurable (fun pair : (ℝ × Pair) × Rest =>
      (pair.1.1, (chart).symm (pair.1.2, pair.2))) :=
  (measurable_fst.comp measurable_fst).prodMk
    ((chart).symm.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

private theorem isSFiniteKernel_liftPairKernel
    (kernel : Kernel Pair (ℝ × Pair)) [IsSFiniteKernel kernel] :
    IsSFiniteKernel (liftPairKernel first second distinct kernel) := by
  unfold liftPairKernel
  infer_instance

private theorem liftPairKernel_apply
    (kernel : Kernel Pair (ℝ × Pair)) [IsSFiniteKernel kernel] (input : Lines) :
    liftPairKernel first second distinct kernel input =
      (kernel ((chart) input).1).map
        (fun output : ℝ × Pair => (output.1, (chart).symm (output.2, ((chart) input).2))) := by
  rw [liftPairKernel, Kernel.map_apply _ (measurable_liftReader first second distinct),
    Kernel.comap_apply, Kernel.parallelComp_apply, Kernel.id_apply, Measure.prod_dirac,
    Measure.map_map (measurable_liftReader first second distinct) measurable_prodMk_right]
  rfl

private theorem liftPairKernel_apply_update
    (kernel : Kernel Pair (ℝ × Pair)) [IsSFiniteKernel kernel] (input : Lines) :
    liftPairKernel first second distinct kernel input =
      (kernel (input first, input second)).map (fun output : ℝ × Pair =>
        (output.1, Function.update (Function.update input first output.2.1) second output.2.2)) := by
  rw [liftPairKernel_apply]
  have inputPair : ((chart) input).1 = (input first, input second) :=
    congrArg Prod.fst (definition73TwoLinePhaseMeasurableEquiv_apply first second distinct input)
  rw [inputPair]
  apply congrArg (fun reader => (kernel (input first, input second)).map reader)
  funext output
  apply Prod.ext
  · rfl
  apply (chart).injective
  rw [(chart).apply_symm_apply,
    definition73TwoLinePhaseMeasurableEquiv_update first second distinct input output.2]

private theorem lintegral_liftPairKernel_joint
    (kernel : Kernel Pair (ℝ × Pair)) [IsSFiniteKernel kernel]
    {Q : ℝ × (Lines × Lines) → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ input : Lines, ∫⁻ output, Q (output.1, (input, output.2))
      ∂liftPairKernel first second distinct kernel input) =
      ∫⁻ rest : Rest, ∫⁻ pair : Pair, ∫⁻ output,
        Q (output.1, ((chart).symm (pair, rest), (chart).symm (output.2, rest)))
          ∂kernel pair := by
  letI := isSFiniteKernel_liftPairKernel first second distinct kernel
  letI : SigmaFinite (volume : Measure Rest) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  let test : Pair × Rest → ℝ≥0∞ := fun coordinates =>
    ∫⁻ output, Q (output.1,
      ((chart).symm coordinates, (chart).symm (output.2, coordinates.2)))
        ∂kernel coordinates.1
  have htest : Measurable test := by
    have hcoordinates : Measurable (fun p : (Pair × Rest) × (ℝ × Pair) =>
        (p.2.1, ((chart).symm p.1, (chart).symm (p.2.2, p.1.2)))) :=
      (measurable_fst.comp measurable_snd).prodMk
        (((chart).symm.measurable.comp measurable_fst).prodMk
          ((chart).symm.measurable.comp
            ((measurable_snd.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst))))
    exact (hQ.comp hcoordinates).lintegral_kernel_prod_right'
      (κ := kernel.comap Prod.fst measurable_fst)
  have hread (input : Lines) :
      (∫⁻ output, Q (output.1, (input, output.2))
        ∂liftPairKernel first second distinct kernel input) = test ((chart) input) := by
    have testMeasurable : Measurable (fun output : ℝ × Lines =>
        Q (output.1, (input, output.2))) :=
      hQ.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    have readerMeasurable : Measurable (fun output : ℝ × Pair =>
        (output.1, (chart).symm (output.2, ((chart) input).2))) :=
      measurable_fst.prodMk
        ((chart).symm.measurable.comp (measurable_snd.prodMk measurable_const))
    rw [liftPairKernel_apply, lintegral_map testMeasurable readerMeasurable]
    simp only [test, (chart).symm_apply_apply]
  calc
    _ = ∫⁻ input : Lines, test ((chart) input) := lintegral_congr hread
    _ = ∫⁻ coordinates : Pair × Rest, test coordinates
        ∂(volume : Measure Pair).prod (volume : Measure Rest) :=
      (measurePreserving_definition73TwoLinePhaseMeasurableEquiv first second distinct).lintegral_comp
        htest
    _ = _ := lintegral_prod_symm _ htest.aemeasurable

/-- Actual forward local update, retaining time and every original line.
The native local kernel, not a prescribed output or a support condition,
determines the updated pair. -/
def forwardLiveLineKernel (kind : AtomKind) (epsilon : ℝ) : Kernel Lines (ℝ × Lines) :=
  letI := isSFiniteKernel_definition73RegularContactKernel d kind
  liftPairKernel first second distinct
    ((definition73RegularContactKernel d kind).comap
      (fun pair : Pair => (epsilon, pair)) (measurable_const.prodMk measurable_id))

/-- Actual reverse C update on the same two original line identities.
Its recovered bottom phases overwrite only those two coordinates. -/
def reverseCollisionLiveLineKernel (epsilon : ℝ) : Kernel Lines (ℝ × Lines) :=
  letI := isSFiniteKernel_reverseContactKernel d epsilon
  liftPairKernel first second distinct (reverseContactKernel d epsilon)

theorem isSFiniteKernel_forwardLiveLineKernel (kind : AtomKind) (epsilon : ℝ) :
    IsSFiniteKernel (forwardLiveLineKernel (d := d) first second distinct kind epsilon) := by
  letI := isSFiniteKernel_definition73RegularContactKernel d kind
  unfold forwardLiveLineKernel
  exact isSFiniteKernel_liftPairKernel first second distinct _

theorem isSFiniteKernel_reverseCollisionLiveLineKernel (epsilon : ℝ) :
    IsSFiniteKernel (reverseCollisionLiveLineKernel (d := d) first second distinct epsilon) := by
  letI := isSFiniteKernel_reverseContactKernel d epsilon
  unfold reverseCollisionLiveLineKernel
  exact isSFiniteKernel_liftPairKernel first second distinct _

/-- The genuine local serial kernel writes the two original line phases
and retains its original signed time; every spectator line is untouched. -/
theorem forwardLiveLineKernel_apply (kind : AtomKind) (epsilon : ℝ) (input : Lines) :
    forwardLiveLineKernel first second distinct kind epsilon input =
      (definition73RegularContactKernel d kind (epsilon, (input first, input second))).map
        (fun output : ℝ × Pair => (output.1,
          Function.update (Function.update input first output.2.1) second output.2.2)) := by
  letI := isSFiniteKernel_definition73RegularContactKernel d kind
  exact liftPairKernel_apply_update first second distinct _ input

/-- The SAME forward fiber in the actual growing-history output order:
the contact law produces `(phase pair,time)`, and the reader retains that
time while writing the actual two-line update. -/
theorem forwardLiveLineKernel_apply_phaseTime
    (kind : AtomKind) (epsilon : ℝ) (input : Lines) :
    forwardLiveLineKernel first second distinct kind epsilon input =
      (definition73PhaseTimeRegularContactKernel d kind (epsilon, (input first, input second))).map
        (fun output : Definition73LocalPhaseTimeOutput d => (output.2,
          Function.update (Function.update input first output.1.1) second output.1.2)) := by
  have hreader : Measurable (fun output : Definition73LocalPhaseTimeOutput d => (output.2,
      Function.update (Function.update input first output.1.1) second output.1.2)) := by
    fun_prop
  rw [forwardLiveLineKernel_apply, definition73PhaseTimeRegularContactKernel_apply,
    Measure.map_map hreader (definition73LocalTimePhaseSwap d).measurable]
  rfl

/-- The reverse fiber uses the actual time/bottom pair supplied by the
reverse contact kernel, retaining the SAME complementary original lines. -/
theorem reverseCollisionLiveLineKernel_apply (epsilon : ℝ) (top : Lines) :
    reverseCollisionLiveLineKernel first second distinct epsilon top =
      (reverseContactKernel d epsilon (top first, top second)).map
        (fun output : ℝ × Pair => (output.1,
          Function.update (Function.update top first output.2.1) second output.2.2)) := by
  letI := isSFiniteKernel_reverseContactKernel d epsilon
  exact liftPairKernel_apply_update first second distinct _ top

/-- Every original spectator coordinate is literally unchanged by the
reader, without an almost-everywhere or contact-support premise. -/
theorem update_spectator (input : Lines) (output : Pair) (line : M.Line)
    (notFirst : line ≠ first) (notSecond : line ≠ second) :
    Function.update (Function.update input first output.1) second output.2 line = input line := by
  simp [notFirst, notSecond]

include distinct in
/-- The original ordered local output is recovered by reading the SAME
two distinct actual owner lines after the update. This is pointwise and
requires no contact or almost-everywhere restriction. -/
theorem update_pair (input : Lines) (output : Pair) :
    ((Function.update (Function.update input first output.1) second output.2) first,
     (Function.update (Function.update input first output.1) second output.2) second) = output := by
  apply Prod.ext <;> simp [distinct]

/-- Exact C joint reversal under native ALL-line volume, retaining the
SAME test of the full original input, signed time and full original output.
No singular stopped-history law is replaced by that reference volume. -/
theorem lintegral_forwardCollisionLiveLine_eq_reverse (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon)
    {Q : ℝ × (Lines × Lines) → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ input : Lines, ∫⁻ output, Q (output.1, (input, output.2))
      ∂forwardLiveLineKernel first second distinct .C epsilon input) =
      ∫⁻ top : Lines, ∫⁻ output, Q (output.1, (output.2, top))
        ∂reverseCollisionLiveLineKernel first second distinct epsilon top := by
  letI := isSFiniteKernel_definition73RegularContactKernel d .C
  letI := isSFiniteKernel_reverseContactKernel d epsilon
  let forward : Kernel Pair (ℝ × Pair) :=
    (definition73RegularContactKernel d .C).comap
      (fun pair : Pair => (epsilon, pair)) (measurable_const.prodMk measurable_id)
  have hswapped : Measurable (fun p : ℝ × (Lines × Lines) => Q (p.1, (p.2.2, p.2.1))) :=
    hQ.comp (by fun_prop)
  change (∫⁻ input : Lines, ∫⁻ output, Q (output.1, (input, output.2))
      ∂liftPairKernel first second distinct forward input) =
    ∫⁻ top : Lines, ∫⁻ output, Q (output.1, (output.2, top))
      ∂liftPairKernel first second distinct (reverseContactKernel d epsilon) top
  rw [lintegral_liftPairKernel_joint first second distinct forward hQ,
    lintegral_liftPairKernel_joint first second distinct (reverseContactKernel d epsilon) hswapped]
  apply lintegral_congr
  intro rest
  have testMeasurable : Measurable (fun p : ℝ × (Pair × Pair) =>
      Q (p.1, ((chart).symm (p.2.1, rest), (chart).symm (p.2.2, rest)))) :=
    hQ.comp (measurable_fst.prodMk
      (((chart).symm.measurable.comp
        ((measurable_fst.comp measurable_snd).prodMk measurable_const)).prodMk
        ((chart).symm.measurable.comp
          ((measurable_snd.comp measurable_snd).prodMk measurable_const))))
  exact lintegral_collisionRegularContact_eq_reverseContactKernel hd he testMeasurable

/-- Equality of the full native-volume C joint measures, not merely their
live-phase marginals. The reverse joint coordinate order is explicit. -/
theorem forwardCollisionLiveLine_jointMeasure_reversal (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon) :
    ((volume : Measure Lines) ⊗ₘ forwardLiveLineKernel first second distinct .C epsilon).map
      (fun p : Lines × (ℝ × Lines) => (p.2.1, (p.1, p.2.2))) =
    ((volume : Measure Lines) ⊗ₘ reverseCollisionLiveLineKernel first second distinct epsilon).map
      (fun p : Lines × (ℝ × Lines) => (p.2.1, (p.2.2, p.1))) := by
  letI : SigmaFinite (volume : Measure Lines) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI := isSFiniteKernel_forwardLiveLineKernel (d := d) first second distinct .C epsilon
  letI := isSFiniteKernel_reverseCollisionLiveLineKernel (d := d) first second distinct epsilon
  have forwardMeasurable : Measurable (fun p : Lines × (ℝ × Lines) =>
      (p.2.1, (p.1, p.2.2))) := by fun_prop
  have reverseMeasurable : Measurable (fun p : Lines × (ℝ × Lines) =>
      (p.2.1, (p.2.2, p.1))) := by fun_prop
  apply Measure.ext_of_lintegral _
  intro Q hQ
  have testForward : Measurable (fun p : Lines × (ℝ × Lines) => Q (p.2.1, (p.1, p.2.2))) :=
    hQ.comp forwardMeasurable
  have testReverse : Measurable (fun p : Lines × (ℝ × Lines) => Q (p.2.1, (p.2.2, p.1))) :=
    hQ.comp reverseMeasurable
  rw [lintegral_map hQ forwardMeasurable, lintegral_map hQ reverseMeasurable,
    Measure.lintegral_compProd testForward, Measure.lintegral_compProd testReverse]
  exact lintegral_forwardCollisionLiveLine_eq_reverse first second distinct hd he hQ

/-- O reverses only the input/output placement in a joint test: its actual
phase pair is unchanged and its original signed overlap time is retained.
This is an equality under EVERY input measure, not a C time reversal. -/
theorem lintegral_forwardOverlapLiveLine_joint_symmetry (epsilon : ℝ) (mu : Measure Lines)
    {Q : ℝ × (Lines × Lines) → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ input, ∫⁻ output, Q (output.1, (input, output.2))
      ∂forwardLiveLineKernel first second distinct .O epsilon input ∂mu) =
      ∫⁻ input, ∫⁻ output, Q (output.1, (output.2, input))
        ∂forwardLiveLineKernel first second distinct .O epsilon input ∂mu := by
  apply lintegral_congr
  intro input
  have hforward : Measurable (fun output : ℝ × Lines => Q (output.1, (input, output.2))) :=
    hQ.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hreverse : Measurable (fun output : ℝ × Lines => Q (output.1, (output.2, input))) :=
    hQ.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have hreader : Measurable (fun output : ℝ × Pair => (output.1,
      Function.update (Function.update input first output.2.1) second output.2.2)) := by
    fun_prop
  simp_rw [forwardLiveLineKernel_apply]
  rw [lintegral_map hforward hreader, lintegral_map hreverse hreader]
  by_cases contact : ∃ t ∈ definition73IncomingTimes
      ((input first).1 - (input second).1) ((input first).2 - (input second).2),
        ‖(input first).1 - (input second).1 + t • ((input first).2 - (input second).2)‖ = epsilon
  · obtain ⟨time, incoming, radius⟩ := contact
    simp_rw [definition73RegularContactKernel_eq_dirac .O (input first, input second) incoming radius]
    rw [lintegral_dirac, lintegral_dirac]
    simp only [definition73SerialOutput, Function.update_eq_self]
  · simp_rw [definition73RegularContactKernel_eq_zero .O epsilon (input first, input second) contact]
    simp only [lintegral_zero_measure]

end

end Boltzmann.Molecule.LiveLineJointReversal

namespace Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization

open Classical MeasureTheory ProbabilityTheory LiveLineJointReversal
open scoped ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The next actual growing-history step, read as its new event time and
complete live line configuration, is the constructed forward live kernel.
The actual bottom-port owners are proved distinct by line well-formedness;
the phase/time carrier swap is explicit and all spectator lines survive. -/
theorem growingHistoryStepKernel_map_time_live
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount) (epsilon : ℝ)
    (earlierData : Definition73GrowingHistoryPrefix d M index.val) :
    let presentation := presentations (schedule.atomAt index)
    let pair : M.BottomPortPair (schedule.atomAt index) :=
      ⟨presentation.bottomFirst, presentation.bottomSecond,
        presentation.bottomFirst_ne_second, presentation.bottomPortsAt_eq_pair⟩
    (schedule.definition73GrowingHistoryStepKernel hpath presentations index epsilon earlierData).map
      (fun later : Definition73GrowingHistoryPrefix d M (index.val + 1) =>
        ((later.2 (Fin.last index.val)).2,
          schedule.definition73GrowingLivePhaseReader hpath presentations (index.val + 1)
            (Nat.succ_le_of_lt index.isLt) later)) =
      forwardLiveLineKernel
        (M.lineOfEdge (M.portEdge presentation.bottomFirst))
        (M.lineOfEdge (M.portEdge presentation.bottomSecond)) (pair.lineOfPortEdge_ne hpath)
        (M.atomKind (schedule.atomAt index)) epsilon
        (schedule.definition73GrowingLivePhaseReader hpath presentations index.val
          (Nat.le_of_lt index.isLt) earlierData) := by
  dsimp only
  have readMeasurable : Measurable (fun later : Definition73GrowingHistoryPrefix d M (index.val + 1) =>
      ((later.2 (Fin.last index.val)).2,
        schedule.definition73GrowingLivePhaseReader hpath presentations (index.val + 1)
          (Nat.succ_le_of_lt index.isLt) later)) :=
    (measurable_snd.comp ((measurable_pi_apply (Fin.last index.val)).comp measurable_snd)).prodMk
      (schedule.measurable_definition73GrowingLivePhaseReader
        hpath presentations (index.val + 1) (Nat.succ_le_of_lt index.isLt))
  have appendMeasurable : Measurable (fun output : Definition73LocalPhaseTimeOutput d =>
      definition73GrowingHistoryAppend index.val (earlierData, output)) :=
    (measurable_definition73GrowingHistoryAppend index.val).comp
      (measurable_const.prodMk measurable_id)
  rw [schedule.definition73GrowingHistoryStepKernel_apply,
    Measure.map_map readMeasurable appendMeasurable,
    schedule.definition73GrowingHistoryLocalKernel_eq_live,
    definition73PhaseTimeRegularContactKernel_apply,
    Measure.map_map (readMeasurable.comp appendMeasurable)
      (definition73LocalTimePhaseSwap d).measurable,
    forwardLiveLineKernel_apply]
  apply congrArg (fun reader => (definition73RegularContactKernel d
    (M.atomKind (schedule.atomAt index))
    (epsilon,
      (schedule.definition73GrowingLivePhaseReader hpath presentations index.val
        (Nat.le_of_lt index.isLt) earlierData
          (M.lineOfEdge (M.portEdge (presentations (schedule.atomAt index)).bottomFirst)),
       schedule.definition73GrowingLivePhaseReader hpath presentations index.val
        (Nat.le_of_lt index.isLt) earlierData
          (M.lineOfEdge (M.portEdge (presentations (schedule.atomAt index)).bottomSecond))))).map reader)
  funext output
  apply Prod.ext
  · simp only [Function.comp_apply, definition73LocalTimePhaseSwap_apply,
      definition73GrowingHistoryAppend, Fin.snoc_last]
  · exact schedule.definition73GrowingLivePhaseReader_append hpath presentations index
      earlierData (output.2, output.1)

end
end Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization
