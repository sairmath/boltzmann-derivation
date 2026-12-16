module

public import Boltzmann.Molecule.Definition73DisjointTwoStepLiveInputs
public import Boltzmann.Molecule.Definition73GrowingLiveKernelSquare
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Actual two-output law at a fixed growing-history input

Locked source: arXiv:2408.07818v3, Definition 7.3 and the finite
construction in Proposition 7.5, printed pages 64--67. The two transitions
are the actual consecutive growing-history kernels. The output reader
retains the complete ordered phase pair AND real time of each of their
two appended outputs, in first-then-second order.

For disjoint actual original owner pairs, the second local input is
unchanged for every first output by the genuine causal/live append law.
Consequently this conditional transition law at each FIXED earlier full
history is the product of the two genuine local phase--time fibers,
both evaluated at the before-first live phases. Actual local s-finiteness
is derived before using Tonelli; zero fibers retain their zero masses.

This is not a product decomposition of any history INPUT measure or an
independence assumption about its phase coordinates. All original bottom
phases and earlier time slots remain in the growing carrier. No contact,
regularity, chronological order, time injectivity, dimension/radius sign,
normalization, absolute continuity, time-nullity or physical claim is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The last TWO complete ordered phase/time outputs of an actual prefix,
with the earlier output first and the later output second. -/
def definition73GrowingHistoryLastTwoOutputs (count : ℕ)
    (history : Definition73GrowingHistoryPrefix d M (count + 2)) :
    Definition73LocalPhaseTimeOutput d × Definition73LocalPhaseTimeOutput d :=
  (history.2 (Fin.last count).castSucc, history.2 (Fin.last (count + 1)))

/-- Both full-output coordinate projections are measurable. -/
theorem measurable_definition73GrowingHistoryLastTwoOutputs (count : ℕ) :
    Measurable (definition73GrowingHistoryLastTwoOutputs (d := d) (M := M) count) := by
  unfold definition73GrowingHistoryLastTwoOutputs
  fun_prop

/-- Two literal appends are read back in their exact order, with neither
event time nor either ordered phase branch discarded. -/
theorem definition73GrowingHistoryLastTwoOutputs_append_append (count : ℕ)
    (earlierData : Definition73GrowingHistoryPrefix d M count)
    (firstOutput secondOutput : Definition73LocalPhaseTimeOutput d) :
    definition73GrowingHistoryLastTwoOutputs count
        (definition73GrowingHistoryAppend (count + 1)
          (definition73GrowingHistoryAppend count (earlierData, firstOutput), secondOutput)) =
      (firstOutput, secondOutput) := by
  simp only [definition73GrowingHistoryLastTwoOutputs, definition73GrowingHistoryAppend,
    Fin.snoc_castSucc, Fin.snoc_last]

namespace RawIncidence.Definition73AtomLinearization

/-- At any fixed earlier full history, the actual two-step output law for
disjoint actual owner pairs is the product of the two original local
phase--time fibers at BEFORE-first live phases. This asserts no
factorization of the earlier-history input distribution. -/
theorem definition73GrowingHistoryStepKernel_twoOutputs_of_disjoint
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (first : Fin M.atomCount) (nextBound : first.val + 1 < M.atomCount) (epsilon : ℝ)
    (disjoint : Disjoint
      ({M.lineOfEdge (M.portEdge (presentations (schedule.atomAt first)).bottomFirst),
        M.lineOfEdge (M.portEdge (presentations (schedule.atomAt first)).bottomSecond)} :
        Finset M.Line)
      ({M.lineOfEdge (M.portEdge
          (presentations (schedule.atomAt ⟨first.val + 1, nextBound⟩)).bottomFirst),
        M.lineOfEdge (M.portEdge
          (presentations (schedule.atomAt ⟨first.val + 1, nextBound⟩)).bottomSecond)} :
        Finset M.Line))
    (earlierData : Definition73GrowingHistoryPrefix d M first.val) :
    let second : Fin M.atomCount := ⟨first.val + 1, nextBound⟩
    let firstPresentation := presentations (schedule.atomAt first)
    let secondPresentation := presentations (schedule.atomAt second)
    let live := schedule.definition73GrowingLivePhaseReader hpath presentations first.val
      (Nat.le_of_lt first.isLt) earlierData
    ((schedule.definition73GrowingHistoryStepKernel hpath presentations second epsilon ∘ₖ
        schedule.definition73GrowingHistoryStepKernel hpath presentations first epsilon)
        earlierData).map (definition73GrowingHistoryLastTwoOutputs first.val) =
      (definition73PhaseTimeRegularContactKernel d (M.atomKind (schedule.atomAt first))
        (epsilon, (live (M.lineOfEdge (M.portEdge firstPresentation.bottomFirst)),
          live (M.lineOfEdge (M.portEdge firstPresentation.bottomSecond))))).prod
        (definition73PhaseTimeRegularContactKernel d (M.atomKind (schedule.atomAt second))
          (epsilon, (live (M.lineOfEdge (M.portEdge secondPresentation.bottomFirst)),
            live (M.lineOfEdge (M.portEdge secondPresentation.bottomSecond))))) := by
  let second : Fin M.atomCount := ⟨first.val + 1, nextBound⟩
  let firstPresentation := presentations (schedule.atomAt first)
  let secondPresentation := presentations (schedule.atomAt second)
  let live := schedule.definition73GrowingLivePhaseReader hpath presentations first.val
    (Nat.le_of_lt first.isLt) earlierData
  let firstLaw : Measure (Definition73LocalPhaseTimeOutput d) :=
    definition73PhaseTimeRegularContactKernel d (M.atomKind (schedule.atomAt first))
      (epsilon, (live (M.lineOfEdge (M.portEdge firstPresentation.bottomFirst)),
        live (M.lineOfEdge (M.portEdge firstPresentation.bottomSecond))))
  let secondLaw : Measure (Definition73LocalPhaseTimeOutput d) :=
    definition73PhaseTimeRegularContactKernel d (M.atomKind (schedule.atomAt second))
      (epsilon, (live (M.lineOfEdge (M.portEdge secondPresentation.bottomFirst)),
        live (M.lineOfEdge (M.portEdge secondPresentation.bottomSecond))))
  change ((schedule.definition73GrowingHistoryStepKernel hpath presentations second epsilon ∘ₖ
      schedule.definition73GrowingHistoryStepKernel hpath presentations first epsilon)
      earlierData).map (definition73GrowingHistoryLastTwoOutputs first.val) = firstLaw.prod secondLaw
  letI : IsSFiniteKernel
      (definition73PhaseTimeRegularContactKernel d (M.atomKind (schedule.atomAt first))) :=
    isSFiniteKernel_definition73PhaseTimeRegularContactKernel d (M.atomKind (schedule.atomAt first))
  letI : IsSFiniteKernel
      (definition73PhaseTimeRegularContactKernel d (M.atomKind (schedule.atomAt second))) :=
    isSFiniteKernel_definition73PhaseTimeRegularContactKernel d (M.atomKind (schedule.atomAt second))
  letI : SFinite firstLaw := inferInstance
  letI : SFinite secondLaw := inferInstance
  letI := schedule.isSFiniteKernel_definition73GrowingHistoryStepKernel
    (d := d) hpath presentations second epsilon
  have firstLocal :
      schedule.definition73GrowingHistoryLocalKernel hpath presentations first epsilon
        earlierData = firstLaw :=
    schedule.definition73GrowingHistoryLocalKernel_eq_live
      hpath presentations first epsilon earlierData
  have secondLocal (firstOutput : Definition73LocalPhaseTimeOutput d) :
      schedule.definition73GrowingHistoryLocalKernel hpath presentations second epsilon
        (definition73GrowingHistoryAppend first.val (earlierData, firstOutput)) = secondLaw := by
    have input := schedule.definition73CausalHistoryIncomingPhasePair_append_of_disjoint
      hpath presentations first second rfl disjoint earlierData firstOutput
    change schedule.definition73CausalHistoryIncomingPhasePair hpath presentations second
        (definition73GrowingHistoryPhaseProjection (first.val + 1)
          (definition73GrowingHistoryAppend first.val (earlierData, firstOutput))) =
      (live (M.lineOfEdge (M.portEdge secondPresentation.bottomFirst)),
        live (M.lineOfEdge (M.portEdge secondPresentation.bottomSecond))) at input
    simpa only [definition73GrowingHistoryLocalKernel, definition73CausalHistoryPrefixKernel,
      Kernel.comap_apply] using
      congrArg (fun pair ↦ definition73PhaseTimeRegularContactKernel d
        (M.atomKind (schedule.atomAt second)) (epsilon, pair)) input
  have readMeasurable := measurable_definition73GrowingHistoryLastTwoOutputs
    (d := d) (M := M) first.val
  have firstAppendMeasurable : Measurable (fun output : Definition73LocalPhaseTimeOutput d ↦
      definition73GrowingHistoryAppend first.val (earlierData, output)) :=
    (measurable_definition73GrowingHistoryAppend first.val).comp
      (measurable_const.prodMk measurable_id)
  apply Measure.ext_of_lintegral _
  intro test htest
  have testRead : Measurable (fun history : Definition73GrowingHistoryPrefix d M (first.val + 2) ↦
      test (definition73GrowingHistoryLastTwoOutputs first.val history)) :=
    htest.comp readMeasurable
  rw [lintegral_map htest readMeasurable, Kernel.lintegral_comp _ _ _ testRead]
  have innerMeasurable : Measurable
      (fun middle : Definition73GrowingHistoryPrefix d M (first.val + 1) ↦
        ∫⁻ final, test (definition73GrowingHistoryLastTwoOutputs first.val final)
          ∂schedule.definition73GrowingHistoryStepKernel hpath presentations second epsilon middle) :=
    testRead.lintegral_kernel
  rw [schedule.definition73GrowingHistoryStepKernel_apply
      hpath presentations first epsilon earlierData,
    firstLocal, lintegral_map innerMeasurable firstAppendMeasurable,
    lintegral_prod _ htest.aemeasurable]
  apply lintegral_congr
  intro firstOutput
  have secondAppendMeasurable : Measurable (fun output : Definition73LocalPhaseTimeOutput d ↦
      definition73GrowingHistoryAppend (first.val + 1)
        (definition73GrowingHistoryAppend first.val (earlierData, firstOutput), output)) :=
    (measurable_definition73GrowingHistoryAppend (first.val + 1)).comp
      (measurable_const.prodMk measurable_id)
  rw [schedule.definition73GrowingHistoryStepKernel_apply
      hpath presentations second epsilon
        (definition73GrowingHistoryAppend first.val (earlierData, firstOutput)),
    secondLocal, lintegral_map testRead secondAppendMeasurable]
  apply lintegral_congr
  intro secondOutput
  exact congrArg test
    (definition73GrowingHistoryLastTwoOutputs_append_append first.val
      earlierData firstOutput secondOutput)

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
