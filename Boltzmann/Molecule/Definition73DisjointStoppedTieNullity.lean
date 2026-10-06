module

public import Boltzmann.Molecule.Definition73DisjointTwoStepOutputLaw
public import Boltzmann.Molecule.Definition73GrowingLiveVolumeDomination
public import Boltzmann.Molecule.Definition73FourLineLocalTieNullity
public import Boltzmann.Molecule.Definition73TiedAtomPhaseCoordinates

/-!
# Equal-time nullity at an actual two-step stopping count

Locked source: arXiv:2408.07818v3, Definition 7.3, Remark 7.4(1)
and the finite construction in Proposition 7.5, printed pages 64--67.
Run the actual growing-history kernel from ordinary phase volume on ALL
original bottom ends, stopping immediately after two specified consecutive
atoms whose actual original incoming owner pairs are disjoint.

The last-two-output law is the genuine two-step law, not an assumed
product decomposition of its history input. Its four selected lines are
injective by actual within-atom branch distinctness and the supplied
cross-atom disjointness. The actual earlier live input is dominated by
ordinary ALL-line volume by the proved stopped-prefix induction. The
four-line local theorem therefore gives zero mass to equality of the two
new real output times. The original complementary lines remain present.

This concerns precisely that stopped prefix, not a projection of a full
future law or a whole associated-measure time-tie theorem. All bottom
phases, earlier output/time slots and genuine zero fibers are preserved.
No input factorization, input domination, time injectivity, chronological
order, contact/regularity, fixed-bottom absolute continuity, normalization
or physical-indicator premise is supplied. Positive dimension and radius
are exactly the existing local coarea/volume hypotheses.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private theorem injective_twoAtomIncomingLineSelection_of_disjoint
    (hpath : M.LinePathWellFormed) {first second : M.Atom}
    (firstPresentation : M.Definition73AtomBranchPresentation first)
    (secondPresentation : M.Definition73AtomBranchPresentation second)
    (disjoint : Disjoint
      ({M.lineOfEdge (M.portEdge firstPresentation.bottomFirst),
        M.lineOfEdge (M.portEdge firstPresentation.bottomSecond)} : Finset M.Line)
      ({M.lineOfEdge (M.portEdge secondPresentation.bottomFirst),
        M.lineOfEdge (M.portEdge secondPresentation.bottomSecond)} : Finset M.Line)) :
    Function.Injective
      (definition73TwoAtomIncomingLineSelection firstPresentation secondPresentation) := by
  let firstPair : M.BottomPortPair first :=
    ⟨firstPresentation.bottomFirst, firstPresentation.bottomSecond,
      firstPresentation.bottomFirst_ne_second, firstPresentation.bottomPortsAt_eq_pair⟩
  let secondPair : M.BottomPortPair second :=
    ⟨secondPresentation.bottomFirst, secondPresentation.bottomSecond,
      secondPresentation.bottomFirst_ne_second, secondPresentation.bottomPortsAt_eq_pair⟩
  have firstDistinct := firstPair.lineOfPortEdge_ne hpath
  have secondDistinct := secondPair.lineOfPortEdge_ne hpath
  have cross (firstLine : M.Line)
      (firstMember : firstLine ∈ ({M.lineOfEdge (M.portEdge firstPresentation.bottomFirst),
        M.lineOfEdge (M.portEdge firstPresentation.bottomSecond)} : Finset M.Line))
      (secondLine : M.Line)
      (secondMember : secondLine ∈ ({M.lineOfEdge (M.portEdge secondPresentation.bottomFirst),
        M.lineOfEdge (M.portEdge secondPresentation.bottomSecond)} : Finset M.Line)) :
      firstLine ≠ secondLine := by
    intro same
    exact (Finset.disjoint_left.mp disjoint) firstMember
      (by simpa only [same] using secondMember)
  have cross00 := cross (M.lineOfEdge (M.portEdge firstPresentation.bottomFirst)) (by simp)
    (M.lineOfEdge (M.portEdge secondPresentation.bottomFirst)) (by simp)
  have cross01 := cross (M.lineOfEdge (M.portEdge firstPresentation.bottomFirst)) (by simp)
    (M.lineOfEdge (M.portEdge secondPresentation.bottomSecond)) (by simp)
  have cross10 := cross (M.lineOfEdge (M.portEdge firstPresentation.bottomSecond)) (by simp)
    (M.lineOfEdge (M.portEdge secondPresentation.bottomFirst)) (by simp)
  have cross11 := cross (M.lineOfEdge (M.portEdge firstPresentation.bottomSecond)) (by simp)
    (M.lineOfEdge (M.portEdge secondPresentation.bottomSecond)) (by simp)
  rintro ⟨i, j⟩ ⟨k, l⟩ equal
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp_all [definition73TwoAtomIncomingLineSelection, firstPair, secondPair]

namespace RawIncidence.Definition73AtomLinearization

/-- The genuine ALL-bottom-volume stopped law, ending at these two
disjoint consecutive atoms, gives zero mass to equality of their last
two complete-output times. Actual earlier live domination is derived. -/
theorem definition73GrowingHistoryPrefixKernel_lastTwo_time_diagonal_null_of_disjoint
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (first : Fin M.atomCount) (nextBound : first.val + 1 < M.atomCount)
    (disjoint : Disjoint
      ({M.lineOfEdge (M.portEdge (presentations (schedule.atomAt first)).bottomFirst),
        M.lineOfEdge (M.portEdge (presentations (schedule.atomAt first)).bottomSecond)} :
        Finset M.Line)
      ({M.lineOfEdge (M.portEdge
          (presentations (schedule.atomAt ⟨first.val + 1, nextBound⟩)).bottomFirst),
        M.lineOfEdge (M.portEdge
          (presentations (schedule.atomAt ⟨first.val + 1, nextBound⟩)).bottomSecond)} :
        Finset M.Line)) :
    (((schedule.definition73GrowingHistoryPrefixKernel hpath presentations epsilon
        (first.val + 2) (Nat.succ_le_of_lt nextBound)) ∘ₘ
          (volume : Measure (Definition73BottomEndPhaseConfiguration d M))).map
      (definition73GrowingHistoryLastTwoOutputs first.val))
        {outputs | outputs.1.2 = outputs.2.2} = 0 := by
  let second : Fin M.atomCount := ⟨first.val + 1, nextBound⟩
  let firstPresentation := presentations (schedule.atomAt first)
  let secondPresentation := presentations (schedule.atomAt second)
  let selected := definition73TwoAtomIncomingLineSelection firstPresentation secondPresentation
  have selectionInjective : Function.Injective selected :=
    injective_twoAtomIncomingLineSelection_of_disjoint
      hpath firstPresentation secondPresentation disjoint
  let live := schedule.definition73GrowingLivePhaseReader (d := d)
    hpath presentations first.val (Nat.le_of_lt first.isLt)
  have liveMeasurable : Measurable live :=
    schedule.measurable_definition73GrowingLivePhaseReader
      hpath presentations first.val (Nat.le_of_lt first.isLt)
  let input : Measure (Definition73GrowingHistoryPrefix d M first.val) :=
    schedule.definition73GrowingHistoryPrefixKernel hpath presentations epsilon first.val
      (Nat.le_of_lt first.isLt) ∘ₘ
        (volume : Measure (Definition73BottomEndPhaseConfiguration d M))
  let localKernel := definition73FourLineParallelRegularContactKernel
    (d := d) (M.atomKind (schedule.atomAt first)) (M.atomKind (schedule.atomAt second))
    epsilon selected
  have readMeasurable := measurable_definition73GrowingHistoryLastTwoOutputs
    (d := d) (M := M) first.val
  have outputSquare :
      (schedule.definition73GrowingHistoryStepKernel hpath presentations second epsilon ∘ₖ
        schedule.definition73GrowingHistoryStepKernel hpath presentations first epsilon).map
          (definition73GrowingHistoryLastTwoOutputs first.val) =
        localKernel.comap live liveMeasurable := by
    apply Kernel.ext
    intro earlierData
    rw [Kernel.map_apply _ readMeasurable, Kernel.comap_apply]
    change ((schedule.definition73GrowingHistoryStepKernel hpath presentations second epsilon ∘ₖ
      schedule.definition73GrowingHistoryStepKernel hpath presentations first epsilon)
      earlierData).map (definition73GrowingHistoryLastTwoOutputs first.val) =
        definition73FourLineParallelRegularContactKernel
          (M.atomKind (schedule.atomAt first)) (M.atomKind (schedule.atomAt second))
          epsilon selected (live earlierData)
    rw [definition73FourLineParallelRegularContactKernel_apply]
    exact schedule.definition73GrowingHistoryStepKernel_twoOutputs_of_disjoint
      hpath presentations first nextBound epsilon disjoint earlierData
  have split :
      schedule.definition73GrowingHistoryPrefixKernel (d := d) hpath presentations epsilon
          (first.val + 2) (Nat.succ_le_of_lt nextBound) =
        (schedule.definition73GrowingHistoryStepKernel hpath presentations second epsilon ∘ₖ
          schedule.definition73GrowingHistoryStepKernel hpath presentations first epsilon) ∘ₖ
            schedule.definition73GrowingHistoryPrefixKernel hpath presentations epsilon first.val
              (Nat.le_of_lt first.isLt) := by
    rw [definition73GrowingHistoryPrefixKernel_succ,
      definition73GrowingHistoryPrefixKernel_succ, ← Kernel.comp_assoc]
  have stoppedMap :
      ((schedule.definition73GrowingHistoryPrefixKernel hpath presentations epsilon
          (first.val + 2) (Nat.succ_le_of_lt nextBound) ∘ₘ
            (volume : Measure (Definition73BottomEndPhaseConfiguration d M))).map
        (definition73GrowingHistoryLastTwoOutputs first.val)) =
          localKernel ∘ₘ input.map live := by
    rw [split, ← Measure.comp_assoc, Measure.map_comp _ _ readMeasurable, outputSquare,
      ← Kernel.comp_deterministic_eq_comap localKernel liveMeasurable,
      ← Measure.comp_assoc, Measure.deterministic_comp_eq_map liveMeasurable]
  rw [stoppedMap]
  exact definition73FourLineParallelRegularContactKernel_time_diagonal_null_of_le_volume
    hd he selected selectionInjective (M.atomKind (schedule.atomAt first))
    (M.atomKind (schedule.atomAt second)) (input.map live)
    (schedule.definition73GrowingHistoryPrefixKernel_live_le_volume
      hpath presentations hd he first.val (Nat.le_of_lt first.isLt))

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
