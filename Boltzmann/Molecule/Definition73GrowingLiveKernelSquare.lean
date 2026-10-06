module

public import Boltzmann.Molecule.Definition73GrowingLivePhaseReader
public import Boltzmann.Molecule.Definition73TwoLineRegularUpdate

/-!
# The actual growing-history step has the actual two-line live marginal

Locked source: arXiv:2408.07818v3, Definitions 3.1(2), 3.5 and
7.3, with Remark 7.4(1), printed pages 26--27 and 64--65. The
existing local history kernel reads precisely the two live phases at the
next atom's original bottom-port owners. Its complete output and event
time are appended to the actual growing carrier before applying the live
reader. The resulting kernel is proved equal to the independently defined
two-line update kernel pulled back along the current live reader.

The distinct owners are derived from the actual bottom-port pair and line
path certificate. The append square holds for arbitrary outputs, and the
incoming equality is the proved actual frontier theorem, not a supplied
phase alignment or distributional invariant. Kernel maps retain their
actual masses, including zero. All original lines and all prefix times
remain in the growing carrier; only its live marginal forgets those times.

No input factorization, input absolute continuity, real-time free transport,
chronological ordering, contact, regularity, event-time injectivity, Markov
normalization, stopped-history identification or physical claim is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization

open Classical MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The genuine next-output law is the original phase--time contact fiber
at the two actual current live phases, with its original atom kind. -/
theorem definition73GrowingHistoryLocalKernel_eq_live
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount) (epsilon : ℝ)
    (earlierData : Definition73GrowingHistoryPrefix d M index.val) :
    let presentation := presentations (schedule.atomAt index)
    let live := schedule.definition73GrowingLivePhaseReader hpath presentations index.val
      (Nat.le_of_lt index.isLt) earlierData
    schedule.definition73GrowingHistoryLocalKernel hpath presentations index epsilon earlierData =
      definition73PhaseTimeRegularContactKernel d (M.atomKind (schedule.atomAt index))
        (epsilon, (live (M.lineOfEdge (M.portEdge presentation.bottomFirst)),
          live (M.lineOfEdge (M.portEdge presentation.bottomSecond)))) := by
  simp only [definition73GrowingHistoryLocalKernel, definition73CausalHistoryPrefixKernel,
    Kernel.comap_apply, definition73CausalHistoryIncomingPhasePair_eq_growingLive]

/-- Append the actual local output to the full history and then read all
live phases: this is exactly the actual two-line update at the previous
live phase configuration. The two distinct owners are derived, not assumed. -/
theorem definition73GrowingHistoryStepKernel_map_live
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount) (epsilon : ℝ) :
    let presentation := presentations (schedule.atomAt index)
    let pair : M.BottomPortPair (schedule.atomAt index) :=
      ⟨presentation.bottomFirst, presentation.bottomSecond,
        presentation.bottomFirst_ne_second, presentation.bottomPortsAt_eq_pair⟩
    (schedule.definition73GrowingHistoryStepKernel (d := d)
      hpath presentations index epsilon).map
        (schedule.definition73GrowingLivePhaseReader hpath presentations (index.val + 1)
          (Nat.succ_le_of_lt index.isLt)) =
      (definition73TwoLineRegularUpdateKernel (M.atomKind (schedule.atomAt index)) epsilon
        (M.lineOfEdge (M.portEdge presentation.bottomFirst))
        (M.lineOfEdge (M.portEdge presentation.bottomSecond))
        (pair.lineOfPortEdge_ne hpath)).comap
          (schedule.definition73GrowingLivePhaseReader hpath presentations index.val
            (Nat.le_of_lt index.isLt))
          (schedule.measurable_definition73GrowingLivePhaseReader hpath presentations index.val
            (Nat.le_of_lt index.isLt)) := by
  dsimp only
  apply Kernel.ext
  intro earlierData
  have afterMeasurable := schedule.measurable_definition73GrowingLivePhaseReader
    (d := d) hpath presentations (index.val + 1) (Nat.succ_le_of_lt index.isLt)
  have appendMeasurable : Measurable (fun output : Definition73LocalPhaseTimeOutput d ↦
      definition73GrowingHistoryAppend index.val (earlierData, output)) :=
    (measurable_definition73GrowingHistoryAppend index.val).comp
      (measurable_const.prodMk measurable_id)
  rw [Kernel.map_apply _ afterMeasurable, Kernel.comap_apply,
    definition73GrowingHistoryStepKernel_apply,
    Measure.map_map afterMeasurable appendMeasurable,
    definition73GrowingHistoryLocalKernel_eq_live,
    definition73TwoLineRegularUpdateKernel_apply]
  apply congrArg (fun f : Definition73LocalPhaseTimeOutput d →
      Definition73LinePhaseConfiguration d M ↦
    (definition73PhaseTimeRegularContactKernel d (M.atomKind (schedule.atomAt index))
      (epsilon,
        (schedule.definition73GrowingLivePhaseReader hpath presentations index.val
          (Nat.le_of_lt index.isLt) earlierData
            (M.lineOfEdge (M.portEdge (presentations (schedule.atomAt index)).bottomFirst)),
          schedule.definition73GrowingLivePhaseReader hpath presentations index.val
            (Nat.le_of_lt index.isLt) earlierData
              (M.lineOfEdge (M.portEdge (presentations (schedule.atomAt index)).bottomSecond))))).map f)
  funext output
  exact schedule.definition73GrowingLivePhaseReader_append hpath presentations index earlierData output

end

end Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization
