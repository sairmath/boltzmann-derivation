module

public import Boltzmann.Molecule.Definition73GrowingHistoryRecursion
public import Boltzmann.Molecule.Definition73GrowingLivePhaseReader
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Actual backward growing-prefix law at count zero

The source measure here is exactly original-bottom phase volume bound to
the EXISTING growing-prefix kernel stopped at zero. The backward kernel
uses the inverse of the established literal bottom/line phase equivalence
and the unique empty Fin 0 history. Thus every original bottom label and
every original line, including empty lines, is retained.

The joint identity pairs the actual growing-live reader with the COMPLETE
zero-prefix history. Its right side is native ALL-line volume composed
with the constructed deterministic backward kernel. The original source
and the marginal equality are derived, not postulated. Markovness is proved
only for this zero-step backward kernel; no contact fiber is normalized.

All real radii, natural dimensions and empty carriers are allowed. The
supplied line-path certificate, schedule and presentation family are the
ones used by the actual forward-prefix construction. No positive-time
backward recursion, physical source acceptance, unrestricted Delta or
source/cut gluing equality is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.BackwardPrefixBase

open Classical MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The literal initial history already used by the actual growing-prefix
recursion: original bottom phases and no visited atom-output coordinate. -/
def zeroHistorySeed (bottom : Definition73BottomEndPhaseConfiguration d M) :
    Definition73GrowingHistoryPrefix d M 0 :=
  (bottom, fun index : Fin 0 => Fin.elim0 index)

theorem measurable_zeroHistorySeed :
    Measurable (zeroHistorySeed (d := d) (M := M)) :=
  measurable_id.prodMk measurable_const

/-- Recover the ORIGINAL bottom tuple from the supplied all-line phases,
using the proved inverse carrier equivalence, and retain the empty history. -/
def backwardZeroHistory (hpath : M.LinePathWellFormed)
    (live : Definition73LinePhaseConfiguration d M) :
    Definition73GrowingHistoryPrefix d M 0 :=
  zeroHistorySeed ((definition73BottomEndToLinePhaseMeasurableEquiv hpath.lineEnds d).symm live)

theorem measurable_backwardZeroHistory (hpath : M.LinePathWellFormed) :
    Measurable (backwardZeroHistory (d := d) hpath) :=
  measurable_zeroHistorySeed.comp
    (definition73BottomEndToLinePhaseMeasurableEquiv hpath.lineEnds d).symm.measurable

/-- Reindexing an original bottom tuple and reconstructing it gives the
same literal zero history, not merely an equinumerous representation. -/
theorem backwardZeroHistory_reindex (hpath : M.LinePathWellFormed)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    backwardZeroHistory hpath
        (definition73BottomEndToLinePhaseMeasurableEquiv hpath.lineEnds d bottom) =
      zeroHistorySeed bottom := by
  unfold backwardZeroHistory
  rw [(definition73BottomEndToLinePhaseMeasurableEquiv hpath.lineEnds d).symm_apply_apply]

/-- At zero, the EXISTING live reader is precisely the original
bottom-to-line reindexing; this statement holds for every zero history. -/
theorem actualZeroLive_eq_reindex
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hzero : 0 ≤ M.atomCount) (history : Definition73GrowingHistoryPrefix d M 0) :
    schedule.definition73GrowingLivePhaseReader hpath presentations 0 hzero history =
      definition73BottomEndToLinePhaseMeasurableEquiv hpath.lineEnds d history.1 := by
  rw [schedule.definition73GrowingLivePhaseReader_zero]
  funext line
  change history.1 (hpath.lineEnds.bottomEndOf line) =
    (MeasurableEquiv.piCongrLeft (fun _ : M.Line => PhasePoint d)
      hpath.lineEnds.lineEquivBottomEnd.symm) history.1 line
  have read := MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : M.Line => PhasePoint d)
    hpath.lineEnds.lineEquivBottomEnd.symm history.1
    (hpath.lineEnds.lineEquivBottomEnd line)
  rw [Equiv.symm_apply_apply] at read
  exact read.symm

/-- The reconstructed zero history has exactly the supplied actual live
configuration, at every original line, including atom-free lines. -/
theorem actualZeroLive_backwardZeroHistory
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hzero : 0 ≤ M.atomCount) (live : Definition73LinePhaseConfiguration d M) :
    schedule.definition73GrowingLivePhaseReader hpath presentations 0 hzero
        (backwardZeroHistory hpath live) = live := by
  rw [actualZeroLive_eq_reindex]
  change definition73BottomEndToLinePhaseMeasurableEquiv hpath.lineEnds d
    ((definition73BottomEndToLinePhaseMeasurableEquiv hpath.lineEnds d).symm live) = live
  exact (definition73BottomEndToLinePhaseMeasurableEquiv hpath.lineEnds d).apply_symm_apply live

/-- Reading and reconstructing a zero-prefix history recovers its entire
original bottom tuple and its unique empty output function pointwise. -/
theorem backwardZeroHistory_actualZeroLive
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hzero : 0 ≤ M.atomCount) (history : Definition73GrowingHistoryPrefix d M 0) :
    backwardZeroHistory hpath
        (schedule.definition73GrowingLivePhaseReader hpath presentations 0 hzero history) =
      history := by
  rw [actualZeroLive_eq_reindex, backwardZeroHistory_reindex]
  apply Prod.ext
  · rfl
  · funext index
    exact Fin.elim0 index

/-- The backward-prefix base law is constructed from the genuine inverse
bottom/line representation. It is not supplied by a marginal hypothesis. -/
def backwardPrefixZero (hpath : M.LinePathWellFormed) :
    Kernel (Definition73LinePhaseConfiguration d M) (Definition73GrowingHistoryPrefix d M 0) :=
  Kernel.deterministic (backwardZeroHistory hpath) (measurable_backwardZeroHistory hpath)

theorem isMarkovKernel_backwardPrefixZero (hpath : M.LinePathWellFormed) :
    IsMarkovKernel (backwardPrefixZero (d := d) hpath) := by
  unfold backwardPrefixZero
  infer_instance

theorem isSFiniteKernel_backwardPrefixZero (hpath : M.LinePathWellFormed) :
    IsSFiniteKernel (backwardPrefixZero (d := d) hpath) := by
  letI := isMarkovKernel_backwardPrefixZero (d := d) hpath
  infer_instance

/-- Exactly the original-bottom-volume input to the existing actual
zero-prefix kernel. No alternative source or live marginal is substituted. -/
def actualZeroHistoryMeasure
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (hzero : 0 ≤ M.atomCount) : Measure (Definition73GrowingHistoryPrefix d M 0) :=
  (schedule.definition73GrowingHistoryPrefixKernel hpath presentations epsilon 0 hzero) ∘ₘ
    (volume : Measure (Definition73BottomEndPhaseConfiguration d M))

/-- The deterministic source formula is derived by reducing the actual
existing forward recursion at zero, rather than defining a substitute law. -/
theorem actualZeroHistoryMeasure_eq_map
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (hzero : 0 ≤ M.atomCount) :
    actualZeroHistoryMeasure (d := d) schedule hpath presentations epsilon hzero =
      (volume : Measure (Definition73BottomEndPhaseConfiguration d M)).map zeroHistorySeed := by
  rw [actualZeroHistoryMeasure,
    schedule.definition73GrowingHistoryPrefixKernel_zero hpath presentations epsilon hzero,
    Measure.deterministic_comp_eq_map]
  rfl

theorem sFinite_actualZeroHistoryMeasure
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (hzero : 0 ≤ M.atomCount) :
    SFinite (actualZeroHistoryMeasure (d := d) schedule hpath presentations epsilon hzero) := by
  letI : SigmaFinite (volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
    change SigmaFinite (Measure.pi fun _ : M.BottomEnd => (volume : Measure (PhasePoint d)))
    exact Measure.pi.sigmaFinite _
  rw [actualZeroHistoryMeasure_eq_map]
  infer_instance

/-- Exact JOINT backward-prefix base law: actual live phases paired with
the entire history under the original forward source equal native all-line
volume followed by the constructed backward kernel. No marginal is assumed. -/
theorem actualZeroHistoryMeasure_joint_eq_backwardPrefixZero
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (hzero : 0 ≤ M.atomCount) :
    (actualZeroHistoryMeasure (d := d) schedule hpath presentations epsilon hzero).map
        (fun history =>
          (schedule.definition73GrowingLivePhaseReader hpath presentations 0 hzero history,
            history)) =
      (volume : Measure (Definition73LinePhaseConfiguration d M)) ⊗ₘ
        backwardPrefixZero hpath := by
  letI : SigmaFinite (volume : Measure (Definition73LinePhaseConfiguration d M)) := by
    change SigmaFinite (Measure.pi fun _ : M.Line => (volume : Measure (PhasePoint d)))
    exact Measure.pi.sigmaFinite _
  have hread : Measurable (fun history : Definition73GrowingHistoryPrefix d M 0 =>
      (schedule.definition73GrowingLivePhaseReader hpath presentations 0 hzero history,
        history)) :=
    (schedule.measurable_definition73GrowingLivePhaseReader
      hpath presentations 0 hzero).prodMk measurable_id
  have hback : Measurable (fun live : Definition73LinePhaseConfiguration d M =>
      (live, backwardZeroHistory hpath live)) :=
    measurable_id.prodMk (measurable_backwardZeroHistory hpath)
  rw [actualZeroHistoryMeasure_eq_map, backwardPrefixZero,
    Measure.compProd_deterministic,
    ← (measurePreserving_definition73BottomEndToLinePhaseMeasurableEquiv hpath.lineEnds d).map_eq,
    Measure.map_map hread measurable_zeroHistorySeed,
    Measure.map_map hback
      (definition73BottomEndToLinePhaseMeasurableEquiv hpath.lineEnds d).measurable]
  apply congrArg (fun reader =>
    (volume : Measure (Definition73BottomEndPhaseConfiguration d M)).map reader)
  funext bottom
  simp only [Function.comp_apply, actualZeroLive_eq_reindex,
    backwardZeroHistory_reindex, zeroHistorySeed]

end

end Boltzmann.Molecule.BackwardPrefixBase
