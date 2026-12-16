module

public import Boltzmann.Molecule.Definition73SelectedClockRestoration
public import Boltzmann.Molecule.Definition73ReducedOverlapPrefix

/-!
# Finite restored-clock covariance of the actual and reduced next steps

The EXISTING finite restoration changes only selected OLD signed clocks.
Its phase projection is unchanged, so the actual next local phase-time
law is identical. Literal append transports the same old selection by
selectedSucc and the same clock tuple by succClocks. This derives the
full step's exact measure-map covariance, retaining its actual mass.

The reduced local law has the same invariance in both of its defining
cases: an unselected step is genuine, while a selected step reads the
same original incoming phase pair before appending reference clock zero.
The actual and reduced statements retain every bottom, ordered phase pair,
old unselected clock and the complete new output/time. Their whole-history
test remains arbitrary and is explicitly transported under restoration.

No original-source invariance under arbitrary clock replacement is claimed.
There is no independence, contact support, kind, positive-radius, positive-
dimension, unit-mass or compatibility premise. This is finite one-step
covariance, not a selected clock-block law or a cut composition identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.SelectedClockStepCovariance

open Classical MeasureTheory ProbabilityTheory
open SelectedClockRestoration ReducedOverlapPrefix
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily)
  (index : Fin M.atomCount)

/-- The actual next local law ignores all restored OLD clocks because
its proved causal input is precisely the unchanged phase projection. -/
theorem actualLocal_restoreClocks (epsilon : ℝ)
    (selection : Finset (Fin index.val)) (clocks : selection → ℝ)
    (history : Definition73GrowingHistoryPrefix d M index.val) :
    schedule.definition73GrowingHistoryLocalKernel hpath presentations index epsilon
        (restoreClocks selection clocks history) =
      schedule.definition73GrowingHistoryLocalKernel hpath presentations index epsilon history := by
  simp only [RawIncidence.Definition73AtomLinearization.definition73GrowingHistoryLocalKernel,
    Kernel.comap_apply, restoreClocks_phaseProjection]

/-- The actual full step is covariant, not invariant: the output still
records the restored old clocks at their SAME original castSucc positions. -/
theorem actualStep_restoreClocks (epsilon : ℝ)
    (selection : Finset (Fin index.val)) (clocks : selection → ℝ)
    (history : Definition73GrowingHistoryPrefix d M index.val) :
    schedule.definition73GrowingHistoryStepKernel hpath presentations index epsilon
        (restoreClocks selection clocks history) =
      (schedule.definition73GrowingHistoryStepKernel hpath presentations index epsilon history).map
        (restoreClocks (selectedSucc selection) (succClocks selection clocks)) := by
  have happend : Measurable (fun output : Definition73LocalPhaseTimeOutput d =>
      definition73GrowingHistoryAppend index.val (history, output)) :=
    (measurable_definition73GrowingHistoryAppend index.val).comp
      (measurable_const.prodMk measurable_id)
  rw [schedule.definition73GrowingHistoryStepKernel_apply,
    schedule.definition73GrowingHistoryStepKernel_apply,
    actualLocal_restoreClocks schedule hpath presentations index,
    Measure.map_map
      (measurable_restoreClocks (selectedSucc selection) (succClocks selection clocks)) happend]
  apply congrArg (fun reader : Definition73LocalPhaseTimeOutput d →
      Definition73GrowingHistoryPrefix d M (index.val + 1) =>
    (schedule.definition73GrowingHistoryLocalKernel hpath presentations index epsilon history).map
      reader)
  funext output
  exact (restoreClocks_append selection clocks history output).symm

/-- Both reduced cases retain the same local law: actual phase-time
output when unselected, or the same incoming pair/reference clock when selected. -/
theorem reducedLocal_restoreClocks (selected : Finset (Fin M.atomCount)) (epsilon : ℝ)
    (selection : Finset (Fin index.val)) (clocks : selection → ℝ)
    (history : Definition73GrowingHistoryPrefix d M index.val) :
    reducedLocalKernel schedule hpath presentations selected index epsilon
        (restoreClocks selection clocks history) =
      reducedLocalKernel schedule hpath presentations selected index epsilon history := by
  by_cases member : index ∈ selected
  · simp only [reducedLocalKernel, ite_eq_left member, Kernel.deterministic_apply]
    rfl
  · simpa only [reducedLocalKernel, ite_eq_right member] using
      actualLocal_restoreClocks schedule hpath presentations index epsilon selection clocks history

/-- Exact finite-clock covariance of the independently reduced step.
The global deferred set and the old restored subset are distinct carriers;
no relation between them is needed for this coordinate law. -/
theorem reducedStep_restoreClocks (selected : Finset (Fin M.atomCount)) (epsilon : ℝ)
    (selection : Finset (Fin index.val)) (clocks : selection → ℝ)
    (history : Definition73GrowingHistoryPrefix d M index.val) :
    reducedStepKernel schedule hpath presentations selected index epsilon
        (restoreClocks selection clocks history) =
      (reducedStepKernel schedule hpath presentations selected index epsilon history).map
        (restoreClocks (selectedSucc selection) (succClocks selection clocks)) := by
  have happend : Measurable (fun output : Definition73LocalPhaseTimeOutput d =>
      definition73GrowingHistoryAppend index.val (history, output)) :=
    (measurable_definition73GrowingHistoryAppend index.val).comp
      (measurable_const.prodMk measurable_id)
  rw [reducedStepKernel_apply, reducedStepKernel_apply,
    reducedLocal_restoreClocks schedule hpath presentations index,
    Measure.map_map
      (measurable_restoreClocks (selectedSucc selection) (succClocks selection clocks)) happend]
  apply congrArg (fun reader : Definition73LocalPhaseTimeOutput d →
      Definition73GrowingHistoryPrefix d M (index.val + 1) =>
    (reducedLocalKernel schedule hpath presentations selected index epsilon history).map reader)
  funext output
  exact (restoreClocks_append selection clocks history output).symm

/-- Whole-Q form for a genuine next step inside a finite-prefix induction.
Q may depend jointly on all restored clocks and the new output/time. -/
theorem lintegral_actualStep_restoreClocks (epsilon : ℝ)
    (selection : Finset (Fin index.val)) (clocks : selection → ℝ)
    (history : Definition73GrowingHistoryPrefix d M index.val)
    {Q : Definition73GrowingHistoryPrefix d M (index.val + 1) → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ later, Q later
      ∂schedule.definition73GrowingHistoryStepKernel hpath presentations index epsilon
        (restoreClocks selection clocks history)) =
      ∫⁻ later, Q (restoreClocks (selectedSucc selection) (succClocks selection clocks) later)
        ∂schedule.definition73GrowingHistoryStepKernel hpath presentations index epsilon history := by
  rw [actualStep_restoreClocks schedule hpath presentations index,
    lintegral_map hQ
      (measurable_restoreClocks (selectedSucc selection) (succClocks selection clocks))]

/-- Whole-Q form for the independently reduced next step. Neither its
actual killing mass nor a restored clock dependence of Q is discarded. -/
theorem lintegral_reducedStep_restoreClocks
    (selected : Finset (Fin M.atomCount)) (epsilon : ℝ)
    (selection : Finset (Fin index.val)) (clocks : selection → ℝ)
    (history : Definition73GrowingHistoryPrefix d M index.val)
    {Q : Definition73GrowingHistoryPrefix d M (index.val + 1) → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ later, Q later
      ∂reducedStepKernel schedule hpath presentations selected index epsilon
        (restoreClocks selection clocks history)) =
      ∫⁻ later, Q (restoreClocks (selectedSucc selection) (succClocks selection clocks) later)
        ∂reducedStepKernel schedule hpath presentations selected index epsilon history := by
  rw [reducedStep_restoreClocks schedule hpath presentations index,
    lintegral_map hQ
      (measurable_restoreClocks (selectedSucc selection) (succClocks selection clocks))]

end

end Boltzmann.Molecule.SelectedClockStepCovariance
