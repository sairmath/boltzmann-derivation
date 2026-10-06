module

public import Boltzmann.Molecule.Definition73CausalHistoryIncoming
public import Boltzmann.Molecule.Definition73GrowingHistoryCoordinates
public import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Actual one-step kernels on growing output histories

Locked source: arXiv:2408.07818v3, Definition 7.3 and the finite local
construction in Proposition 7.5, printed pages 64--67. A full output prefix
retains every actual bottom phase and every earlier ordered phase pair and
event time. The next local output law reads its causal phase-only projection
through the proved actual incoming-edge factorization.

The changing-carrier step couples the current prefix deterministically to
that actual local law, then appends the new ordered output and time. Actual
s-finiteness is proved before evaluating this product; no Markov or unit-mass
assumption is made. The original whole-history atom update and this growing
step commute with their respective exact prefix projections.

This is one actual step, not a claim that projecting a completed future
composition recovers an earlier marginal. Future zero fibers may remove
mass. No stored output time, empty bottom end, or shared incoming edge is
discarded from the full prefix. No chronological restriction, physical
indicator, independent output product, or global Delta identification is
asserted. Every real diameter and every natural dimension is retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

namespace RawIncidence.Definition73AtomLinearization

variable {M : RawIncidence} {d : ℕ}

/-- The actual next local output law on a full prefix, using its literal
phase-only projection for incoming reads while keeping the full prefix carrier. -/
def definition73GrowingHistoryLocalKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount) (epsilon : ℝ) :
    Kernel (Definition73GrowingHistoryPrefix d M index.val)
      (Definition73LocalPhaseTimeOutput d) :=
  (schedule.definition73CausalHistoryPrefixKernel hpath presentations index epsilon).comap
    (definition73GrowingHistoryPhaseProjection index.val)
    (measurable_definition73GrowingHistoryPhaseProjection index.val)

/-- The actual local law is s-finite by the original phase-time kernel and
its two measurable input projections, not by a normalization assumption. -/
theorem isSFiniteKernel_definition73GrowingHistoryLocalKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount) (epsilon : ℝ) :
    IsSFiniteKernel (schedule.definition73GrowingHistoryLocalKernel
      (d := d) hpath presentations index epsilon) := by
  letI : IsSFiniteKernel
      (definition73PhaseTimeRegularContactKernel d (M.atomKind (schedule.atomAt index))) :=
    isSFiniteKernel_definition73PhaseTimeRegularContactKernel d
      (M.atomKind (schedule.atomAt index))
  unfold definition73GrowingHistoryLocalKernel definition73CausalHistoryPrefixKernel
  infer_instance

private theorem rawLocal_eq_growingLocal_take
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount) (epsilon : ℝ)
    (history : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d)) :
    (presentations (schedule.atomAt index)).definition73RawAtomPhaseTimeKernel epsilon
        ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm history) =
      schedule.definition73GrowingHistoryLocalKernel hpath presentations index epsilon
        (schedule.definition73GrowingHistoryPrefixProjection
          (Nat.le_of_lt index.isLt) history) := by
  have h := congrArg
    (fun kernel : Kernel
        (Definition73BottomEndPhaseConfiguration d M ×
          (M.Atom → Definition73LocalPhaseTimeOutput d))
        (Definition73LocalPhaseTimeOutput d) ↦ kernel history)
    (schedule.rawAtomPhaseTimeKernel_comap_history_eq_causalPrefix
      hpath presentations index epsilon)
  simpa only [Kernel.comap_apply, definition73GrowingHistoryLocalKernel,
    definition73GrowingHistoryPhaseProjection, definition73GrowingHistoryPrefixProjection,
    definition73CausalHistoryPrefixProjection] using h

/-- Couple the current prefix to its genuine local output, then append that
output to obtain a prefix with one additional actual atom entry. -/
def definition73GrowingHistoryStepKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount) (epsilon : ℝ) :
    Kernel (Definition73GrowingHistoryPrefix d M index.val)
      (Definition73GrowingHistoryPrefix d M (index.val + 1)) :=
  (Kernel.id ×ₖ schedule.definition73GrowingHistoryLocalKernel
    hpath presentations index epsilon).map (definition73GrowingHistoryAppend index.val)

/-- The changing-carrier step is s-finite, with the genuine local law known
to be s-finite before its deterministic-prefix product is used. -/
theorem isSFiniteKernel_definition73GrowingHistoryStepKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount) (epsilon : ℝ) :
    IsSFiniteKernel (schedule.definition73GrowingHistoryStepKernel
      (d := d) hpath presentations index epsilon) := by
  letI := schedule.isSFiniteKernel_definition73GrowingHistoryLocalKernel
    (d := d) hpath presentations index epsilon
  unfold definition73GrowingHistoryStepKernel
  infer_instance

/-- Exact fiber formula: append the actual local output to the supplied
prefix. The result retains that local fiber's actual mass, including zero. -/
theorem definition73GrowingHistoryStepKernel_apply
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount) (epsilon : ℝ)
    (earlierData : Definition73GrowingHistoryPrefix d M index.val) :
    schedule.definition73GrowingHistoryStepKernel hpath presentations index epsilon earlierData =
      (schedule.definition73GrowingHistoryLocalKernel
        hpath presentations index epsilon earlierData).map
          (fun output ↦ definition73GrowingHistoryAppend index.val (earlierData, output)) := by
  letI := schedule.isSFiniteKernel_definition73GrowingHistoryLocalKernel
    (d := d) hpath presentations index epsilon
  have happend := measurable_definition73GrowingHistoryAppend (d := d) (M := M) index.val
  have houtput : Measurable (fun output : Definition73LocalPhaseTimeOutput d ↦
      definition73GrowingHistoryAppend index.val (earlierData, output)) :=
    happend.comp (measurable_const.prodMk measurable_id)
  apply Measure.ext_of_lintegral _
  intro test htest
  rw [definition73GrowingHistoryStepKernel, Kernel.map_apply _ happend,
    lintegral_map htest happend]
  exact (Kernel.lintegral_id_prod (htest.comp happend)
    (schedule.definition73GrowingHistoryLocalKernel hpath presentations index epsilon)
    earlierData).trans
    (lintegral_map htest houtput).symm

/-- One actual whole-history atom step, followed by the next prefix reader,
is exactly the growing step at the current prefix. No completed-future
marginal law or normalized local mass is used. -/
theorem definition73AtomOutputHistoryKernel_map_growingPrefix
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount) (epsilon : ℝ) :
    (definition73AtomOutputHistoryKernel (d := d)
      hpath presentations (schedule.atomAt index) epsilon).map
        (schedule.definition73GrowingHistoryPrefixProjection
          (Nat.succ_le_of_lt index.isLt)) =
      (schedule.definition73GrowingHistoryStepKernel hpath presentations index epsilon).comap
        (schedule.definition73GrowingHistoryPrefixProjection (Nat.le_of_lt index.isLt))
        (schedule.measurable_definition73GrowingHistoryPrefixProjection
          (Nat.le_of_lt index.isLt)) := by
  apply Kernel.ext
  intro history
  have hwrite : Measurable (fun output : Definition73LocalPhaseTimeOutput d ↦
      (history.1, Function.update history.2 (schedule.atomAt index) output)) := by
    fun_prop
  rw [Kernel.map_apply _ (schedule.measurable_definition73GrowingHistoryPrefixProjection
      (Nat.succ_le_of_lt index.isLt)), Kernel.comap_apply,
    definition73AtomOutputHistoryKernel_apply,
    schedule.definition73GrowingHistoryStepKernel_apply,
    Measure.map_map (schedule.measurable_definition73GrowingHistoryPrefixProjection
      (Nat.succ_le_of_lt index.isLt)) hwrite,
    rawLocal_eq_growingLocal_take schedule hpath presentations index epsilon history]
  apply congrArg (fun map : Definition73LocalPhaseTimeOutput d →
      Definition73GrowingHistoryPrefix d M (index.val + 1) ↦
    (schedule.definition73GrowingHistoryLocalKernel hpath presentations index epsilon
      (schedule.definition73GrowingHistoryPrefixProjection
        (Nat.le_of_lt index.isLt) history)).map map)
  funext output
  exact schedule.definition73GrowingHistoryPrefixProjection_historyUpdate index history output

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
