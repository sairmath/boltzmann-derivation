module

public import Boltzmann.Molecule.Definition814ConsumedMaskScheduleGrouping
public import Boltzmann.Molecule.Definition814MaskedOverlapLocalDisintegration
public import Boltzmann.Molecule.Definition73GrowingRegularIntegral

/-!
# Actual atom-grouped consumed-copy construction of the regular source

The locked source is Definition 7.3 and Proposition 8.14, printed pages
64--67 and 72--74. The original consumed branch mask is grouped by the
EXISTING schedule's atom index. Every original O atom executes ONE masked
local construction, even when both serial branches are selected; its true
radial-time measure and incoming flux therefore occur once. C atoms keep
their original collision kernel with no vector factor removed.

This module independently iterates those masked steps on the actual growing
history carrier, then proves equality with the existing regular prefix at
EVERY original bottom input. Earlier and future outputs, clocks, original
bottom labels, and the SAME final joint observable are retained. No
prefix marginal of a completed future or unit-mass assertion is used.

The equality identifies this atom-grouped singular construction, not a
class-wise reordered free/fixed star operator. Moving dependent radial
measures between different atoms and mixed fixed-end disintegration remain.
It does not identify unrestricted Delta or prove Proposition 8.14.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMaskedGrowingSource

open Classical MeasureTheory ProbabilityTheory
open ConsumedMaskScheduleGrouping MaskedOverlapLocalDisintegration
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

attribute [local instance 2000] Fintype.ofFinite

/-- One local factor construction per ORIGINAL atom, not per consumed
branch. Collision atoms retain the unmodified genuine C kernel. -/
def groupedAtomKernel (d : ℕ) (kind : AtomKind) (mask : Finset Bool) :
    Kernel (ℝ × (PhasePoint d × PhasePoint d)) (Definition73LocalPhaseTimeOutput d) :=
  if kind = .O then maskedOverlapKernel (d := d) mask
  else definition73PhaseTimeRegularContactKernel d kind

/-- The independently constructed masked O law and the unchanged C law
recover the actual local source in both cases. -/
theorem groupedAtomKernel_eq_regular (d : ℕ) (kind : AtomKind) (mask : Finset Bool) :
    groupedAtomKernel d kind mask = definition73PhaseTimeRegularContactKernel d kind := by
  by_cases overlap : kind = .O
  · subst kind
    simp only [groupedAtomKernel, ite_true, maskedOverlapKernel_eq_regular]
  · simp only [groupedAtomKernel, overlap, ite_false]

/-- Read the actual two incoming phases from the causal prefix, and use
the mask of BOTH original serial branches at this SAME scheduled atom. -/
def groupedLocalKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)
    (index : Fin M.atomCount) (epsilon : ℝ) :
    Kernel (Definition73GrowingHistoryPrefix d M index.val)
      (Definition73LocalPhaseTimeOutput d) :=
  (groupedAtomKernel d (M.atomKind (schedule.atomAt index))
    (branchesAtIndex schedule hpath presentations selection index)).comap
      (fun earlier => (epsilon, schedule.definition73CausalHistoryIncomingPhasePair
        hpath presentations index (definition73GrowingHistoryPhaseProjection index.val earlier)))
      (measurable_const.prodMk
        ((schedule.measurable_definition73CausalHistoryIncomingPhasePair
          hpath presentations index).comp
            (measurable_definition73GrowingHistoryPhaseProjection index.val)))

theorem groupedLocalKernel_eq_original
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)
    (index : Fin M.atomCount) (epsilon : ℝ) :
    groupedLocalKernel (d := d) schedule hpath presentations selection index epsilon =
      schedule.definition73GrowingHistoryLocalKernel hpath presentations index epsilon := by
  unfold groupedLocalKernel
  rw [groupedAtomKernel_eq_regular]
  apply Kernel.ext
  intro earlier
  simp only [Kernel.comap_apply,
    RawIncidence.Definition73AtomLinearization.definition73GrowingHistoryLocalKernel,
    RawIncidence.Definition73AtomLinearization.definition73CausalHistoryPrefixKernel]

theorem isSFiniteKernel_groupedLocalKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)
    (index : Fin M.atomCount) (epsilon : ℝ) :
    IsSFiniteKernel (groupedLocalKernel (d := d)
      schedule hpath presentations selection index epsilon) := by
  rw [groupedLocalKernel_eq_original]
  exact schedule.isSFiniteKernel_definition73GrowingHistoryLocalKernel
    hpath presentations index epsilon

/-- Store the entire actual prefix and append the SAME ordered pair/time
from the independent masked local law. -/
def groupedStepKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)
    (index : Fin M.atomCount) (epsilon : ℝ) :
    Kernel (Definition73GrowingHistoryPrefix d M index.val)
      (Definition73GrowingHistoryPrefix d M (index.val + 1)) :=
  (Kernel.id ×ₖ groupedLocalKernel schedule hpath presentations selection index epsilon).map
    (definition73GrowingHistoryAppend index.val)

theorem groupedStepKernel_eq_original
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)
    (index : Fin M.atomCount) (epsilon : ℝ) :
    groupedStepKernel (d := d) schedule hpath presentations selection index epsilon =
      schedule.definition73GrowingHistoryStepKernel hpath presentations index epsilon := by
  unfold groupedStepKernel
  rw [groupedLocalKernel_eq_original]
  rfl

/-- Independent finite iteration, with one step per original scheduled
atom and no supplied prefix/source equality. -/
def groupedPrefixKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)
    (epsilon : ℝ) : (count : ℕ) → count ≤ M.atomCount →
      Kernel (Definition73BottomEndPhaseConfiguration d M)
        (Definition73GrowingHistoryPrefix d M count)
  | 0, _ => Kernel.deterministic
      (fun bottom => (bottom, fun index : Fin 0 => Fin.elim0 index))
      (measurable_id.prodMk measurable_const)
  | count + 1, bound =>
      groupedStepKernel schedule hpath presentations selection ⟨count, by omega⟩ epsilon ∘ₖ
        groupedPrefixKernel schedule hpath presentations selection epsilon count (by omega)

/-- Equality of the COMPLETE prefix law at every bottom input, including
zero steps. No future mass has been erased to obtain this identity. -/
theorem groupedPrefixKernel_eq_original
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)
    (epsilon : ℝ) (count : ℕ) (bound : count ≤ M.atomCount) :
    groupedPrefixKernel (d := d) schedule hpath presentations selection epsilon count bound =
      schedule.definition73GrowingHistoryPrefixKernel hpath presentations epsilon count bound := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [groupedPrefixKernel, groupedStepKernel_eq_original, ih,
        schedule.definition73GrowingHistoryPrefixKernel_succ]

theorem isSFiniteKernel_groupedPrefixKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)
    (epsilon : ℝ) (count : ℕ) (bound : count ≤ M.atomCount) :
    IsSFiniteKernel (groupedPrefixKernel (d := d)
      schedule hpath presentations selection epsilon count bound) := by
  rw [groupedPrefixKernel_eq_original]
  exact schedule.isSFiniteKernel_definition73GrowingHistoryPrefixKernel
    hpath presentations epsilon count bound

/-- Exact integration against the EXISTING full regular source by the
independent atom-grouped masked recursion and literal inverse history
charts. The original joint observable sees all phases and signed clocks. -/
theorem lintegral_regularSource_eq_groupedPrefix
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)
    (epsilon : ℝ)
    {Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂schedule.definition73ScheduledRegularJointMeasure
      presentations epsilon) =
      ∫⁻ bottom, ∫⁻ outputs,
        Q ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
          (schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm outputs))
        ∂groupedPrefixKernel schedule hpath presentations selection epsilon
          M.atomCount le_rfl bottom
        ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
  rw [groupedPrefixKernel_eq_original]
  exact schedule.lintegral_definition73ScheduledRegularJointMeasure_eq_growing
    hpath presentations epsilon hQ

end

end Boltzmann.Molecule.ActualMaskedGrowingSource
