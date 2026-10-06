module

public import Boltzmann.Molecule.ActualTopCFullSuffix
public import Boltzmann.Molecule.Definition73RegularJointBackwardAssembly
public import Boltzmann.Molecule.Definition73BackwardPrefixReadback

/-!
# The complete actual first-C source with its genuine free suffix

The SAME original raw test is transported through the actual terminal
history chart and the existing first-prefix/future JOINT law. C2273 then
replaces the complete original suffix by the independently constructed
free-child prefix. The original bottom and first ordered output/time stay
inside the reconstruction. No first-marginal normalization, future mass-one
claim, source identity or compatible-bottom premise is supplied.

This is the source pairing used before the scalar-one phase split and the
native top-C angular substitution in (9.65)--(9.66), not their final assembly.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTopCSourceSuffix

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualNormalCSourceReadback ActualNormalCFirstSchedule ActualTopCShiftedSuffix
open ActualTopCFullSuffix GrowingPrefixForwardJoint BackwardPrefixJoint
open BackwardPrefixFutureJoint RegularJointBackwardAssembly BackwardPrefixReadback
open GrowingHistorySuffixFactorization
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem terminal_pairing {A : RawIncidence} {d : ℕ}
    (schedule : A.Definition73AtomLinearization) (path : A.LinePathWellFormed)
    (presentations : A.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (count : ℕ) (same : count = A.atomCount)
    {Q : Definition73AllEdgeRealAssociatedVariables d A → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ history, Q (terminalStateMeasurableEquiv schedule path presentations
        (definition73GrowingHistoryTruncation (Nat.le_of_eq same.symm) history))
      ∂actualPrefixMeasure schedule path presentations epsilon count (Nat.le_of_eq same)) =
      ∫⁻ state, Q state ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
  subst count
  simp only [definition73GrowingHistoryTruncation_self, id_eq]
  rw [regularJointMeasure_eq_terminalPrefix_map schedule path presentations epsilon,
    lintegral_map hQ (terminalStateMeasurableEquiv schedule path presentations).measurable]

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData source wf S false)
local notation "freePath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutOutputData_wellFormed source wf S true)

/-- Complete original raw decoder around the actual first entry and the
actual free prefix. Equal-count truncations only reconcile the finite types. -/
def restore {d : ℕ} (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (earlier : Definition73GrowingHistoryPrefix d (M) 1)
    (history : Definition73GrowingHistoryPrefix d (Free) (Free).atomCount) :
    Definition73AllEdgeRealAssociatedVariables d (M) :=
  terminalStateMeasurableEquiv schedule wf.linePathWellFormed presentations
    (definition73GrowingHistoryTruncation
      (by have total := free_atomCount_succ source wf site schedule first; omega)
      (prependHistory source wf site (Free).atomCount earlier history))

/-- Exact full-source pairing. Both backward and forward fibers remain
unnormalized, and the test sees every original phase and signed atom time. -/
theorem lintegral_original_eq_backward_freePrefix
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Q : Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ live : Definition73LinePhaseConfiguration d (M),
        ∫⁻ earlier, ∫⁻ history,
          Q (restore source wf site schedule first presentations earlier history)
          ∂(freeSchedule source wf site schedule).definition73GrowingHistoryPrefixKernel
            freePath (freePresentations source wf site presentations) epsilon (Free).atomCount le_rfl
            (freeInitialBottom source wf site full kind shape schedule presentations earlier)
          ∂backwardPrefixKernel schedule wf.linePathWellFormed presentations epsilon 1
            (by have := (schedule.indexOf site).isLt; omega) live
          ∂volume := by
  let count := (Free).atomCount
  have total : 1 + count = (M).atomCount := by
    have actual := free_atomCount_succ source wf site schedule first
    omega
  let bound : 1 + count ≤ (M).atomCount := Nat.le_of_eq total
  let decode : Definition73GrowingHistoryPrefix d (M) (1 + count) →
      Definition73AllEdgeRealAssociatedVariables d (M) :=
    fun history => terminalStateMeasurableEquiv schedule wf.linePathWellFormed presentations
      (definition73GrowingHistoryTruncation (Nat.le_of_eq total.symm) history)
  have hdecode : Measurable decode :=
    (terminalStateMeasurableEquiv schedule wf.linePathWellFormed presentations).measurable.comp
      (measurable_definition73GrowingHistoryTruncation _)
  let joint := actualPrefixFutureJoint (d := d)
    schedule wf.linePathWellFormed presentations epsilon 1 count bound
  have paired := terminal_pairing schedule wf.linePathWellFormed presentations epsilon
    (1 + count) total hQ
  have marginal := actualPrefixFutureJoint_snd (d := d)
    schedule wf.linePathWellFormed presentations epsilon 1 count bound
  have graph := lintegral_actualPrefixFutureJoint_eq_backwardPrefixFutureKernel
    schedule wf.linePathWellFormed presentations hd he 1 count bound
    (Q := fun pair => Q (decode pair.2.2))
    (hQ.comp (hdecode.comp measurable_snd.snd))
  calc
    _ = ∫⁻ history, Q (decode history)
        ∂actualPrefixMeasure schedule wf.linePathWellFormed presentations epsilon
          (1 + count) bound := paired.symm
    _ = ∫⁻ pair, Q (decode pair.2) ∂joint := by
      rw [← marginal, Measure.snd]
      exact lintegral_map (hQ.comp hdecode) measurable_snd
    _ = ∫⁻ live : Definition73LinePhaseConfiguration d (M), ∫⁻ pair,
        Q (decode pair.2) ∂backwardPrefixFutureKernel
          schedule wf.linePathWellFormed presentations epsilon 1 count bound live := graph
    _ = ∫⁻ live : Definition73LinePhaseConfiguration d (M), ∫⁻ earlier, ∫⁻ later,
        Q (decode later) ∂growingHistorySuffixKernel
          schedule wf.linePathWellFormed presentations epsilon 1 count bound earlier
          ∂backwardPrefixKernel schedule wf.linePathWellFormed presentations epsilon 1
            (by omega) live := by
      apply lintegral_congr
      intro live
      exact lintegral_backwardPrefixFutureKernel
        schedule wf.linePathWellFormed presentations epsilon 1 count bound live
        (hQ.comp (hdecode.comp measurable_snd))
    _ = _ := by
      apply lintegral_congr
      intro live
      apply lintegral_congr
      intro earlier
      have law := lintegral_growingSuffix_eq_freePrefix source wf site full kind shape
        schedule first presentations epsilon count le_rfl earlier (hQ.comp hdecode)
      apply law.trans
      apply lintegral_congr
      intro history
      apply congrArg Q
      apply congrArg (terminalStateMeasurableEquiv schedule wf.linePathWellFormed presentations)
      apply Prod.ext
      · rfl
      · funext index
        rfl

end

end Boltzmann.Molecule.ActualTopCSourceSuffix
