module

public import Boltzmann.Molecule.ActualTopCShiftedSuffix
public import Mathlib.Probability.Kernel.Composition.CompMap

/-!
# Actual first-C complete suffix through the same free child

The existing start=1 original suffix is identified with the independently
constructed actual free prefix kernel at the derived post-first bottom.
The original first output/time and original bottom tuple are retained by
C2271's literal prependHistory. The only count transport is the existing
equal-count truncation from 1+n to n+1; it drops no coordinate.

The induction obtains bottom retention from the genuine free prefix
kernel itself before applying C2271's shifted actual append-fiber bridge.
No compatibility or source equality is a premise. All future contact mass,
mixed C/O steps, empty lines, signed times, and the complete test remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTopCFullSuffix

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualNormalCSourceReadback ActualNormalCFirstSchedule ActualTopCShiftedSuffix
open GrowingHistorySuffixFactorization GrowingHistorySuffixRetention
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- Private proof-irrelevant reconciliation of two equal actual schedule
indices. The existing truncation has equal source/target lengths here. -/
private theorem growingStep_map_equalIndex {A : RawIncidence} {d : ℕ}
    (schedule : A.Definition73AtomLinearization) (path : A.LinePathWellFormed)
    (presentations : A.Definition73AtomBranchPresentationFamily)
    (index other : Fin A.atomCount) (same : index.val = other.val)
    (epsilon : ℝ) (history : Definition73GrowingHistoryPrefix d A index.val) :
    (schedule.definition73GrowingHistoryStepKernel path presentations index epsilon history).map
        (definition73GrowingHistoryTruncation
          (Nat.add_le_add_right (Nat.le_of_eq same.symm) 1)) =
      schedule.definition73GrowingHistoryStepKernel path presentations other epsilon
        (definition73GrowingHistoryTruncation (Nat.le_of_eq same.symm) history) := by
  have equal : index = other := Fin.ext same
  subst other
  simp only [definition73GrowingHistoryTruncation_self, Measure.map_id, id_eq]

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData source wf S false)
local notation "freePath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutOutputData_wellFormed source wf S true)

/-- The actual free prefix retains its supplied bottom almost everywhere.
This invariant is produced by existing actual step retention, not assumed
for the free histories used by the suffix induction. -/
private theorem ae_freePrefix_bottom {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (count : ℕ) (bound : count ≤ (Free).atomCount)
    (bottom : Definition73BottomEndPhaseConfiguration d (Free)) :
    ∀ᵐ history ∂(freeSchedule source wf site schedule).definition73GrowingHistoryPrefixKernel
      freePath (freePresentations source wf site presentations) epsilon count bound bottom,
      history.1 = bottom := by
  letI : StandardBorelSpace (PhasePoint d) := inferInstance
  letI : StandardBorelSpace (Definition73BottomEndPhaseConfiguration d (Free)) :=
    StandardBorelSpace.pi_countable
  revert bound
  induction count with
  | zero =>
      intro bound
      rw [(freeSchedule source wf site schedule).definition73GrowingHistoryPrefixKernel_zero,
        Kernel.deterministic_apply]
      exact (ae_dirac_iff
        (measurableSet_eq_fun measurable_fst measurable_const)).mpr rfl
  | succ count ih =>
      intro bound
      rw [(freeSchedule source wf site schedule).definition73GrowingHistoryPrefixKernel_succ]
      apply Kernel.ae_comp_of_ae_ae
        (measurableSet_eq_fun measurable_fst measurable_const)
      filter_upwards [ih (by omega)] with middle retainedBottom
      filter_upwards [ae_growingHistoryStepKernel_truncate
        (freeSchedule source wf site schedule) freePath
        (freePresentations source wf site presentations) ⟨count, by omega⟩ epsilon
        (Nat.zero_le count) middle] with later retainedPrefix
      exact (congrArg Prod.fst retainedPrefix).trans retainedBottom

/-- Exact map identity for the COMPLETE original suffix. The map on the
left only reconciles 1+count with count+1. The right reconstructs the same
original first entry/bottom around the genuine free-child history source.
No contact mass, earlier history, real time or empty line is discarded. -/
theorem growingSuffix_map_eq_freePrefix
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (count : ℕ) (bound : count ≤ (Free).atomCount)
    (earlier : Definition73GrowingHistoryPrefix d (M) 1) :
    (growingHistorySuffixKernel schedule wf.linePathWellFormed presentations epsilon 1 count
      (by have total := free_atomCount_succ source wf site schedule first; omega) earlier).map
        (definition73GrowingHistoryTruncation
          (Nat.le_of_eq (Nat.add_comm count 1))) =
      ((freeSchedule source wf site schedule).definition73GrowingHistoryPrefixKernel
        freePath (freePresentations source wf site presentations) epsilon count bound
        (freeInitialBottom source wf site full kind shape schedule presentations earlier)).map
          (prependHistory source wf site count earlier) := by
  let bottom := freeInitialBottom source wf site full kind shape schedule presentations earlier
  have measurable_prepend (n : ℕ) :
      Measurable (prependHistory source wf site (d := d) n earlier) :=
    (measurable_prependHistory source wf site n).comp
      (f := fun history : Definition73GrowingHistoryPrefix d (Free) n => (earlier, history))
      (measurable_const.prodMk measurable_id)
  revert bound
  induction count with
  | zero =>
      intro bound
      rw [growingHistorySuffixKernel_zero, Kernel.id_apply,
        definition73GrowingHistoryTruncation_self, Measure.map_id,
        (freeSchedule source wf site schedule).definition73GrowingHistoryPrefixKernel_zero,
        Kernel.deterministic_apply, Measure.map_dirac' (measurable_prepend 0),
        prependHistory_zero]
  | succ count ih =>
      intro bound
      let previousBound : count ≤ (Free).atomCount := (Nat.le_succ count).trans bound
      let position : Fin (Free).atomCount := ⟨count, Nat.lt_of_succ_le bound⟩
      let originalIndex : Fin (M).atomCount := ⟨1 + count, by
        have total := free_atomCount_succ source wf site schedule first
        omega⟩
      let alignedIndex := shiftedIndex source wf site schedule first position
      let originalPast := growingHistorySuffixKernel (d := d)
        schedule wf.linePathWellFormed presentations epsilon 1 count (by
          have total := free_atomCount_succ source wf site schedule first
          omega)
      let freePast := (freeSchedule source wf site schedule).definition73GrowingHistoryPrefixKernel
        (d := d) freePath (freePresentations source wf site presentations) epsilon count previousBound
      let originalStep := schedule.definition73GrowingHistoryStepKernel
        (d := d) wf.linePathWellFormed presentations originalIndex epsilon
      let alignedStep := schedule.definition73GrowingHistoryStepKernel
        (d := d) wf.linePathWellFormed presentations alignedIndex epsilon
      let freeStep := (freeSchedule source wf site schedule).definition73GrowingHistoryStepKernel
        (d := d) freePath (freePresentations source wf site presentations) position epsilon
      let reindex : Definition73GrowingHistoryPrefix d (M) (1 + count) →
          Definition73GrowingHistoryPrefix d (M) (count + 1) :=
        definition73GrowingHistoryTruncation (Nat.le_of_eq (Nat.add_comm count 1))
      let reindexNext : Definition73GrowingHistoryPrefix d (M) (1 + (count + 1)) →
          Definition73GrowingHistoryPrefix d (M) (count + 1 + 1) :=
        definition73GrowingHistoryTruncation (Nat.le_of_eq (Nat.add_comm (count + 1) 1))
      let restore := prependHistory source wf site (d := d) count earlier
      let restoreNext := prependHistory source wf site (d := d) (count + 1) earlier
      have hreindex : Measurable reindex := measurable_definition73GrowingHistoryTruncation _
      have hreindexNext : Measurable reindexNext := measurable_definition73GrowingHistoryTruncation _
      have hrestore : Measurable restore := measurable_prepend count
      have hrestoreNext : Measurable restoreNext := measurable_prepend (count + 1)
      have previous := ih previousBound
      change (originalPast earlier).map reindex = (freePast bottom).map restore at previous
      rw [growingHistorySuffixKernel_succ,
        (freeSchedule source wf site schedule).definition73GrowingHistoryPrefixKernel_succ]
      change ((originalStep ∘ₖ originalPast) earlier).map reindexNext =
        ((freeStep ∘ₖ freePast) bottom).map restoreNext
      apply Measure.ext_of_lintegral _
      intro Q hQ
      rw [lintegral_map hQ hreindexNext, lintegral_map hQ hrestoreNext]
      refine (Kernel.lintegral_comp originalStep originalPast earlier
        (hQ.comp hreindexNext)).trans ?_
      refine Eq.trans ?_ (Kernel.lintegral_comp freeStep freePast bottom
        (hQ.comp hrestoreNext)).symm
      let H : Definition73GrowingHistoryPrefix d (M) (count + 1) → ℝ≥0∞ :=
        fun history => ∫⁻ later, Q later ∂alignedStep history
      have hH : Measurable H := hQ.lintegral_kernel (κ := alignedStep)
      have reindexedStep (history : Definition73GrowingHistoryPrefix d (M) (1 + count)) :
          (∫⁻ later, Q (reindexNext later) ∂originalStep history) = H (reindex history) := by
        refine (lintegral_map (μ := originalStep history) hQ hreindexNext).symm.trans ?_
        have same : originalIndex.val = alignedIndex.val := by
          change 1 + count = count + 1
          omega
        have transported := growingStep_map_equalIndex schedule wf.linePathWellFormed
          presentations originalIndex alignedIndex same epsilon history
        change (originalStep history).map reindexNext = alignedStep (reindex history) at transported
        rw [transported]
        rfl
      calc
        _ = ∫⁻ history, H (reindex history) ∂originalPast earlier :=
          lintegral_congr reindexedStep
        _ = ∫⁻ history, H history ∂(originalPast earlier).map reindex :=
          (lintegral_map hH hreindex).symm
        _ = ∫⁻ history, H history ∂(freePast bottom).map restore := by rw [previous]
        _ = ∫⁻ history, H (restore history) ∂freePast bottom :=
          lintegral_map hH hrestore
        _ = _ := by
          apply lintegral_congr_ae
          filter_upwards [ae_freePrefix_bottom source wf site schedule presentations epsilon
            count previousBound bottom] with history retainedBottom
          have canonical : (bottom, history.2) = history :=
            Prod.ext retainedBottom.symm rfl
          have aligned := growingStep_prependHistory source wf site full kind shape schedule first
            presentations earlier position epsilon history.2
          dsimp only at aligned
          change alignedStep (restore (bottom, history.2)) =
            (freeStep (bottom, history.2)).map restoreNext at aligned
          rw [canonical] at aligned
          change (∫⁻ later, Q later ∂alignedStep (restore history)) =
            ∫⁻ later, Q (restoreNext later) ∂freeStep history
          rw [aligned]
          exact lintegral_map hQ hrestoreNext

/-- Arbitrary measurable nonnegative COMPLETE-history test of the genuine
original suffix. The same earlier first entry/bottom remains inside Q;
infinite integrals and zero future fibers require no extra assumption. -/
theorem lintegral_growingSuffix_eq_freePrefix
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (count : ℕ) (bound : count ≤ (Free).atomCount)
    (earlier : Definition73GrowingHistoryPrefix d (M) 1)
    {Q : Definition73GrowingHistoryPrefix d (M) (1 + count) → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ history, Q history
      ∂growingHistorySuffixKernel schedule wf.linePathWellFormed presentations epsilon 1 count
        (by have total := free_atomCount_succ source wf site schedule first; omega) earlier) =
      ∫⁻ history, Q (definition73GrowingHistoryTruncation
          (Nat.le_of_eq (Nat.add_comm 1 count))
          (prependHistory source wf site count earlier history))
        ∂(freeSchedule source wf site schedule).definition73GrowingHistoryPrefixKernel
          freePath (freePresentations source wf site presentations) epsilon count bound
          (freeInitialBottom source wf site full kind shape schedule presentations earlier) := by
  have hrestore : Measurable (prependHistory source wf site (d := d) count earlier) :=
    (measurable_prependHistory source wf site count).comp
      (f := fun history : Definition73GrowingHistoryPrefix d (Free) count => (earlier, history))
      (measurable_const.prodMk measurable_id)
  let reindex : Definition73GrowingHistoryPrefix d (M) (1 + count) →
      Definition73GrowingHistoryPrefix d (M) (count + 1) :=
    definition73GrowingHistoryTruncation (Nat.le_of_eq (Nat.add_comm count 1))
  let back : Definition73GrowingHistoryPrefix d (M) (count + 1) →
      Definition73GrowingHistoryPrefix d (M) (1 + count) :=
    definition73GrowingHistoryTruncation (Nat.le_of_eq (Nat.add_comm 1 count))
  have hreindex : Measurable reindex := measurable_definition73GrowingHistoryTruncation _
  have hback : Measurable back := measurable_definition73GrowingHistoryTruncation _
  have inverse (history : Definition73GrowingHistoryPrefix d (M) (1 + count)) :
      back (reindex history) = history := by
    apply Prod.ext
    · rfl
    · funext index
      rfl
  calc
    _ = ∫⁻ history, Q (back (reindex history))
        ∂growingHistorySuffixKernel schedule wf.linePathWellFormed presentations epsilon 1 count
          (by have total := free_atomCount_succ source wf site schedule first; omega) earlier :=
      lintegral_congr (fun history => congrArg Q (inverse history).symm)
    _ = ∫⁻ history, Q (back history)
        ∂(growingHistorySuffixKernel schedule wf.linePathWellFormed presentations epsilon 1 count
          (by have total := free_atomCount_succ source wf site schedule first; omega) earlier).map
          reindex := (lintegral_map (hQ.comp hback) hreindex).symm
    _ = ∫⁻ history, Q (back history)
        ∂((freeSchedule source wf site schedule).definition73GrowingHistoryPrefixKernel
          freePath (freePresentations source wf site presentations) epsilon count bound
          (freeInitialBottom source wf site full kind shape schedule presentations earlier)).map
          (prependHistory source wf site count earlier) := by
      rw [growingSuffix_map_eq_freePrefix source wf site full kind shape schedule first
        presentations epsilon count bound earlier]
    _ = _ := lintegral_map (hQ.comp hback) hrestore

end

end Boltzmann.Molecule.ActualTopCFullSuffix
