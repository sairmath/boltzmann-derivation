module

public import Boltzmann.Estimates.Section14FirstCutStepInvariant
public import Boltzmann.Estimates.Section14FirstCutCollisionKernel
public import Boltzmann.Molecule.Definition73BackwardPrefixJoint

/-!
# The actual first-cut full-history backward-prefix source exchange

Both kernels are the independently constructed genuine original and
remainder backward sources. The concrete H(phi,k) reader retains every
original ordered pair and signed clock. Its source equality follows by
induction from the actual C/O exchanges and the preserved pending O pins.
It is not an input hypothesis or a volume-AE identity on a copied slice.
Consumer: the SAME original-root physical14.28 integral comparison.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14FirstCutBackwardSource

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open TerminalCutSchedule TerminalFixedLineEmbedding
open Section14FirstCutHistoryCoordinates Section14FirstCutCollisionLive
open Section14FirstCutCollisionKernel Section14FirstCutOverlapKernel
open Section14FirstCutStepInvariant
open BackwardPrefixBase BackwardPrefixSuccessor BackwardPrefixJoint

open scoped ENNReal ProbabilityTheory

noncomputable section

variable {d : ℕ}
variable (data : MoleculeData) (wf : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)
  (hlast : last.val + 1 = data.incidence.atomCount)
  (fixedAreTop : ∀ edge : data.incidence.Edge,
    edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
  (selectedC : data.incidence.atomKind (schedule.atomAt last) = .C)

local notation "selection" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wf selection false)
local notation "fixedPath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutOutputData_wellFormed data wf selection false)
local notation "fixedSchedule" => terminalOutputSchedule data wf schedule last false
local notation "fixedP" => terminalFixedPresentations data wf schedule last

include hlast fixedAreTop selectedC

omit fixedAreTop in
/-- The SAME literal H(phi,k) maps the original full-history backward
prefix law to the actual remainder law at EACH supplied compatible input.
The source identity is proved, with all original clocks retained. -/
theorem first_cut_backward_prefix_source_of_inherited
    (inheritedFrozen : ∀ original : Definition73FixedEdge data.incidence,
      data.incidence.IsBottomEnd original.val → ∀ originalPort : data.incidence.Port,
      data.incidence.atomKind (data.incidence.portAtom originalPort) = .C →
      data.incidence.lineOfEdge (data.incidence.portEdge originalPort) ≠
        data.incidence.lineOfEdge original.val)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (count : ℕ) (sourceBound : count ≤ data.incidence.atomCount)
    (targetBound : count ≤ (Fixed).atomCount)
    (fixed : Definition73FixedPhaseConfiguration d (Fixed))
    (live : Definition73LinePhaseConfiguration d data.incidence)
    (pins : PendingOverlapPins data wf schedule last presentations count fixed live) :
    (backwardPrefixKernel schedule wf.linePathWellFormed presentations epsilon count sourceBound live).map
      (fun history => firstCutHistory data wf schedule last count (fixed, history)) =
      backwardPrefixKernel fixedSchedule fixedPath (fixedP presentations) epsilon count targetBound
        (firstCutLive data wf schedule last fixed live) := by
  have hreader (n : ℕ) : Measurable (fun history : Definition73GrowingHistoryPrefix d data.incidence n =>
      firstCutHistory data wf schedule last n (fixed, history)) :=
    (measurable_firstCutHistory data wf schedule last n).comp (measurable_const.prodMk measurable_id)
  revert live
  revert sourceBound targetBound
  induction count with
  | zero =>
    intro sourceBound targetBound live _
    rw [backwardPrefixKernel_zero, backwardPrefixKernel_zero,
      backwardPrefixZero, backwardPrefixZero, Kernel.deterministic_apply,
      Kernel.deterministic_apply, Measure.map_dirac' (hreader 0), first_cut_zero_history]
  | succ count ih =>
    intro sourceBound targetBound live pins
    let sourceIndex : Fin data.incidence.atomCount :=
      ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) sourceBound⟩
    let targetIndex : Fin (Fixed).atomCount :=
      ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) targetBound⟩
    let sourcePrevious := backwardPrefixKernel (d := d) schedule wf.linePathWellFormed presentations
      epsilon count (Nat.le_trans (Nat.le_succ count) sourceBound)
    let targetPrevious := backwardPrefixKernel (d := d) fixedSchedule fixedPath (fixedP presentations)
      epsilon count (Nat.le_trans (Nat.le_succ count) targetBound)
    letI : IsSFiniteKernel sourcePrevious := isSFiniteKernel_backwardPrefixKernel
      schedule wf.linePathWellFormed presentations epsilon count _
    letI : IsSFiniteKernel targetPrevious := isSFiniteKernel_backwardPrefixKernel
      fixedSchedule fixedPath (fixedP presentations) epsilon count _
    have previousMap (past : Definition73LinePhaseConfiguration d data.incidence)
        (pastPins : PendingOverlapPins data wf schedule last presentations count fixed past) :
        (sourcePrevious past).map
          (fun history => firstCutHistory data wf schedule last count (fixed, history)) =
          targetPrevious (firstCutLive data wf schedule last fixed past) :=
      ih (Nat.le_trans (Nat.le_succ count) sourceBound)
        (Nat.le_trans (Nat.le_succ count) targetBound) past pastPins
    have pairEq : actualTopOutputPair fixedSchedule (fixedP presentations) targetIndex
        (firstCutLive data wf schedule last fixed live) =
        actualTopOutputPair schedule presentations sourceIndex live :=
      first_cut_actual_pair_readback_of_inherited data wf schedule last hlast inheritedFrozen
        presentations targetIndex fixed live pins
    have stepMap : (actualReverseLiveKernel schedule wf.linePathWellFormed presentations
        sourceIndex epsilon live).map
          (fun step => (step.1, firstCutLive data wf schedule last fixed step.2)) =
        actualReverseLiveKernel fixedSchedule fixedPath (fixedP presentations) targetIndex epsilon
          (firstCutLive data wf schedule last fixed live) := by
      cases kind : (Fixed).atomKind ((fixedSchedule).atomAt targetIndex) with
      | C =>
        exact first_cut_actual_C_reverse_step_of_inherited data wf schedule last hlast inheritedFrozen
          presentations targetIndex kind epsilon fixed live
      | O =>
        exact first_cut_actual_O_reverse_step data wf schedule last hlast
          presentations targetIndex kind epsilon fixed live pins
    have lowerPins : ∀ᵐ step ∂actualReverseLiveKernel schedule wf.linePathWellFormed presentations
        sourceIndex epsilon live, PendingOverlapPins data wf schedule last presentations count fixed step.2 :=
      ae_first_cut_step_pending_pins_of_inherited data wf schedule last hlast selectedC inheritedFrozen
        presentations targetIndex epsilon fixed live pins
    rw [backwardPrefixKernel_succ, backwardPrefixKernel_succ]
    apply Measure.ext_of_lintegral _
    intro Q hQ
    have sourceQ : Measurable (fun point : Definition73LinePhaseConfiguration d data.incidence ×
        Definition73GrowingHistoryPrefix d data.incidence (count + 1) =>
        Q (firstCutHistory data wf schedule last (count + 1) (fixed, point.2))) :=
      hQ.comp ((hreader (count + 1)).comp measurable_snd)
    have targetQ : Measurable (fun point : Definition73LinePhaseConfiguration d (Fixed) ×
        Definition73GrowingHistoryPrefix d (Fixed) (count + 1) => Q point.2) := hQ.comp measurable_snd
    rw [lintegral_map hQ (hreader (count + 1)),
      lintegral_backwardPrefixSuccessor schedule wf.linePathWellFormed presentations
        sourceIndex epsilon sourcePrevious live sourceQ,
      lintegral_backwardPrefixSuccessor fixedSchedule fixedPath (fixedP presentations)
        targetIndex epsilon targetPrevious (firstCutLive data wf schedule last fixed live) targetQ]
    let Phi : (ℝ × Definition73LinePhaseConfiguration d (Fixed)) ×
        Definition73GrowingHistoryPrefix d (Fixed) count → ℝ≥0∞ := fun point =>
      Q (definition73GrowingHistoryAppend count (point.2,
        (actualTopOutputPair fixedSchedule (fixedP presentations) targetIndex
          (firstCutLive data wf schedule last fixed live), point.1.1)))
    have hPhi : Measurable Phi := hQ.comp ((measurable_definition73GrowingHistoryAppend count).comp
      (measurable_snd.prodMk (measurable_const.prodMk (measurable_fst.comp measurable_fst))))
    let historyKernel : Kernel (ℝ × Definition73LinePhaseConfiguration d (Fixed))
        (Definition73GrowingHistoryPrefix d (Fixed) count) := targetPrevious.comap Prod.snd measurable_snd
    let H : (ℝ × Definition73LinePhaseConfiguration d (Fixed)) → ℝ≥0∞ := fun step =>
      ∫⁻ past, Phi (step, past) ∂historyKernel step
    have hH : Measurable H := hPhi.lintegral_kernel_prod_right' (κ := historyKernel)
    have hstep : Measurable (fun step : ℝ × Definition73LinePhaseConfiguration d data.incidence =>
        (step.1, firstCutLive data wf schedule last fixed step.2)) :=
      measurable_fst.prodMk (((measurable_firstCutLive data wf schedule last).comp
        (measurable_const.prodMk measurable_id)).comp measurable_snd)
    calc
      _ = ∫⁻ step, H (step.1, firstCutLive data wf schedule last fixed step.2)
          ∂actualReverseLiveKernel schedule wf.linePathWellFormed presentations sourceIndex epsilon live := by
        apply lintegral_congr_ae
        filter_upwards [lowerPins] with step stepPins
        have htest : Measurable (fun past : Definition73GrowingHistoryPrefix d (Fixed) count =>
            Q (definition73GrowingHistoryAppend count (past,
              (actualTopOutputPair fixedSchedule (fixedP presentations) targetIndex
                (firstCutLive data wf schedule last fixed live), step.1)))) :=
          hQ.comp ((measurable_definition73GrowingHistoryAppend count).comp
            (measurable_id.prodMk measurable_const))
        simp only [← pairEq]
        change (∫⁻ past, (fun past : Definition73GrowingHistoryPrefix d (Fixed) count =>
            Q (definition73GrowingHistoryAppend count (past,
              (actualTopOutputPair fixedSchedule (fixedP presentations) targetIndex
                (firstCutLive data wf schedule last fixed live), step.1))))
            (firstCutHistory data wf schedule last count (fixed, past)) ∂sourcePrevious step.2) = _
        rw [← lintegral_map htest (hreader count), previousMap step.2 stepPins]
        rfl
      _ = ∫⁻ step, H step ∂actualReverseLiveKernel fixedSchedule fixedPath (fixedP presentations)
          targetIndex epsilon (firstCutLive data wf schedule last fixed live) := by
        rw [← lintegral_map hH hstep, stepMap]
      _ = _ := rfl

/-- The SAME literal H(phi,k) maps the original full-history backward
prefix law to the actual remainder law at EACH supplied compatible input.
The source identity is proved, with all original clocks retained. -/
theorem first_cut_backward_prefix_source
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (count : ℕ) (sourceBound : count ≤ data.incidence.atomCount)
    (targetBound : count ≤ (Fixed).atomCount)
    (fixed : Definition73FixedPhaseConfiguration d (Fixed))
    (live : Definition73LinePhaseConfiguration d data.incidence)
    (pins : PendingOverlapPins data wf schedule last presentations count fixed live) :
    (backwardPrefixKernel schedule wf.linePathWellFormed presentations epsilon count sourceBound live).map
      (fun history => firstCutHistory data wf schedule last count (fixed, history)) =
      backwardPrefixKernel fixedSchedule fixedPath (fixedP presentations) epsilon count targetBound
        (firstCutLive data wf schedule last fixed live) := by
  apply first_cut_backward_prefix_source_of_inherited data wf schedule last hlast selectedC
    _ presentations epsilon count sourceBound targetBound fixed live pins
  intro original originalBottom _originalPort _collision
  have originalTop := fixedAreTop original.val original.property
  exact False.elim (data.incidence.not_isBottomEnd_and_isTopEnd_of_ne_emptyEnd
    wf.linePathWellFormed.nonemptyEndArity
    (by rw [(data.incidence.mem_fixedEndEdges _).mp original.property]; simp)
    ⟨originalBottom, originalTop⟩)

end
end Boltzmann.Molecule.Section14FirstCutBackwardSource
