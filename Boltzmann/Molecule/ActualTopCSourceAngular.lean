module

public import Boltzmann.Molecule.ActualTopCFreeRawSource
public import Boltzmann.Molecule.ActualTopCReverseAngular
public import Boltzmann.Molecule.ActualTopCChosenPair

/-!
# Actual top-C source with its independent free raw source and angular insertion

The original regular source is paired with the independently defined free
raw source and the genuine first backward kernel. Actual chosen owners
identify the first top pair at the FREE BOTTOM anchor. The actual reverse
pair law and its phase/sphere formula then supply exactly one surface
factor and one flux, with original signed time and true C output.
All other original phases, clocks and empty components remain inside Q.
No source identity, compatible fiber, normalized mass or assumed reader
alignment is added. This is the top-C source step in (9.65)--(9.66), not
the later copied-fixed/native operator identification or finite mixed case.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTopCSourceAngular

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualNormalCSourceReadback ActualNormalCPhaseSplit ActualNormalCBottomAngular
open ActualTopCChosenPair ActualTopCFreeRawSource BackwardPrefixJoint
open ActualTopCAngularVariables ActualNormalThreeAngularChart
open scoped ENNReal ProbabilityTheory

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData source wf S false)
local notation "freePath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutOutputData_wellFormed source wf S true)

/-- The original top-C connecting value comes from the actual free RAW
bottom, not its terminal top or an independently chosen phase. -/
def rawAnchor (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (raw : Definition73AllEdgeRealAssociatedVariables d (Free)) : PhasePoint d :=
  bottomAnchor source wf site full kind shape (definition73BottomEndPhaseRestriction raw.1)

theorem measurable_rawAnchor (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ} :
    Measurable (rawAnchor source wf site full kind shape (d := d)) :=
  (measurable_bottomAnchor source wf site full kind shape).comp
    (measurable_definition73BottomEndPhaseRestriction.comp measurable_fst)

/-- Complete original raw decoder for the actual first reverse pair. -/
def pairRestore (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (raw : Definition73AllEdgeRealAssociatedVariables d (Free)) (phase : PhasePoint d)
    (output : ℝ × (PhasePoint d × PhasePoint d)) :
    Definition73AllEdgeRealAssociatedVariables d (M) :=
  restoreRaw source wf site schedule first presentations
    (firstHistory source wf site full kind shape
      (definition73BottomEndPhaseRestriction raw.1) phase output) raw

theorem measurable_pairRestore (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily) :
    Measurable (fun pair : Definition73AllEdgeRealAssociatedVariables d (Free) ×
      (PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d))) =>
        pairRestore source wf site full kind shape schedule first presentations
          pair.1 pair.2.1 pair.2.2) := by
  have hbottom := (measurable_definition73BottomEndPhaseRestriction.comp
    measurable_fst).comp (measurable_fst : Measurable
      (Prod.fst : Definition73AllEdgeRealAssociatedVariables d (Free) ×
        (PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d))) → _))
  exact (measurable_restoreRaw source wf site schedule first presentations).comp
    (((measurable_firstHistory source wf site full kind shape).comp
      ((hbottom.prodMk measurable_snd.fst).prodMk measurable_snd.snd)).prodMk measurable_fst)

/-- Literal original-time angular restoration, including both true C
outputs and all original coordinates in the complete inverse free chart. -/
def restore (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (raw : Definition73AllEdgeRealAssociatedVariables d (Free)) (theta : AngularVariables d) :
    Definition73AllEdgeRealAssociatedVariables d (M) :=
  let anchor := rawAnchor source wf site full kind shape raw
  let second := partner epsilon anchor theta
  pairRestore source wf site full kind shape schedule first presentations raw second
    (theta.1, definition73SerialOutput .C epsilon (theta.1, (anchor, second)))

private theorem first_pairing
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (raw : Definition73AllEdgeRealAssociatedVariables d (Free)) (phase : PhasePoint d)
    {Q : Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞} (hQ : Measurable Q) :
    let P := chosenPresentations source wf site full kind shape presentations
    (∫⁻ earlier, Q (restoreRaw source wf site schedule first P earlier raw)
      ∂backwardPrefixKernel schedule wf.linePathWellFormed P epsilon 1
        (by have := (schedule.indexOf site).isLt; omega)
        (assembleLive source wf site full kind shape
          (definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d
            (definition73BottomEndPhaseRestriction raw.1)) phase)) =
      ∫⁻ output, Q (pairRestore source wf site full kind shape schedule first P raw phase output)
        ∂CollisionJointReversal.reverseContactKernel d epsilon
          (rawAnchor source wf site full kind shape raw, phase) := by
  let P := chosenPresentations source wf site full kind shape presentations
  have htest : Measurable (fun earlier : Definition73GrowingHistoryPrefix d (M) 1 =>
      Q (restoreRaw source wf site schedule first P earlier raw)) :=
    hQ.comp ((measurable_restoreRaw source wf site schedule first P).comp
      (measurable_id.prodMk measurable_const))
  have actualKind : (M).atomKind (schedule.atomAt (firstIndex source site schedule)) = .C := by
    rw [firstIndex_atom source site schedule first]
    exact kind
  have actual := ActualFirstBackwardPair.lintegral_backwardPrefix_one_C_pair
    schedule wf.linePathWellFormed P (by have := (schedule.indexOf site).isLt; omega)
    actualKind epsilon
    (assembleLive source wf site full kind shape
      (definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d
        (definition73BottomEndPhaseRestriction raw.1)) phase) htest
  dsimp only at actual
  refine actual.trans ?_
  calc
    _ = ∫⁻ output, Q (pairRestore source wf site full kind shape schedule first P raw phase output)
        ∂CollisionJointReversal.reverseContactKernel d epsilon
          (BackwardPrefixSuccessor.actualTopOutputPair schedule P
            (firstIndex source site schedule)
            (assembleLive source wf site full kind shape
              (definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d
                (definition73BottomEndPhaseRestriction raw.1)) phase)) := by
      apply lintegral_congr
      intro output
      exact congrArg (fun earlier => Q (restoreRaw source wf site schedule first P earlier raw))
        (firstHistory_eq_actualDecoder source wf site full kind shape schedule first presentations
          (definition73BottomEndPhaseRestriction raw.1) phase output).symm
    _ = _ := congrArg
      (fun pair => ∫⁻ output,
        Q (pairRestore source wf site full kind shape schedule first P raw phase output)
          ∂CollisionJointReversal.reverseContactKernel d epsilon pair)
      (actualTopOutputPair_chosen_assembleBottom source wf site full kind shape
        schedule first presentations (definition73BottomEndPhaseRestriction raw.1) phase)

private theorem measurable_backwardTest
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    {Q : Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞} (hQ : Measurable Q) :
    Measurable (fun pair : PhasePoint d × Definition73AllEdgeRealAssociatedVariables d (Free) =>
      ∫⁻ earlier, Q (restoreRaw source wf site schedule first presentations earlier pair.2)
      ∂backwardPrefixKernel schedule wf.linePathWellFormed presentations epsilon 1
        (by have := (schedule.indexOf site).isLt; omega)
        (assembleLive source wf site full kind shape
          (definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d
            (definition73BottomEndPhaseRestriction pair.2.1)) pair.1)) := by
  let Raw := Definition73AllEdgeRealAssociatedVariables d (Free)
  let First := Definition73GrowingHistoryPrefix d (M) 1
  let X := PhasePoint d × Raw
  let backward : Kernel (Definition73LinePhaseConfiguration d (M)) First := backwardPrefixKernel
    schedule wf.linePathWellFormed presentations epsilon 1
      (by have := (schedule.indexOf site).isLt; omega)
  letI : IsSFiniteKernel backward := isSFiniteKernel_backwardPrefixKernel
    schedule wf.linePathWellFormed presentations epsilon 1
      (by have := (schedule.indexOf site).isLt; omega)
  let live : PhasePoint d × Definition73AllEdgeRealAssociatedVariables d (Free) →
      Definition73LinePhaseConfiguration d (M) := fun pair =>
    assembleLive source wf site full kind shape
      (definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d
        (definition73BottomEndPhaseRestriction pair.2.1)) pair.1
  have hlive : Measurable live :=
    (measurable_assembleLive source wf site full kind shape).comp
      (f := fun pair : X =>
        (definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d
          (definition73BottomEndPhaseRestriction pair.2.1), pair.1))
      (((definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d).measurable.comp
        (f := fun pair : X => definition73BottomEndPhaseRestriction pair.2.1)
        (measurable_definition73BottomEndPhaseRestriction.comp
          (f := fun pair : X => pair.2.1) measurable_snd.fst)).prodMk
          measurable_fst)
  let K : Kernel X First := backward.comap live hlive
  letI : IsSFiniteKernel K := by dsimp only [K]; infer_instance
  have htest : Measurable (fun pair :
      (PhasePoint d × Definition73AllEdgeRealAssociatedVariables d (Free)) ×
        Definition73GrowingHistoryPrefix d (M) 1 =>
      Q (restoreRaw source wf site schedule first presentations pair.2 pair.1.2)) :=
    hQ.comp (f := fun pair : X × First =>
      restoreRaw source wf site schedule first presentations pair.2 pair.1.2)
      ((measurable_restoreRaw source wf site schedule first presentations).comp
      (f := fun pair : X × First => (pair.2, pair.1.2))
      (measurable_snd.prodMk measurable_fst.snd))
  exact htest.lintegral_kernel_prod_right' (κ := K)

/-- Exact whole-source top-C angular formula. The actual independent free
RAW source retains its genuine mass; Q keeps every original edge/time.
The one surface scalar and the one incoming flux are explicit. -/
theorem lintegral_original_eq_free_raw_angular
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Q : Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞} (hQ : Measurable Q) :
    let P := chosenPresentations source wf site full kind shape presentations
    (∫⁻ state, Q state ∂schedule.definition73ScheduledRegularJointMeasure P epsilon) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ raw, ∫⁻ theta, flux (rawAnchor source wf site full kind shape raw) theta *
          Q (restore source wf site full kind shape schedule first P epsilon raw theta)
          ∂angularMeasure d
          ∂(freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure
            (freePresentations source wf site P) epsilon := by
  let P := chosenPresentations source wf site full kind shape presentations
  let mu : Measure (Definition73AllEdgeRealAssociatedVariables d (Free)) :=
    (freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure
    (d := d) (freePresentations source wf site P) epsilon
  letI : SFinite mu := (freeSchedule source wf site schedule).sFinite_definition73ScheduledRegularJointMeasure
    (freePresentations source wf site P) epsilon
  let F : PhasePoint d × Definition73AllEdgeRealAssociatedVariables d (Free) → ℝ≥0∞ :=
    fun pair => ∫⁻ earlier, Q (restoreRaw source wf site schedule first P earlier pair.2)
      ∂backwardPrefixKernel schedule wf.linePathWellFormed P epsilon 1
        (by have := (schedule.indexOf site).isLt; omega)
        (assembleLive source wf site full kind shape
          (definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d
            (definition73BottomEndPhaseRestriction pair.2.1)) pair.1)
  have hF : Measurable F :=
    measurable_backwardTest source wf site full kind shape schedule first P epsilon hQ
  calc
    _ = ∫⁻ phase : PhasePoint d, ∫⁻ raw, F (phase, raw) ∂mu ∂volume :=
      lintegral_original_eq_phase_freeRaw_backward
        source wf site full kind shape schedule first P hd he hQ
    _ = ∫⁻ raw, ∫⁻ phase : PhasePoint d, F (phase, raw) ∂volume ∂mu :=
      lintegral_lintegral_swap hF.aemeasurable
    _ = ∫⁻ raw, ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ theta, flux (rawAnchor source wf site full kind shape raw) theta *
          Q (restore source wf site full kind shape schedule first P epsilon raw theta)
          ∂angularMeasure d ∂mu := by
      apply lintegral_congr
      intro raw
      have hT : Measurable (fun pair : PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d)) =>
          Q (pairRestore source wf site full kind shape schedule first P raw pair.1 pair.2)) :=
        hQ.comp (f := fun pair : PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d)) =>
          pairRestore source wf site full kind shape schedule first P raw pair.1 pair.2)
          ((measurable_pairRestore source wf site full kind shape schedule first P).comp
          (f := fun pair : PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d)) => (raw, pair))
          (measurable_const.prodMk measurable_id))
      calc
        _ = ∫⁻ phase : PhasePoint d, ∫⁻ output,
            Q (pairRestore source wf site full kind shape schedule first P raw phase output)
            ∂CollisionJointReversal.reverseContactKernel d epsilon
              (rawAnchor source wf site full kind shape raw, phase) :=
          lintegral_congr (fun phase => first_pairing source wf site full kind shape
            schedule first presentations epsilon raw phase hQ)
        _ = _ := ActualTopCReverseAngular.lintegral_reverseContact_eq_original_angular
          hd he (rawAnchor source wf site full kind shape raw) hT
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end

end Boltzmann.Molecule.ActualTopCSourceAngular
