module

public import Boltzmann.Molecule.ActualNormalCLastStep
public import Boltzmann.Molecule.ActualNormalCIncomingReaders
public import Boltzmann.Molecule.Definition91FixedFirstPositionSurface

/-!
# The actual bottom-last C source in angular variables

The source presentation family is explicitly updated at the actual C site
to the geometric presentation used by the literal free-plus-one-line chart.
Its first incoming phase is the actual free child's current first-line
phase; its second incoming phase is precisely the omitted native phase.

The full original raw-state decoder, all previous outputs and every signed
clock remain inside Q. Tonelli moves the native omitted phase inside the
actual free child's OWN complete history source. The existing fixed-first
position/sphere theorem supplies one radius factor and one incoming flux.
No independence, source alignment, copied-fixed reader, normalization or
pointwise contact-support premise is introduced. Identifying the literal
cut/free raw reader and copied-fixed tuple is the next separate step.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNormalCBottomAngular

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualNormalCSourceReadback ActualNormalCPhaseSplit
open ActualNormalCLastStep ActualNormalCIncomingReaders
open GrowingPrefixForwardJoint
open scoped ENNReal InnerProductSpace ProbabilityTheory

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData source wf S false)
local notation "freePath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed source wf S true)

/-- The same geometric site presentation used by C2253/C2255, installed
in the actual source family. All other original presentations are retained. -/
def chosenPresentations (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (presentations : (M).Definition73AtomBranchPresentationFamily) :
    (M).Definition73AtomBranchPresentationFamily :=
  Function.update presentations site (sitePresentation source wf site full kind shape)

theorem chosenPresentations_site (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (presentations : (M).Definition73AtomBranchPresentationFamily) :
    chosenPresentations source wf site full kind shape presentations site =
      sitePresentation source wf site full kind shape :=
  Function.update_self site _ presentations

/-- The connecting anchor is read from the ACTUAL free child's current
configuration at its terminal history, not from a fresh phase source. -/
def freeAnchor (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (history : Definition73GrowingHistoryPrefix d (Free) (Free).atomCount) : PhasePoint d :=
  ((freeSchedule source wf site schedule).definition73GrowingLivePhaseReader
    freePath (freePresentations source wf site presentations) (Free).atomCount le_rfl history)
      (firstFreeLine source wf site full kind shape)

theorem measurable_freeAnchor (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (presentations : (M).Definition73AtomBranchPresentationFamily) :
    Measurable (freeAnchor source wf site full kind shape (d := d) schedule presentations) :=
  (measurable_pi_apply (firstFreeLine source wf site full kind shape)).comp
    ((freeSchedule source wf site schedule).measurable_definition73GrowingLivePhaseReader
      freePath (freePresentations source wf site presentations) (Free).atomCount le_rfl)

/-- Complete original raw readback after appending the genuine last-site
output. Both the omitted phase and the full free history remain arguments. -/
def rawStepDecode (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (phase : PhasePoint d)
    (history : Definition73GrowingHistoryPrefix d (Free) (Free).atomCount)
    (output : Definition73LocalPhaseTimeOutput d) :
    Definition73AllEdgeRealAssociatedVariables d (M) :=
  terminalDecode source wf site schedule last presentations
    (definition73GrowingHistoryAppend (Free).atomCount
      ((reconstructPrefix source wf site full kind shape schedule presentations phase history).2,
        output))

theorem measurable_rawStepDecode (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily) :
    Measurable (fun pair : (PhasePoint d ×
      Definition73GrowingHistoryPrefix d (Free) (Free).atomCount) ×
        Definition73LocalPhaseTimeOutput d =>
      rawStepDecode source wf site full kind shape schedule last presentations
        pair.1.1 pair.1.2 pair.2) := by
  have reconstructedMeasurable : Measurable
      (fun pair : (PhasePoint d ×
        Definition73GrowingHistoryPrefix d (Free) (Free).atomCount) ×
          Definition73LocalPhaseTimeOutput d =>
        reconstructPrefix source wf site full kind shape schedule presentations
          pair.1.1 pair.1.2) :=
    (measurable_reconstructPrefix source wf site full kind shape
    (d := d) schedule presentations).comp
      (f := fun pair : (PhasePoint d ×
        Definition73GrowingHistoryPrefix d (Free) (Free).atomCount) ×
          Definition73LocalPhaseTimeOutput d => pair.1) measurable_fst
  exact (measurable_terminalDecode source wf site schedule last presentations).comp
    (f := fun pair : (PhasePoint d ×
      Definition73GrowingHistoryPrefix d (Free) (Free).atomCount) ×
        Definition73LocalPhaseTimeOutput d =>
      definition73GrowingHistoryAppend (Free).atomCount
        ((reconstructPrefix source wf site full kind shape schedule presentations
          pair.1.1 pair.1.2).2, pair.2))
    ((measurable_definition73GrowingHistoryAppend (Free).atomCount).comp
      (f := fun pair : (PhasePoint d ×
        Definition73GrowingHistoryPrefix d (Free) (Free).atomCount) ×
          Definition73LocalPhaseTimeOutput d =>
        ((reconstructPrefix source wf site full kind shape schedule presentations
          pair.1.1 pair.1.2).2, pair.2))
      (reconstructedMeasurable.snd.prodMk measurable_snd))

/-- Exact incoming pair for the explicitly updated SOURCE presentation.
The free current anchor does not depend on the integrated missing phase. -/
theorem chosen_siteInput (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (phase : PhasePoint d)
    (history : Definition73GrowingHistoryPrefix d (Free) (Free).atomCount) :
    let P := chosenPresentations source wf site full kind shape presentations
    siteInput source site P
      (reconstructPrefix source wf site full kind shape schedule P phase history).1 =
      (freeAnchor source wf site full kind shape schedule P history, phase) := by
  dsimp only
  unfold siteInput
  rw [chosenPresentations_site]
  exact reconstructPrefix_incomingPair source wf site full kind shape schedule
    (chosenPresentations source wf site full kind shape presentations) phase history

/-- Literal angular raw decoder. The output is the genuine ordered C
serial output and the appended clock is the SAME integration time. -/
def angularRawDecode (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (history : Definition73GrowingHistoryPrefix d (Free) (Free).atomCount)
    (time : ℝ) (omega : HardSphere.CollisionNormal d) (velocity : Velocity d) :
    Definition73AllEdgeRealAssociatedVariables d (M) :=
  let anchor := freeAnchor source wf site full kind shape schedule presentations history
  let phase : PhasePoint d :=
    (anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d), velocity)
  rawStepDecode source wf site full kind shape schedule last presentations phase history
    (definition73SerialOutput .C epsilon (time, (anchor, phase)), time)

/-- The actual C source equals the actual free child's OWN full-history
source against the single-flux angular insertion. The sphere measure is
unnormalized and the single epsilon radius factor is displayed explicitly.
Q is the SAME arbitrary measurable full original all-edge/time test. -/
theorem lintegral_regularJoint_eq_free_history_angular
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Q : Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞} (hQ : Measurable Q) :
    let P := chosenPresentations source wf site full kind shape presentations
    (∫⁻ state, Q state ∂schedule.definition73ScheduledRegularJointMeasure P epsilon) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ history, ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
          ∫⁻ velocity : Velocity d,
            ENNReal.ofReal (-min
              (⟪(freeAnchor source wf site full kind shape schedule P history).2 - velocity,
                (omega : Velocity d)⟫_ℝ) 0) *
              Q (angularRawDecode source wf site full kind shape schedule last P epsilon
                history time omega velocity)
            ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume
            ∂actualPrefixMeasure (freeSchedule source wf site schedule) freePath
              (freePresentations source wf site P) epsilon (Free).atomCount le_rfl := by
  let P := chosenPresentations source wf site full kind shape presentations
  let mu : Measure (Definition73GrowingHistoryPrefix d (Free) (Free).atomCount) :=
    actualPrefixMeasure (freeSchedule source wf site schedule) freePath
      (freePresentations source wf site P) epsilon (Free).atomCount le_rfl
  letI : SFinite mu := sFinite_actualPrefixMeasure (freeSchedule source wf site schedule)
    freePath (freePresentations source wf site P) epsilon (Free).atomCount le_rfl
  letI : IsSFiniteKernel (definition73PhaseTimeRegularContactKernel d .C) :=
    isSFiniteKernel_definition73PhaseTimeRegularContactKernel d .C
  let anchor := freeAnchor source wf site full kind shape (d := d) schedule P
  have hanchor : Measurable anchor :=
    measurable_freeAnchor source wf site full kind shape schedule P
  let test : (PhasePoint d ×
      Definition73GrowingHistoryPrefix d (Free) (Free).atomCount) ×
        Definition73LocalPhaseTimeOutput d → ℝ≥0∞ := fun pair =>
    Q (rawStepDecode source wf site full kind shape schedule last P
      pair.1.1 pair.1.2 pair.2)
  have htest : Measurable test := hQ.comp
    (measurable_rawStepDecode source wf site full kind shape schedule last P)
  let K : Kernel (PhasePoint d ×
      Definition73GrowingHistoryPrefix d (Free) (Free).atomCount)
        (Definition73LocalPhaseTimeOutput d) :=
    (definition73PhaseTimeRegularContactKernel d .C).comap
      (fun pair => (epsilon, (anchor pair.2, pair.1)))
      (measurable_const.prodMk ((hanchor.comp measurable_snd).prodMk measurable_fst))
  let profile : PhasePoint d ×
      Definition73GrowingHistoryPrefix d (Free) (Free).atomCount → ℝ≥0∞ := fun pair =>
    ∫⁻ output, test (pair, output) ∂K pair
  have hprofile : Measurable profile := htest.lintegral_kernel_prod_right' (κ := K)
  have rawSource :
      (∫⁻ state, Q state ∂schedule.definition73ScheduledRegularJointMeasure P epsilon) =
        ∫⁻ phase : PhasePoint d, ∫⁻ history, profile (phase, history) ∂mu := by
    have sourceStep := lintegral_regularJoint_eq_free_source_lastC source wf site
      full kind shape schedule last P hd he hQ
    rw [sourceStep]
    apply lintegral_congr
    intro phase
    apply lintegral_congr
    intro history
    rw [chosen_siteInput source wf site full kind shape schedule presentations phase history]
    rfl
  have localAngular (history : Definition73GrowingHistoryPrefix d (Free) (Free).atomCount) :
      (∫⁻ phase : PhasePoint d, profile (phase, history)) =
        ENNReal.ofReal (epsilon ^ (d - 1)) *
          ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
            ENNReal.ofReal (-min (⟪(anchor history).2 - velocity,
              (omega : Velocity d)⟫_ℝ) 0) *
              Q (angularRawDecode source wf site full kind shape schedule last P epsilon
                history time omega velocity)
            ∂volume ∂HardSphere.collisionSphereMeasure d := by
    let z := anchor history
    let localTest : PhasePoint d × Definition73LocalPhaseTimeOutput d → ℝ≥0∞ :=
      fun pair => test ((pair.1, history), pair.2)
    have hlocalTest : Measurable localTest := htest.comp
      ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    have hlocal : Measurable (fun phase : PhasePoint d => profile (phase, history)) :=
      hprofile.comp (measurable_id.prodMk measurable_const)
    let position : Velocity d × (ℝ × HardSphere.CollisionNormal d) → Velocity d :=
      fun input => z.1 + input.2.1 • (z.2 - input.1) - epsilon • (input.2.2 : Velocity d)
    let F : Velocity d × (ℝ × HardSphere.CollisionNormal d) → ℝ≥0∞ := fun input =>
      ENNReal.ofReal (-min (⟪z.2 - input.1, (input.2.2 : Velocity d)⟫_ℝ) 0) *
        localTest ((position input, input.1),
          (definition73SerialOutput .C epsilon
            (input.2.1, (z, (position input, input.1))), input.2.1))
    have hposition : Measurable position := by
      dsimp only [position]
      fun_prop
    have hsecond : Measurable (fun input : Velocity d × (ℝ × HardSphere.CollisionNormal d) =>
        (position input, input.1)) := hposition.prodMk measurable_fst
    have htime : Measurable (fun input : Velocity d × (ℝ × HardSphere.CollisionNormal d) =>
        input.2.1) := measurable_fst.comp measurable_snd
    have hserial : Measurable (fun input : Velocity d × (ℝ × HardSphere.CollisionNormal d) =>
        definition73SerialOutput .C epsilon (input.2.1, (z, (position input, input.1)))) :=
      (continuous_definition73SerialOutput .C epsilon).measurable.comp
        (htime.prodMk (measurable_const.prodMk hsecond))
    have hflux : Measurable (fun input : Velocity d × (ℝ × HardSphere.CollisionNormal d) =>
        ENNReal.ofReal (-min (⟪z.2 - input.1, (input.2.2 : Velocity d)⟫_ℝ) 0)) := by
      fun_prop
    have hF : Measurable F :=
      hflux.mul (hlocalTest.comp (hsecond.prodMk (hserial.prodMk htime)))
    have phaseSplit : (∫⁻ phase : PhasePoint d, profile (phase, history)) =
        ∫⁻ velocity : Velocity d, ∫⁻ position : Velocity d, profile ((position, velocity), history) := by
      change (∫⁻ phase, profile (phase, history)
        ∂(volume : Measure (Velocity d)).prod (volume : Measure (Velocity d))) = _
      exact lintegral_prod_symm _ hlocal.aemeasurable
    have sphere (velocity : Velocity d) :
        (∫⁻ position : Velocity d, profile ((position, velocity), history)) =
          ENNReal.ofReal (epsilon ^ (d - 1)) *
            ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
              F (velocity, (time, omega)) ∂HardSphere.collisionSphereMeasure d := by
      have hpositionTest : Measurable
          (fun pair : Velocity d × Definition73LocalPhaseTimeOutput d =>
            localTest ((pair.1, velocity), pair.2)) :=
        hlocalTest.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
      exact FixedFirstPositionSurface.lintegral_phaseTimeRegularContact_fixedFirst_position_sphere
        hd he .C z.1 z.2 velocity hpositionTest
    have rotate :
        (∫⁻ velocity : Velocity d, ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
          F (velocity, (time, omega)) ∂HardSphere.collisionSphereMeasure d) =
          ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
            F (velocity, (time, omega)) ∂volume ∂HardSphere.collisionSphereMeasure d := by
      have hright : Measurable (fun pair : ℝ × HardSphere.CollisionNormal d =>
          ∫⁻ velocity : Velocity d, F (velocity, pair)) := hF.lintegral_prod_left'
      calc
        _ = ∫⁻ velocity : Velocity d, ∫⁻ pair,
            F (velocity, pair) ∂(volume : Measure ℝ).prod (HardSphere.collisionSphereMeasure d) := by
          apply lintegral_congr
          intro velocity
          exact (lintegral_prod _ (hF.comp measurable_prodMk_left).aemeasurable).symm
        _ = ∫⁻ pair, ∫⁻ velocity : Velocity d, F (velocity, pair)
            ∂volume ∂(volume : Measure ℝ).prod (HardSphere.collisionSphereMeasure d) :=
          lintegral_lintegral_swap hF.aemeasurable
        _ = _ := lintegral_prod _ hright.aemeasurable
    calc
      _ = ∫⁻ velocity : Velocity d, ∫⁻ position : Velocity d,
          profile ((position, velocity), history) := phaseSplit
      _ = ∫⁻ velocity : Velocity d, ENNReal.ofReal (epsilon ^ (d - 1)) *
          ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
            F (velocity, (time, omega)) ∂HardSphere.collisionSphereMeasure d :=
        lintegral_congr sphere
      _ = ENNReal.ofReal (epsilon ^ (d - 1)) *
          ∫⁻ velocity : Velocity d, ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
            F (velocity, (time, omega)) ∂HardSphere.collisionSphereMeasure d :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = _ := by
        rw [rotate]
        rfl
  calc
    _ = ∫⁻ phase : PhasePoint d, ∫⁻ history, profile (phase, history) ∂mu := rawSource
    _ = ∫⁻ history, ∫⁻ phase : PhasePoint d, profile (phase, history) ∂volume ∂mu :=
      lintegral_lintegral_swap hprofile.aemeasurable
    _ = ∫⁻ history, ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
          ENNReal.ofReal (-min (⟪(anchor history).2 - velocity,
            (omega : Velocity d)⟫_ℝ) 0) *
            Q (angularRawDecode source wf site full kind shape schedule last P epsilon
              history time omega velocity)
          ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume ∂mu :=
      lintegral_congr localAngular
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end

end Boltzmann.Molecule.ActualNormalCBottomAngular
