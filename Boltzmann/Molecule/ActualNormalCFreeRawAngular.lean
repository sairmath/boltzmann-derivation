module

public import Boltzmann.Molecule.ActualNormalCBottomAngular

/-!
# Actual bottom-C angular insertion over the actual free raw source

This is only the exact terminal-chart consumer of C2256. The actual free
raw state is taken to its complete terminal history by the inverse of the
existing terminalStateMeasurableEquiv. Every free edge and signed clock is
retained. The connecting anchor becomes the literal top endpoint of the
same actual free line chosen geometrically before dimension, radius or Q.

The angular restoration and single-flux test are jointly measurable in the
entire raw free state, time, sphere normal and partner velocity. The source
on the right is the SAME actual free child's scheduled regular raw measure.
No literal raw-cut reader equation or copied-fixed tuple equation is assumed
or claimed; those remain the next separate finite/support correspondence.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNormalCFreeRawAngular

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualNormalCSourceReadback ActualNormalCIncomingReaders ActualNormalCBottomAngular
open GrowingPrefixForwardJoint RegularJointBackwardAssembly
open scoped ENNReal InnerProductSpace

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData source wf S false)
local notation "freePath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed source wf S true)

/-- The complete inverse chart of the SAME actual free child. -/
def freeHistoryOfRaw {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d (Free)) :
    Definition73GrowingHistoryPrefix d (Free) (Free).atomCount :=
  (terminalStateMeasurableEquiv (freeSchedule source wf site schedule) freePath
    (freePresentations source wf site presentations)).symm state

theorem measurable_freeHistoryOfRaw {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (presentations : (M).Definition73AtomBranchPresentationFamily) :
    Measurable (freeHistoryOfRaw source wf site (d := d) schedule presentations) :=
  (terminalStateMeasurableEquiv (freeSchedule source wf site schedule) freePath
    (freePresentations source wf site presentations)).symm.measurable

/-- This equality includes EVERY free raw edge coordinate and real atom
clock, not merely the terminal live configuration. -/
theorem decode_freeHistoryOfRaw {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d (Free)) :
    terminalStateMeasurableEquiv (freeSchedule source wf site schedule) freePath
      (freePresentations source wf site presentations)
      (freeHistoryOfRaw source wf site schedule presentations state) = state :=
  MeasurableEquiv.apply_symm_apply _ state

theorem freeHistoryOfRaw_decode {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (history : Definition73GrowingHistoryPrefix d (Free) (Free).atomCount) :
    freeHistoryOfRaw source wf site schedule presentations
      (terminalStateMeasurableEquiv (freeSchedule source wf site schedule) freePath
        (freePresentations source wf site presentations) history) = history :=
  MeasurableEquiv.symm_apply_apply _ history

/-- Literal raw top-end reader of the geometrically chosen free line. -/
def rawAnchor (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d (Free)) : PhasePoint d :=
  state.1 ((freePath).lineEnds.topEndOf (firstFreeLine source wf site full kind shape)).1

theorem measurable_rawAnchor (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ} :
    Measurable (rawAnchor source wf site full kind shape (d := d)) :=
  (measurable_pi_apply _).comp measurable_fst

theorem rawAnchor_terminalState (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (history : Definition73GrowingHistoryPrefix d (Free) (Free).atomCount) :
    rawAnchor source wf site full kind shape
      (terminalStateMeasurableEquiv (freeSchedule source wf site schedule) freePath
        (freePresentations source wf site presentations) history) =
      freeAnchor source wf site full kind shape schedule presentations history :=
  (congrFun (terminalLive_eq_originalTop (freeSchedule source wf site schedule) freePath
    (freePresentations source wf site presentations) history)
      (firstFreeLine source wf site full kind shape)).symm

theorem freeAnchor_historyOfRaw (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d (Free)) :
    freeAnchor source wf site full kind shape schedule presentations
      (freeHistoryOfRaw source wf site schedule presentations state) =
      rawAnchor source wf site full kind shape state := by
  have read := rawAnchor_terminalState source wf site full kind shape schedule presentations
    (freeHistoryOfRaw source wf site schedule presentations state)
  rw [decode_freeHistoryOfRaw] at read
  exact read.symm

/-- Literal restoration through the complete inverse free chart, followed
by C2256's existing full original angular decoder. -/
def restore (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d (Free))
    (time : ℝ) (omega : HardSphere.CollisionNormal d) (velocity : Velocity d) :
    Definition73AllEdgeRealAssociatedVariables d (M) :=
  angularRawDecode source wf site full kind shape schedule last presentations epsilon
    (freeHistoryOfRaw source wf site schedule presentations state) time omega velocity

theorem restore_terminalState (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (history : Definition73GrowingHistoryPrefix d (Free) (Free).atomCount)
    (time : ℝ) (omega : HardSphere.CollisionNormal d) (velocity : Velocity d) :
    restore source wf site full kind shape schedule last presentations epsilon
      (terminalStateMeasurableEquiv (freeSchedule source wf site schedule) freePath
        (freePresentations source wf site presentations) history) time omega velocity =
      angularRawDecode source wf site full kind shape schedule last presentations epsilon
        history time omega velocity := by
  unfold restore
  rw [freeHistoryOfRaw_decode]

/-- Full joint measurability, including all free raw coordinates and the
three independent angular integration parameters. -/
theorem measurable_restore (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    Measurable (fun input : ((Definition73AllEdgeRealAssociatedVariables d (Free) × ℝ) ×
      HardSphere.CollisionNormal d) × Velocity d =>
      restore source wf site full kind shape schedule last presentations epsilon
        input.1.1.1 input.1.1.2 input.1.2 input.2) := by
  let A := ((Definition73AllEdgeRealAssociatedVariables d (Free) × ℝ) ×
    HardSphere.CollisionNormal d) × Velocity d
  let history : A → Definition73GrowingHistoryPrefix d (Free) (Free).atomCount :=
    fun input => freeHistoryOfRaw source wf site schedule presentations input.1.1.1
  have hhistory : Measurable history :=
    (measurable_freeHistoryOfRaw source wf site schedule presentations).comp
      (f := fun input : A => input.1.1.1)
      (measurable_fst.comp (measurable_fst.comp measurable_fst))
  let anchor : A → PhasePoint d :=
    fun input => freeAnchor source wf site full kind shape schedule presentations (history input)
  have hanchor : Measurable anchor :=
    (measurable_freeAnchor source wf site full kind shape schedule presentations).comp
      (f := history) hhistory
  have htime : Measurable (fun input : A => input.1.1.2) :=
    measurable_snd.comp (measurable_fst.comp measurable_fst)
  have hnormal : Measurable (fun input : A => (input.1.2 : Velocity d)) :=
    measurable_subtype_coe.comp (measurable_snd.comp measurable_fst)
  have hvelocity : Measurable (fun input : A => (input.2 : Velocity d)) := measurable_snd
  have hrelative : Measurable (fun input : A => (anchor input).2 - input.2) :=
    hanchor.snd.sub hvelocity
  have hdisplacement : Measurable
      (fun input : A => input.1.1.2 • ((anchor input).2 - input.2)) :=
    htime.smul hrelative
  have hposition : Measurable (fun input : A =>
      (anchor input).1 + input.1.1.2 • ((anchor input).2 - input.2) -
        epsilon • (input.1.2 : Velocity d)) :=
    (hanchor.fst.add hdisplacement).sub (hnormal.const_smul epsilon)
  let phase : A → PhasePoint d := fun input =>
    ((anchor input).1 + input.1.1.2 • ((anchor input).2 - input.2) -
      epsilon • (input.1.2 : Velocity d), input.2)
  have hphase : Measurable phase := hposition.prodMk hvelocity
  have houtput : Measurable (fun input : A =>
      (definition73SerialOutput .C epsilon
        (input.1.1.2, (anchor input, phase input)), input.1.1.2)) :=
    ((continuous_definition73SerialOutput .C epsilon).measurable.comp
      (f := fun input : A => (input.1.1.2, (anchor input, phase input)))
      (htime.prodMk (hanchor.prodMk hphase))).prodMk htime
  have composed : Measurable (fun input : A =>
      rawStepDecode source wf site full kind shape schedule last presentations
        (phase input) (history input)
        (definition73SerialOutput .C epsilon
          (input.1.1.2, (anchor input, phase input)), input.1.1.2)) :=
    (measurable_rawStepDecode source wf site full kind shape schedule last presentations).comp
      (f := fun input : A => ((phase input, history input),
        (definition73SerialOutput .C epsilon
          (input.1.1.2, (anchor input, phase input)), input.1.1.2)))
      ((hphase.prodMk hhistory).prodMk houtput)
  exact composed

/-- Single incoming flux at the literal actual free top-end anchor. -/
def incomingFlux (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d (Free))
    (omega : HardSphere.CollisionNormal d) (velocity : Velocity d) : ℝ≥0∞ :=
  ENNReal.ofReal (-min
    (⟪(rawAnchor source wf site full kind shape state).2 - velocity, (omega : Velocity d)⟫_ℝ) 0)

theorem measurable_incomingFlux (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ} :
    Measurable (fun input : ((Definition73AllEdgeRealAssociatedVariables d (Free) × ℝ) ×
      HardSphere.CollisionNormal d) × Velocity d =>
      incomingFlux source wf site full kind shape input.1.1.1 input.1.2 input.2) := by
  unfold incomingFlux rawAnchor
  fun_prop

theorem measurable_angularTest (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    {Q : Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞} (hQ : Measurable Q) :
    Measurable (fun input : ((Definition73AllEdgeRealAssociatedVariables d (Free) × ℝ) ×
      HardSphere.CollisionNormal d) × Velocity d =>
      incomingFlux source wf site full kind shape input.1.1.1 input.1.2 input.2 *
        Q (restore source wf site full kind shape schedule last presentations epsilon
          input.1.1.1 input.1.1.2 input.1.2 input.2)) :=
  (measurable_incomingFlux source wf site full kind shape).mul
    (hQ.comp (measurable_restore source wf site full kind shape schedule last presentations epsilon))

/-- Exact actual free RAW-source consumer of C2256, for the same full Q,
chosen source family, unnormalized sphere and single epsilon radius factor. -/
theorem lintegral_regularJoint_eq_free_raw_angular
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
        ∫⁻ state, ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
          incomingFlux source wf site full kind shape state omega velocity *
            Q (restore source wf site full kind shape schedule last P epsilon state time omega velocity)
          ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume
          ∂(freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure
            (freePresentations source wf site P) epsilon := by
  let P := chosenPresentations source wf site full kind shape presentations
  let e := terminalStateMeasurableEquiv (d := d) (freeSchedule source wf site schedule)
    freePath (freePresentations source wf site P)
  let profile : Definition73AllEdgeRealAssociatedVariables d (Free) → ℝ≥0∞ := fun state =>
    ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
      incomingFlux source wf site full kind shape state omega velocity *
        Q (restore source wf site full kind shape schedule last P epsilon state time omega velocity)
      ∂volume ∂HardSphere.collisionSphereMeasure d
  have hprofile : Measurable profile := by
    have joint := measurable_angularTest source wf site full kind shape schedule last P epsilon hQ
    have velocity := joint.lintegral_prod_right' (ν := (volume : Measure (Velocity d)))
    have normal := velocity.lintegral_prod_right' (ν := HardSphere.collisionSphereMeasure d)
    exact normal.lintegral_prod_right' (ν := (volume : Measure ℝ))
  have transport :
      (∫⁻ state, profile state
        ∂(freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure
          (freePresentations source wf site P) epsilon) =
        ∫⁻ history, profile (e history)
          ∂actualPrefixMeasure (freeSchedule source wf site schedule) freePath
            (freePresentations source wf site P) epsilon (Free).atomCount le_rfl := by
    rw [regularJointMeasure_eq_terminalPrefix_map
      (freeSchedule source wf site schedule) freePath (freePresentations source wf site P) epsilon]
    exact lintegral_map hprofile e.measurable
  have original := lintegral_regularJoint_eq_free_history_angular source wf site full kind shape
    schedule last presentations hd he hQ
  calc
    _ = ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ history, profile (e history)
          ∂actualPrefixMeasure (freeSchedule source wf site schedule) freePath
            (freePresentations source wf site P) epsilon (Free).atomCount le_rfl := by
      simpa only [profile, incomingFlux, e, rawAnchor_terminalState, restore_terminalState]
        using original
    _ = _ := congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (epsilon ^ (d - 1)) * value)
      transport.symm

end

end Boltzmann.Molecule.ActualNormalCFreeRawAngular
