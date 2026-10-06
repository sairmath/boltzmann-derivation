module

public import Boltzmann.Molecule.ActualMixedSelectedSpine

/-!
# Actual source equality for selected C/O nodes between kept native steps

The induction follows the EXISTING actual cut tree. At kept nodes the true
native recovered-state source theorem is used at the current free state.
At selected nodes the true angular source theorem contributes one flux and
the complete restored Q. The exact original epsilon factor is distributed
to actual fixed children, and cancels only the selected normal-three surface
factor. Geometric choices and the SAME O incoming witnesses precede every
analytic parameter. No step source equality is a public premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMixedSelectedSource

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputNormalization
open ActualProfileCutTree ActualNativeFreeSpine ActualGeneralFreeFullness
open ActualMixedSelectedSpine ActualNormalThreeAngularChart
open scoped ENNReal

noncomputable section

/-- O incoming orientations for the SAME selected choices; C geometry is
already part of Choices and kept steps introduce no orientation. -/
def Orientations {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (selection : Selection tree) : Type :=
  match selection with
  | .leaf _ _ => PUnit
  | .normalKeep _ _ _ next => Orientations next
  | .normalSelect _ _ _ next => Bool × Orientations next
  | .sameSideTwo _ _ _ _ next => Orientations next
  | .mixedTwo _ _ _ _ _ _ _ _ _ next => Orientations next
  | .collisionKeep _ _ _ _ _ next => Orientations next
  | .collisionSelect _ _ _ _ _ next => Orientations next

/-- Literal incoming-pair readback retained with the source-law choices.
This is geometry, not a support or measure-matching assumption. -/
def IncomingWitness {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (selection : Selection tree)
    (choices : Choices selection) (orientations : Orientations selection) : Prop :=
  match selection with
  | .leaf _ _ => True
  | .normalKeep _ _ _ next => IncomingWitness next choices orientations
  | .normalSelect deletion _ _ next =>
      (∀ (d : ℕ) (epsilon : ℝ)
        (state : Definition73AllEdgeRealAssociatedVariables d
          (generalCutOutputData _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) true).incidence)
        (theta : AngularVariables d),
        let phase : PhasePoint d :=
          ((state.1 choices.1).1 + theta.1 • ((state.1 choices.1).2 - theta.2.2) -
            epsilon • (theta.2.1 : Velocity d), theta.2.2)
        (canonicalFamily deletion.sourceWellFormed deletion.site.atom).incomingPhasePair
          (restore deletion choices.1 epsilon state theta).1 =
          if orientations.1 then (phase, state.1 choices.1) else (state.1 choices.1, phase)) ∧
        IncomingWitness next choices.2 orientations.2
  | .sameSideTwo _ _ _ _ next => IncomingWitness next choices orientations
  | .mixedTwo _ _ _ _ _ _ _ _ _ next => IncomingWitness next choices orientations
  | .collisionKeep _ _ _ _ _ next => IncomingWitness next choices.2 orientations
  | .collisionSelect _ _ _ _ _ next => IncomingWitness next choices.2 orientations

private theorem kept_factor
    (source : MoleculeData) (wf : source.WellFormed)
    (cut : Finset source.incidence.Atom) (d : ℕ) {epsilon : ℝ} (he : 0 < epsilon)
    (F : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source wf cut true).incidence → ℝ≥0∞) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.incidence epsilon) *
      (∫⁻ state, F state ∂actualSource (generalCutOutputData source wf cut true)
        (generalCutOutputData_wellFormed source wf cut true) d epsilon) =
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (generalCutOutputData source wf cut true).incidence epsilon) *
      (∫⁻ state, ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData source wf cut false).incidence epsilon) * F state
        ∂actualSource (generalCutOutputData source wf cut true)
          (generalCutOutputData_wellFormed source wf cut true) d epsilon) := by
  have nonnegative : 0 ≤ definition73AssociatedEpsilonFactor d
      (generalCutOutputData source wf cut true).incidence epsilon := zpow_nonneg he.le _
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul nonnegative,
    generalCutOutput_associatedEpsilonFactor_mul source wf cut d he.ne']

private theorem prepend_selected
    {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (selection : Selection tree) (choices : Choices selection) (full : data.IsFull)
    (d : ℕ) (epsilon : ℝ)
    (tailLaw : ∀ Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
      Measurable Q →
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ state, Q state ∂actualSource data wf d epsilon) =
          ∫⁻ theta, normalizedPairing selection choices full d epsilon theta Q
            ∂selectedAngleMeasure selection d)
    (G : Definition73AllEdgeRealAssociatedVariables d data.incidence × AngularVariables d → ℝ≥0∞)
    (hG : Measurable G) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
      (∫⁻ theta, ∫⁻ state, G (state, theta) ∂actualSource data wf d epsilon ∂angularMeasure d) =
        ∫⁻ pair, normalizedPairing selection choices full d epsilon pair.2
          (fun state => G (state, pair.1))
          ∂(angularMeasure d).prod (selectedAngleMeasure selection d) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc
    _ = ∫⁻ theta, ∫⁻ rest, normalizedPairing selection choices full d epsilon rest
          (fun state => G (state, theta)) ∂selectedAngleMeasure selection d
          ∂angularMeasure d := by
      apply lintegral_congr
      intro theta
      exact tailLaw (fun state => G (state, theta))
        (hG.comp (f := fun state => (state, theta)) (measurable_id.prodMk measurable_const))
    _ = _ := (lintegral_prod _
      (measurable_normalizedPairing_parameter selection d epsilon full choices
        (hG.comp measurable_swap)).aemeasurable).symm

private theorem exists_geometry
    (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)
    (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
    (shape : (generalCutOutputData source wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ) : Nonempty (ActualMixedNormalAngularPrefix.CGeometry source site) := by
  obtain ⟨_port, schedule, _fixed, _unique, oriented⟩ :=
    ActualNormalCNativeFactory.exists_extreme_native_source source wf site full kind shape
      (canonicalFamily wf)
  rcases oriented with top | bottom
  · exact ⟨Sum.inl ⟨schedule, top.2.1⟩⟩
  · exact ⟨Sum.inr ⟨schedule, bottom.2.1⟩⟩

private theorem exists_canonical_source
    {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (selection : Selection tree) :
    ∀ (full : data.IsFull), ∃ (choices : Choices selection) (orientations : Orientations selection),
      IncomingWitness selection choices orientations ∧
      ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
      Measurable Q →
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ state, Q state ∂actualSource data wf d epsilon) =
          ∫⁻ theta, normalizedPairing selection choices full d epsilon theta Q
            ∂selectedAngleMeasure selection d := by
  induction selection with
  | leaf data wf =>
      intro full
      refine ⟨PUnit.unit, PUnit.unit, True.intro, ?_⟩
      intro d _ epsilon _ Q _
      simp only [selectedAngleMeasure, normalizedPairing, lintegral_dirac]
  | normalKeep deletion shape free next ih =>
      intro full
      let freeFull := generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full
      obtain ⟨choices, orientations, incoming, tailLaw⟩ := ih freeFull
      refine ⟨choices, orientations, incoming, ?_⟩
      intro d hd epsilon he Q hQ
      let K := normalStepKernel deletion full shape d epsilon
      have hF : Measurable (fun state => ∫⁻ output, Q output ∂K state) := hQ.lintegral_kernel
      rw [normal_step_source deletion full shape d epsilon,
        Measure.lintegral_bind K.measurable.aemeasurable hQ.aemeasurable,
        kept_factor _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) d he]
      exact tailLaw d hd epsilon he _ (measurable_const.mul hF)
  | @normalSelect source target deletion shape free next ih =>
      intro full
      let freeWF := generalCutOutputData_wellFormed source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true
      let freeFull := generalCutOutput_free_isFull source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full
      obtain ⟨old, swapped, _, headIncoming, oneStep⟩ :=
        exists_lintegral_original_eq_angular_product_with_incoming deletion shape
          (canonicalSchedule deletion.sourceWellFormed) (canonicalSchedule deletion.targetWellFormed)
          (canonicalSchedule freeWF) (canonicalFamily deletion.sourceWellFormed)
          (canonicalFamily deletion.targetWellFormed) (canonicalFamily freeWF)
      obtain ⟨choices, orientations, incoming, tailLaw⟩ := ih freeFull
      refine ⟨(old, choices), (swapped, orientations), ⟨headIncoming, incoming⟩, ?_⟩
      intro d hd epsilon he Q hQ
      let A := generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true
      let G : Definition73AllEdgeRealAssociatedVariables d A.incidence × AngularVariables d → ℝ≥0∞ :=
        fun input => flux deletion old input.1 input.2 *
          Q (restore deletion old epsilon input.1 input.2)
      have hG : Measurable G :=
        (measurable_flux deletion old).mul (hQ.comp (measurable_restore deletion old epsilon))
      have step := oneStep d hd epsilon he Q hQ
      change (∫⁻ state, Q state ∂actualSource source deletion.sourceWellFormed d epsilon) =
        ENNReal.ofReal (epsilon ^ (d - 1)) *
          ∫⁻ state, ∫⁻ theta, G (state, theta) ∂angularMeasure d ∂actualSource A freeWF d epsilon at step
      rw [step, ← mul_assoc,
        ActualNormalThreeNormalization.ofReal_original_mul_surfaceScalar deletion shape d he,
        lintegral_lintegral_swap hG.aemeasurable]
      exact prepend_selected next choices freeFull d epsilon (tailLaw d hd epsilon he) G hG
  | sameSideTwo deletion shape sameSide free next ih =>
      intro full
      let freeFull := generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full
      obtain ⟨choices, orientations, incoming, tailLaw⟩ := ih freeFull
      refine ⟨choices, orientations, incoming, ?_⟩
      intro d hd epsilon he Q hQ
      let K := sameSideStepKernel deletion full shape sameSide d epsilon
      have hF : Measurable (fun state => ∫⁻ output, Q output ∂K state) := hQ.lintegral_kernel
      rw [same_side_step_source deletion full shape sameSide d epsilon,
        Measure.lintegral_bind K.measurable.aemeasurable hQ.aemeasurable,
        kept_factor _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) d he]
      exact tailLaw d hd epsilon he _ (measurable_const.mul hF)
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed free next ih =>
      intro full
      let freeFull := generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full
      obtain ⟨choices, orientations, incoming, tailLaw⟩ := ih freeFull
      refine ⟨choices, orientations, incoming, ?_⟩
      intro d hd epsilon he Q hQ
      let K := mixedStepKernel deletion full shape upper lower upperSide lowerSide
        upperFixed lowerFixed d epsilon
      have hF : Measurable (fun state => ∫⁻ output, Q output ∂K state) := hQ.lintegral_kernel
      rw [mixed_step_source deletion full shape upper lower upperSide lowerSide
        upperFixed lowerFixed d epsilon,
        Measure.lintegral_bind K.measurable.aemeasurable hQ.aemeasurable,
        kept_factor _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) d he]
      exact tailLaw d hd epsilon he _ (measurable_const.mul hF)
  | @collisionKeep source path site kind shape free next ih =>
      intro full
      let freeFull := generalCutOutput_free_isFull source path (Finset.univ.erase site) full
      obtain ⟨geometry⟩ := exists_geometry source path site full kind shape
      obtain ⟨choices, orientations, incoming, tailLaw⟩ := ih freeFull
      refine ⟨(geometry, choices), orientations, incoming, ?_⟩
      intro d hd epsilon he Q hQ
      let K := ActualNormalCRecoveredStep.stepKernel source path site full kind shape geometry d epsilon
      have hF : Measurable (fun state => ∫⁻ output, Q output ∂K state) := hQ.lintegral_kernel
      have step := ActualNormalCRecoveredStep.lintegral_original_eq_free_step source path site
        full kind shape geometry (canonicalSchedule path) (canonicalFamily path) hd he hQ
      change (∫⁻ state, Q state ∂actualSource source path d epsilon) = _ at step
      rw [step,
        kept_factor source path (Finset.univ.erase site) d he]
      exact tailLaw d hd epsilon he _ (measurable_const.mul hF)
  | @collisionSelect source path site kind shape free next ih =>
      intro full
      let freeFull := generalCutOutput_free_isFull source path (Finset.univ.erase site) full
      obtain ⟨geometry⟩ := exists_geometry source path site full kind shape
      obtain ⟨choices, orientations, incoming, tailLaw⟩ := ih freeFull
      refine ⟨(geometry, choices), orientations, incoming, ?_⟩
      intro d hd epsilon he Q hQ
      let A := generalCutOutputData source path (Finset.univ.erase site) true
      let G : Definition73AllEdgeRealAssociatedVariables d A.incidence × AngularVariables d → ℝ≥0∞ :=
        fun input => ActualNormalCStepAngular.flux source path site full kind shape geometry
          input.1 input.2 * Q (ActualNormalCStepAngular.restore source path site full kind shape
            geometry epsilon input.1 input.2)
      have hG : Measurable G :=
        (ActualNormalCStepAngular.measurable_flux source path site full kind shape geometry).mul
          (hQ.comp (ActualNormalCStepAngular.measurable_restore source path site full kind shape
            geometry epsilon))
      have step := ActualNormalCStepAngular.lintegral_original_eq_angular_free source path site
        full kind shape geometry (canonicalSchedule path) (canonicalFamily path) hd he hQ
      change (∫⁻ state, Q state ∂actualSource source path d epsilon) = _ at step
      rw [step,
        ← mul_assoc,
        ActualNormalThreeNormalization.ofReal_generalCut_mul_surfaceScalar source path
          (Finset.univ.erase site) shape d he]
      exact prepend_selected next choices freeFull d epsilon (tailLaw d hd epsilon he) G hG

/-- Genuine source equality for the stated finite actual mixed selection.
The SAME O incoming witnesses and C schedule geometry are constructed before
d, epsilon and Q. All kept native operators remain at their original positions. -/
theorem exists_original_eq_mixed_selected
    {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (selection : Selection tree) (full : data.IsFull)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    ∃ (choices : Choices selection) (orientations : Orientations selection),
      IncomingWitness selection choices orientations ∧
      ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
      Measurable Q →
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ state, Q state ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
          ∫⁻ theta, normalizedPairing selection choices full d epsilon theta Q
            ∂selectedAngleMeasure selection d := by
  obtain ⟨choices, orientations, incoming, law⟩ := exists_canonical_source selection full
  refine ⟨choices, orientations, incoming, ?_⟩
  intro d hd epsilon he Q hQ
  rw [schedule.definition73ScheduledRegularJointMeasure_eq_of_choices
    (canonicalSchedule wf) wf.linePathWellFormed presentations (canonicalFamily wf) epsilon]
  exact law d hd epsilon he Q hQ

end

end Boltzmann.Molecule.ActualMixedSelectedSource
