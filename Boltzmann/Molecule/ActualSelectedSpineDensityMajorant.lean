module

public import Boltzmann.Molecule.ActualSelectedSpineFluxObservation

/-!
# Removing the selected density in the same finite actual observation

Only the density factors at selected nodes are removed. Their scalar
product is still observed, every actual kept native kernel stays in order,
and the complete current raw state is retained. A measurable good-set
indicator is inserted on the OWN original source before applying the
proved joint observation. No extra flux is integrated on that source.
There is no division, mass-one assertion, fixed-angular support transfer,
or identification with a different source or terminal presentation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSelectedSpineDensityMajorant

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualProfileCutTree ActualNativeFreeSpine ActualGeneralFreeFullness
open ActualSelectedFreeSpineAngular ActualSelectedSpineFluxWeight
open ActualSelectedSpineFluxObservation ActualNormalThreeAngularChart
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
  {spine : FreeSpine tree}

/-- The same actual recursion with no selected density factor. Selected
nodes still update the observed scalar and restore the complete parent.
Kept kernels and the actual leaf source are unchanged. -/
def unweightedTracePairing {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} {spine : FreeSpine tree} (mask : Mask spine)
    (choices : Choices mask) (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    (theta : Angles mask d)
    (W : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) :
    ℝ≥0∞ :=
  match mask with
  | .leaf data wf => ∫⁻ state, W (1, state) ∂actualSource data wf d epsilon
  | .normalKeep deletion shape _free _rest next =>
      unweightedTracePairing next choices
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) d epsilon theta
        (fun obs => ∫⁻ output, W (obs.1, output)
          ∂normalStepKernel deletion full shape d epsilon obs.2)
  | .normalSelect deletion _shape _free _rest next =>
      unweightedTracePairing next choices.2
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) d epsilon theta.2
        (fun obs => W (flux deletion choices.1 obs.2 theta.1 * obs.1,
          restore deletion choices.1 epsilon obs.2 theta.1))
  | .sameSideTwo deletion shape sameSide _free _rest next =>
      unweightedTracePairing next choices
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) d epsilon theta
        (fun obs => ∫⁻ output, W (obs.1, output)
          ∂sameSideStepKernel deletion full shape sameSide d epsilon obs.2)
  | .mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed
      _free _rest next =>
      unweightedTracePairing next choices
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) d epsilon theta
        (fun obs => ∫⁻ output, W (obs.1, output)
          ∂mixedStepKernel deletion full shape upper lower upperSide lowerSide
            upperFixed lowerFixed d epsilon obs.2)

/-- Integrate the same independent selected angle variables, with the
selected densities removed but all actual kept operators retained. -/
def angularUnweightedTracePairing (mask : Mask spine) (choices : Choices mask)
    (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    (W : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) :
    ℝ≥0∞ :=
  ∫⁻ theta, unweightedTracePairing mask choices full d epsilon theta W
    ∂selectedAngleMeasure mask d

/-- Monotonicity retains every current-state dependence and fiber mass. -/
theorem unweightedTracePairing_mono (mask : Mask spine) (d : ℕ) (epsilon : ℝ) :
    ∀ (full : data.IsFull) (choices : Choices mask) (theta : Angles mask d)
      (W H : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞),
      (∀ obs, W obs ≤ H obs) →
      unweightedTracePairing mask choices full d epsilon theta W ≤
        unweightedTracePairing mask choices full d epsilon theta H := by
  induction mask with
  | leaf data wf =>
      intro full choices theta W H bound
      exact lintegral_mono (fun state => bound (1, state))
  | normalKeep deletion shape free rest next ih =>
      intro full choices theta W H bound
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices theta
        (fun obs => ∫⁻ output, W (obs.1, output)
          ∂normalStepKernel deletion full shape d epsilon obs.2)
        (fun obs => ∫⁻ output, H (obs.1, output)
          ∂normalStepKernel deletion full shape d epsilon obs.2)
        (fun obs => lintegral_mono (fun output => bound (obs.1, output)))
  | normalSelect deletion shape free rest next ih =>
      intro full choices theta W H bound
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices.2 theta.2
        (fun obs => W (flux deletion choices.1 obs.2 theta.1 * obs.1,
          restore deletion choices.1 epsilon obs.2 theta.1))
        (fun obs => H (flux deletion choices.1 obs.2 theta.1 * obs.1,
          restore deletion choices.1 epsilon obs.2 theta.1))
        (fun obs => bound (flux deletion choices.1 obs.2 theta.1 * obs.1,
          restore deletion choices.1 epsilon obs.2 theta.1))
  | sameSideTwo deletion shape sameSide free rest next ih =>
      intro full choices theta W H bound
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices theta
        (fun obs => ∫⁻ output, W (obs.1, output)
          ∂sameSideStepKernel deletion full shape sameSide d epsilon obs.2)
        (fun obs => ∫⁻ output, H (obs.1, output)
          ∂sameSideStepKernel deletion full shape sameSide d epsilon obs.2)
        (fun obs => lintegral_mono (fun output => bound (obs.1, output)))
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed
      free rest next ih =>
      intro full choices theta W H bound
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices theta
        (fun obs => ∫⁻ output, W (obs.1, output)
          ∂mixedStepKernel deletion full shape upper lower upperSide lowerSide
            upperFixed lowerFixed d epsilon obs.2)
        (fun obs => ∫⁻ output, H (obs.1, output)
          ∂mixedStepKernel deletion full shape upper lower upperSide lowerSide
            upperFixed lowerFixed d epsilon obs.2)
        (fun obs => lintegral_mono (fun output => bound (obs.1, output)))

theorem unweightedTracePairing_congr (mask : Mask spine) (choices : Choices mask)
    (full : data.IsFull) (d : ℕ) (epsilon : ℝ) (theta : Angles mask d)
    {W H : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (same : ∀ obs, W obs = H obs) :
    unweightedTracePairing mask choices full d epsilon theta W =
      unweightedTracePairing mask choices full d epsilon theta H := by
  exact le_antisymm
    (unweightedTracePairing_mono mask d epsilon full choices theta W H
      (fun obs => (same obs).le))
    (unweightedTracePairing_mono mask d epsilon full choices theta H W
      (fun obs => (same obs).symm.le))

private theorem measurable_step_observation
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) [IsSFiniteKernel K]
    {W : ℝ≥0∞ × Y → ℝ≥0∞} (hW : Measurable W) :
    Measurable (fun obs : ℝ≥0∞ × X => ∫⁻ output, W (obs.1, output) ∂K obs.2) := by
  let lifted : Kernel (ℝ≥0∞ × X) Y := K.comap Prod.snd measurable_snd
  letI : IsSFiniteKernel lifted := by dsimp only [lifted]; infer_instance
  have hBody : Measurable (fun point : (ℝ≥0∞ × X) × Y =>
      W (point.1.1, point.2)) :=
    hW.comp (measurable_fst.fst.prodMk measurable_snd)
  simpa only [lifted, Kernel.comap_apply] using
    (hBody.lintegral_kernel_prod_right' (κ := lifted))

/-- Move exactly the existing selected densities into the observed scalar.
The scalar is arbitrary ENNReal: measurable fibers permit the const-mul
identity even at infinity, with no finite-mass or nonzero premise. -/
theorem fluxTracePairing_eq_unweightedTracePairing
    (mask : Mask spine) (d : ℕ) (epsilon : ℝ) :
    ∀ (full : data.IsFull) (choices : Choices mask) (theta : Angles mask d)
      (W : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞),
      Measurable W →
      fluxTracePairing mask choices full d epsilon theta W =
        unweightedTracePairing mask choices full d epsilon theta
          (fun obs => obs.1 * W obs) := by
  induction mask with
  | leaf data wf =>
      intro full choices theta W hW
      change (∫⁻ state, W (1, state) ∂actualSource data wf d epsilon) =
        ∫⁻ state, 1 * W (1, state) ∂actualSource data wf d epsilon
      simp only [one_mul]
  | @normalKeep source target deletion shape free rest next ih =>
      intro full choices theta W hW
      let A := generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true
      let freeFull := generalCutOutput_free_isFull source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full
      let K := normalStepKernel deletion full shape d epsilon
      let H : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d A.incidence → ℝ≥0∞ :=
        fun obs => ∫⁻ output, W (obs.1, output) ∂K obs.2
      have hH : Measurable H := measurable_step_observation K hW
      change fluxTracePairing next choices freeFull d epsilon theta H =
        unweightedTracePairing next choices freeFull d epsilon theta
          (fun obs => ∫⁻ output, obs.1 * W (obs.1, output) ∂K obs.2)
      rw [ih freeFull choices theta H hH]
      apply unweightedTracePairing_congr
      intro obs
      exact (lintegral_const_mul (μ := K obs.2) obs.1
        (hW.comp (f := fun output => (obs.1, output))
          (measurable_const.prodMk measurable_id))).symm
  | @normalSelect source target deletion shape free rest next ih =>
      intro full choices theta W hW
      let A := generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true
      let freeFull := generalCutOutput_free_isFull source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full
      let H : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d A.incidence → ℝ≥0∞ :=
        fun obs => flux deletion choices.1 obs.2 theta.1 *
          W (flux deletion choices.1 obs.2 theta.1 * obs.1,
            restore deletion choices.1 epsilon obs.2 theta.1)
      have inputMeas : Measurable (fun obs :
          ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d A.incidence =>
          (obs.2, theta.1)) := measurable_snd.prodMk measurable_const
      have hFlux := (measurable_flux deletion choices.1).comp
        (f := fun obs :
          ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d A.incidence =>
          (obs.2, theta.1)) inputMeas
      have hRestore := (measurable_restore deletion choices.1 epsilon).comp
        (f := fun obs :
          ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d A.incidence =>
          (obs.2, theta.1)) inputMeas
      have hH : Measurable H :=
        hFlux.mul (hW.comp ((hFlux.mul measurable_fst).prodMk hRestore))
      change fluxTracePairing next choices.2 freeFull d epsilon theta.2 H =
        unweightedTracePairing next choices.2 freeFull d epsilon theta.2
          (fun obs => (flux deletion choices.1 obs.2 theta.1 * obs.1) *
            W (flux deletion choices.1 obs.2 theta.1 * obs.1,
              restore deletion choices.1 epsilon obs.2 theta.1))
      rw [ih freeFull choices.2 theta.2 H hH]
      apply unweightedTracePairing_congr
      intro obs
      dsimp only [H]
      exact (mul_left_comm obs.1 (flux deletion choices.1 obs.2 theta.1) _).trans
        (mul_assoc _ _ _).symm
  | @sameSideTwo source target deletion shape sameSide free rest next ih =>
      intro full choices theta W hW
      let A := generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true
      let freeFull := generalCutOutput_free_isFull source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full
      let K := sameSideStepKernel deletion full shape sameSide d epsilon
      let H : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d A.incidence → ℝ≥0∞ :=
        fun obs => ∫⁻ output, W (obs.1, output) ∂K obs.2
      have hH : Measurable H := measurable_step_observation K hW
      change fluxTracePairing next choices freeFull d epsilon theta H =
        unweightedTracePairing next choices freeFull d epsilon theta
          (fun obs => ∫⁻ output, obs.1 * W (obs.1, output) ∂K obs.2)
      rw [ih freeFull choices theta H hH]
      apply unweightedTracePairing_congr
      intro obs
      exact (lintegral_const_mul (μ := K obs.2) obs.1
        (hW.comp (f := fun output => (obs.1, output))
          (measurable_const.prodMk measurable_id))).symm
  | @mixedTwo source target deletion shape upper lower upperSide lowerSide upperFixed lowerFixed
      free rest next ih =>
      intro full choices theta W hW
      let A := generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true
      let freeFull := generalCutOutput_free_isFull source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full
      let K := mixedStepKernel deletion full shape upper lower upperSide lowerSide
        upperFixed lowerFixed d epsilon
      let H : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d A.incidence → ℝ≥0∞ :=
        fun obs => ∫⁻ output, W (obs.1, output) ∂K obs.2
      have hH : Measurable H := measurable_step_observation K hW
      change fluxTracePairing next choices freeFull d epsilon theta H =
        unweightedTracePairing next choices freeFull d epsilon theta
          (fun obs => ∫⁻ output, obs.1 * W (obs.1, output) ∂K obs.2)
      rw [ih freeFull choices theta H hH]
      apply unweightedTracePairing_congr
      intro obs
      exact (lintegral_const_mul (μ := K obs.2) obs.1
        (hW.comp (f := fun output => (obs.1, output))
          (measurable_const.prodMk measurable_id))).symm

theorem angularFluxTracePairing_eq_angularUnweightedTracePairing
    (mask : Mask spine) (choices : Choices mask) (full : data.IsFull)
    (d : ℕ) (epsilon : ℝ)
    (W : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (hW : Measurable W) :
    angularFluxTracePairing mask choices full d epsilon W =
      angularUnweightedTracePairing mask choices full d epsilon (fun obs => obs.1 * W obs) := by
  exact lintegral_congr (fun theta =>
    fluxTracePairing_eq_unweightedTracePairing mask d epsilon full choices theta W hW)

/-- A bound on the OWN actual source removes precisely the selected
density product, with the SAME choices made before all analytic inputs.
The complete test and all kept operators remain; no extra source flux,
nonzero product, matching hypothesis or unweighted AE transfer is used. -/
theorem exists_angular_majorant_of_source_flux_bound
    (mask : Mask spine) (full : data.IsFull)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    ∃ (choices : Choices mask) (orientations : Orientations mask),
      IncomingWitness mask choices orientations ∧ ∀ (d : ℕ), 0 < d →
      ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ (P H : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞),
      Measurable P → Measurable H →
      (∀ᵐ state ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon,
        selectedFlux mask d epsilon state * P state ≤ H state) →
      (∫⁻ state, P state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) ≤
        ENNReal.ofReal (epsilon ^ (d - 1)) ^ selectedCount mask *
          angularUnweightedTracePairing mask choices full d epsilon (fun obs => H obs.2) := by
  obtain ⟨choices, orientations, incoming, law⟩ :=
    exists_lintegral_original_eq_flux_observation mask full schedule presentations
  refine ⟨choices, orientations, incoming, ?_⟩
  intro d hd epsilon he P H hP hH bound
  let good : Set (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
    {obs | obs.1 * P obs.2 ≤ H obs.2}
  have hgood : MeasurableSet good :=
    measurableSet_le (measurable_fst.mul (hP.comp measurable_snd)) (hH.comp measurable_snd)
  let W : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞ :=
    good.indicator (fun obs => P obs.2)
  have hW : Measurable W := (hP.comp measurable_snd).indicator hgood
  have sourceEqual : (∫⁻ state, P state
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ state, W (selectedFlux mask d epsilon state, state)
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
    apply lintegral_congr_ae
    filter_upwards [bound] with state hs
    dsimp only [W]
    apply Eq.symm
    apply Set.indicator_of_mem
    exact hs
  have domination : ∀ obs, obs.1 * W obs ≤ H obs.2 := by
    intro obs
    dsimp only [W]
    rw [Set.indicator_apply]
    split_ifs with hg
    · exact hg
    · simp only [mul_zero, zero_le]
  calc
    _ = ∫⁻ state, W (selectedFlux mask d epsilon state, state)
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := sourceEqual
    _ = ENNReal.ofReal (epsilon ^ (d - 1)) ^ selectedCount mask *
        angularFluxTracePairing mask choices full d epsilon W := law d hd epsilon he W hW
    _ = ENNReal.ofReal (epsilon ^ (d - 1)) ^ selectedCount mask *
        angularUnweightedTracePairing mask choices full d epsilon (fun obs => obs.1 * W obs) :=
      congrArg (fun value : ℝ≥0∞ =>
        ENNReal.ofReal (epsilon ^ (d - 1)) ^ selectedCount mask * value)
        (angularFluxTracePairing_eq_angularUnweightedTracePairing
          mask choices full d epsilon W hW)
    _ ≤ _ := mul_le_mul' le_rfl (lintegral_mono (fun theta =>
      unweightedTracePairing_mono mask d epsilon full choices theta
        (fun obs => obs.1 * W obs) (fun obs => H obs.2) domination))

end

end Boltzmann.Molecule.ActualSelectedSpineDensityMajorant
