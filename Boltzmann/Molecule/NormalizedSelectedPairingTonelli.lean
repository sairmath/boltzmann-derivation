module

public import Boltzmann.Molecule.ActualSelectedSpineNormalization

/-!
# Independent parameter integration through the SAME normalized O pairing

The normalizedPairing recursion is used literally. Each kept native kernel
still reads its CURRENT free state and copied fixed boundary in the original
order, with its fixed-child epsilon factor. Each selected O node retains its
one actual flux and full-state restoration at the supplied O angle.

Only an independent s-finite parameter measure is moved outside. The proof
does not replace a fixed-angle pairing by an unproved fixed-output kernel,
permute local kernels, or freeze their state dependence. Joint measurability
in the external parameter and all selected O angles is proved by the SAME
recursion, including the complete restored raw-state test.

The finite ofReal leaf/kept factors and selected fluxes suffice for scalar
linearity at arbitrary real epsilon and arbitrary dimension. No positivity,
source identity, AE, finite-integral or unit-mass premise is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ReviewerC845NormalizedPairingTonelli

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualProfileCutTree ActualNativeFreeSpine ActualGeneralFreeFullness
open ActualSelectedFreeSpineAngular ActualSelectedSpineNormalization
open ActualNormalThreeAngularChart
open scoped ENNReal

noncomputable section

private instance sFinite_actualSource (data : MoleculeData) (wf : data.WellFormed)
    (d : ℕ) (epsilon : ℝ) : SFinite (actualSource data wf d epsilon) :=
  (canonicalSchedule wf).sFinite_definition73ScheduledRegularJointMeasure
    (canonicalFamily wf) epsilon

private theorem measurable_weighted_step_parameter
    {X Y Theta : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Theta]
    (c : ℝ≥0∞) (K : Kernel X Y) [IsSFiniteKernel K]
    {H : Theta × Y → ℝ≥0∞} (hH : Measurable H) :
    Measurable (fun input : Theta × X =>
      c * ∫⁻ output, H (input.1, output) ∂K input.2) := by
  let lifted : Kernel (Theta × X) Y := K.comap Prod.snd measurable_snd
  letI : IsSFiniteKernel lifted := by dsimp only [lifted]; infer_instance
  have hBody : Measurable (fun point : (Theta × X) × Y => H (point.1.1, point.2)) :=
    hH.comp (measurable_fst.fst.prodMk measurable_snd)
  have hIntegral : Measurable (fun input : Theta × X =>
      ∫⁻ output, H (input.1, output) ∂K input.2) := by
    simpa only [lifted, Kernel.comap_apply] using
      (hBody.lintegral_kernel_prod_right' (κ := lifted))
  exact measurable_const.mul hIntegral

private theorem weighted_step_lintegral
    {X Y Theta : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Theta]
    (c : ℝ≥0∞) (hc : c ≠ ∞) (K : Kernel X Y) [IsSFiniteKernel K]
    (nu : Measure Theta) [SFinite nu]
    {H : Theta × Y → ℝ≥0∞} (hH : Measurable H) (state : X) :
    c * (∫⁻ output, ∫⁻ theta, H (theta, output) ∂nu ∂K state) =
      ∫⁻ theta, c * ∫⁻ output, H (theta, output) ∂K state ∂nu := by
  rw [lintegral_lintegral_swap (f := fun output theta => H (theta, output))
    (hH.comp measurable_swap).aemeasurable]
  exact (lintegral_const_mul' c _ hc).symm

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
  {spine : FreeSpine tree}

/-- Joint measurability retains BOTH the external parameter and selected
O angles. Kept kernels still see the full CURRENT raw state; the selected
node's restoration and single flux remain in the same continuation. -/
theorem measurable_normalizedPairing_parameter (mask : Mask spine) (d : ℕ) (epsilon : ℝ) :
    ∀ (full : data.IsFull) (choices : Choices mask)
      {Theta : Type*} [MeasurableSpace Theta]
      {H : Theta × Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞},
      Measurable H →
      Measurable (fun input : Theta × Angles mask d =>
        normalizedPairing mask choices full d epsilon input.2
          (fun state => H (input.1, state))) := by
  induction mask with
  | @leaf data wf =>
      intro full choices Theta _ H hH
      exact measurable_const.mul
        ((hH.lintegral_prod_right' (ν := actualSource data wf d epsilon)).comp measurable_fst)
  | normalKeep deletion shape free rest next ih =>
      intro full choices Theta _ H hH
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices
        (measurable_weighted_step_parameter _ (normalStepKernel deletion full shape d epsilon) hH)
  | @normalSelect source target deletion shape free rest next ih =>
      intro full choices Theta _ H hH
      let A := generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true
      let freeFull := generalCutOutput_free_isFull source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full
      let body : (Theta × AngularVariables d) ×
          Definition73AllEdgeRealAssociatedVariables d A.incidence → ℝ≥0∞ :=
        fun point => flux deletion choices.1 point.2 point.1.2 *
          H (point.1.1, restore deletion choices.1 epsilon point.2 point.1.2)
      have inputMeas : Measurable (fun point : (Theta × AngularVariables d) ×
          Definition73AllEdgeRealAssociatedVariables d A.incidence =>
          (point.2, point.1.2)) := measurable_snd.prodMk measurable_fst.snd
      have hRead := (measurable_restore deletion choices.1 epsilon).comp
        (f := fun point : (Theta × AngularVariables d) ×
          Definition73AllEdgeRealAssociatedVariables d A.incidence =>
          (point.2, point.1.2)) inputMeas
      have hFlux := (measurable_flux deletion choices.1).comp
        (f := fun point : (Theta × AngularVariables d) ×
          Definition73AllEdgeRealAssociatedVariables d A.incidence =>
          (point.2, point.1.2)) inputMeas
      have hBody : Measurable body :=
        hFlux.mul (hH.comp (measurable_fst.fst.prodMk hRead))
      have tailMeas := ih freeFull choices.2 hBody
      exact tailMeas.comp
        (f := fun input : Theta × (AngularVariables d × Angles next d) =>
          ((input.1, input.2.1), input.2.2))
        ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  | sameSideTwo deletion shape sameSide free rest next ih =>
      intro full choices Theta _ H hH
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices
        (measurable_weighted_step_parameter _
          (sameSideStepKernel deletion full shape sameSide d epsilon) hH)
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed
      free rest next ih =>
      intro full choices Theta _ H hH
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices
        (measurable_weighted_step_parameter _
          (mixedStepKernel deletion full shape upper lower upperSide lowerSide
            upperFixed lowerFixed d epsilon) hH)

/-- At any supplied selected-O angles, move ONLY an independent s-finite
parameter integral outside the existing normalizedPairing. Every kept
kernel, actual copied boundary, epsilon factor and full-state test is kept
at its original recursive position. Infinite integral values are allowed. -/
theorem normalizedPairing_lintegral (mask : Mask spine) (d : ℕ) (epsilon : ℝ) :
    ∀ (full : data.IsFull) (choices : Choices mask) (thetaO : Angles mask d)
      {Theta : Type*} [MeasurableSpace Theta] (nu : Measure Theta) [SFinite nu]
      {H : Theta × Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞},
      Measurable H →
      normalizedPairing mask choices full d epsilon thetaO
          (fun state => ∫⁻ thetaC, H (thetaC, state) ∂nu) =
        ∫⁻ thetaC, normalizedPairing mask choices full d epsilon thetaO
          (fun state => H (thetaC, state)) ∂nu := by
  induction mask with
  | @leaf data wf =>
      intro full choices thetaO Theta _ nu _ H hH
      dsimp only [normalizedPairing]
      rw [lintegral_lintegral_swap (f := fun output theta => H (theta, output))
        (hH.comp measurable_swap).aemeasurable]
      exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  | normalKeep deletion shape free rest next ih =>
      intro full choices thetaO Theta _ nu _ H hH
      dsimp only [normalizedPairing]
      simp_rw [weighted_step_lintegral _ ENNReal.ofReal_ne_top
        (normalStepKernel deletion full shape d epsilon) nu hH]
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices thetaO nu
        (measurable_weighted_step_parameter _ (normalStepKernel deletion full shape d epsilon) hH)
  | @normalSelect source target deletion shape free rest next ih =>
      intro full choices thetaO Theta _ nu _ H hH
      dsimp only [normalizedPairing]
      let A := generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true
      let body : Theta × Definition73AllEdgeRealAssociatedVariables d A.incidence → ℝ≥0∞ :=
        fun point => flux deletion choices.1 point.2 thetaO.1 *
          H (point.1, restore deletion choices.1 epsilon point.2 thetaO.1)
      have inputMeas : Measurable (fun point : Theta ×
          Definition73AllEdgeRealAssociatedVariables d A.incidence =>
          (point.2, thetaO.1)) := measurable_snd.prodMk measurable_const
      have hRead := (measurable_restore deletion choices.1 epsilon).comp
        (f := fun point : Theta × Definition73AllEdgeRealAssociatedVariables d A.incidence =>
          (point.2, thetaO.1)) inputMeas
      have hFlux := (measurable_flux deletion choices.1).comp
        (f := fun point : Theta × Definition73AllEdgeRealAssociatedVariables d A.incidence =>
          (point.2, thetaO.1)) inputMeas
      have hBody : Measurable body := hFlux.mul (hH.comp (measurable_fst.prodMk hRead))
      have same :
          (fun state : Definition73AllEdgeRealAssociatedVariables d A.incidence =>
            flux deletion choices.1 state thetaO.1 *
              ∫⁻ thetaC, H (thetaC, restore deletion choices.1 epsilon state thetaO.1) ∂nu) =
          (fun state => ∫⁻ thetaC, body (thetaC, state) ∂nu) := by
        funext state
        exact (lintegral_const_mul' (flux deletion choices.1 state thetaO.1) _
          (by exact ENNReal.ofReal_ne_top)).symm
      rw [same]
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices.2 thetaO.2 nu hBody
  | sameSideTwo deletion shape sameSide free rest next ih =>
      intro full choices thetaO Theta _ nu _ H hH
      dsimp only [normalizedPairing]
      simp_rw [weighted_step_lintegral _ ENNReal.ofReal_ne_top
        (sameSideStepKernel deletion full shape sameSide d epsilon) nu hH]
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices thetaO nu
        (measurable_weighted_step_parameter _
          (sameSideStepKernel deletion full shape sameSide d epsilon) hH)
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed
      free rest next ih =>
      intro full choices thetaO Theta _ nu _ H hH
      dsimp only [normalizedPairing]
      simp_rw [weighted_step_lintegral _ ENNReal.ofReal_ne_top
        (mixedStepKernel deletion full shape upper lower upperSide lowerSide
          upperFixed lowerFixed d epsilon) nu hH]
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices thetaO nu
        (measurable_weighted_step_parameter _
          (mixedStepKernel deletion full shape upper lower upperSide lowerSide
            upperFixed lowerFixed d epsilon) hH)

end

end Boltzmann.Molecule.ReviewerC845NormalizedPairingTonelli
