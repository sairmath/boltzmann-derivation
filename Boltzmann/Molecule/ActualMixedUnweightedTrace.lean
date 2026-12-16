module

public import Boltzmann.Molecule.ActualMixedFluxObservation

/-!
# Selected-weight insertion into the unchanged mixed retained word

Only the independent selected angles are external parameters. The genuine
kept C/O kernels, their current input states, and every leaf/fixed-child
epsilon factor keep their original positions. A selected step restores the
same state and records its angular flux in the scalar observable, but does
not multiply the unweighted trace by a selected density.

Finite recursion puts the entire selected scalar back into the observable
and recovers normalizedFluxTracePairing exactly. Scalar transport uses the
measurable ENNReal lintegral law, including zero and infinity. No division,
unweighted free-reader identity, physical original-flux identification,
chronological reordering or arbitrary-cut-tree coverage is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMixedUnweightedTrace

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualProfileCutTree ActualNativeFreeSpine ActualGeneralFreeFullness
open ActualMixedSelectedSpine ActualMixedFluxObservation
open ActualNormalThreeAngularChart
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- The SAME native retained word with selected angular scalar recorded
only in the observable. All leaf/kept normalizations and current-boundary
kernels remain literal; no selected multiplicative density appears here. -/
def normalizedUnweightedTracePairing {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (selection : Selection tree)
    (choices : Choices selection) (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    (theta : Angles selection d)
    (W : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) :
    ℝ≥0∞ :=
  match selection with
  | .leaf data wf =>
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        ∫⁻ state, W (1, state) ∂actualSource data wf d epsilon
  | .normalKeep deletion shape _free next =>
      normalizedUnweightedTracePairing next choices
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) d epsilon theta
        (fun obs => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) false).incidence epsilon) *
          ∫⁻ output, W (obs.1, output) ∂normalStepKernel deletion full shape d epsilon obs.2)
  | .normalSelect deletion _shape _free next =>
      normalizedUnweightedTracePairing next choices.2
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) d epsilon theta.2
        (fun obs => W (flux deletion choices.1 obs.2 theta.1 * obs.1,
          restore deletion choices.1 epsilon obs.2 theta.1))
  | .sameSideTwo deletion shape sameSide _free next =>
      normalizedUnweightedTracePairing next choices
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) d epsilon theta
        (fun obs => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) false).incidence epsilon) *
          ∫⁻ output, W (obs.1, output)
            ∂sameSideStepKernel deletion full shape sameSide d epsilon obs.2)
  | .mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed _free next =>
      normalizedUnweightedTracePairing next choices
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) d epsilon theta
        (fun obs => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) false).incidence epsilon) *
          ∫⁻ output, W (obs.1, output) ∂mixedStepKernel deletion full shape upper lower
            upperSide lowerSide upperFixed lowerFixed d epsilon obs.2)
  | .collisionKeep path site kind shape _free next =>
      normalizedUnweightedTracePairing next choices.2
        (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full) d epsilon theta
        (fun obs => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData _ path (Finset.univ.erase site) false).incidence epsilon) *
          ∫⁻ output, W (obs.1, output)
            ∂ActualNormalCRecoveredStep.stepKernel _ path site full kind shape choices.1
              d epsilon obs.2)
  | .collisionSelect path site kind shape _free next =>
      normalizedUnweightedTracePairing next choices.2
        (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full) d epsilon theta.2
        (fun obs => W
          (ActualNormalCStepAngular.flux _ path site full kind shape choices.1
              obs.2 theta.1 * obs.1,
            ActualNormalCStepAngular.restore _ path site full kind shape choices.1
              epsilon obs.2 theta.1))

private theorem measurable_kept_test
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : ℝ≥0∞) (K : Kernel X Y) [IsSFiniteKernel K]
    {W : ℝ≥0∞ × Y → ℝ≥0∞} (hW : Measurable W) :
    Measurable (fun obs : ℝ≥0∞ × X =>
      c * ∫⁻ output, W (obs.1, output) ∂K obs.2) := by
  let lifted : Kernel (ℝ≥0∞ × X) Y := K.comap Prod.snd measurable_snd
  letI : IsSFiniteKernel lifted := by dsimp only [lifted]; infer_instance
  have body : Measurable (fun point : (ℝ≥0∞ × X) × Y => W (point.1.1, point.2)) :=
    hW.comp (measurable_fst.fst.prodMk measurable_snd)
  have integral : Measurable (fun obs : ℝ≥0∞ × X =>
      ∫⁻ output, W (obs.1, output) ∂K obs.2) := by
    simpa only [lifted, Kernel.comap_apply] using
      (body.lintegral_kernel_prod_right' (κ := lifted))
  exact measurable_const.mul integral

private theorem kept_insert
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {L R : (ℝ≥0∞ × X → ℝ≥0∞) → ℝ≥0∞}
    (law : ∀ U, Measurable U → L U = R (fun obs => obs.1 * U obs))
    (c : ℝ≥0∞) (K : Kernel X Y) [IsSFiniteKernel K]
    {W : ℝ≥0∞ × Y → ℝ≥0∞} (hW : Measurable W) :
    L (fun obs => c * ∫⁻ output, W (obs.1, output) ∂K obs.2) =
      R (fun obs => c * ∫⁻ output, obs.1 * W (obs.1, output) ∂K obs.2) := by
  rw [law _ (measurable_kept_test c K hW)]
  apply congrArg R
  funext obs
  have measurableSlice : Measurable (fun output : Y => W (obs.1, output)) :=
    hW.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_const_mul obs.1 measurableSlice]
  exact mul_left_comm obs.1 c _

private theorem selected_insert
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {L R : (ℝ≥0∞ × X → ℝ≥0∞) → ℝ≥0∞}
    (law : ∀ U, Measurable U → L U = R (fun obs => obs.1 * U obs))
    {f : X → ℝ≥0∞} {r : X → Y} (hf : Measurable f) (hr : Measurable r)
    {W : ℝ≥0∞ × Y → ℝ≥0∞} (hW : Measurable W) :
    L (fun obs => f obs.2 * W (f obs.2 * obs.1, r obs.2)) =
      R (fun obs => (f obs.2 * obs.1) * W (f obs.2 * obs.1, r obs.2)) := by
  have hFlux := hf.comp (measurable_snd : Measurable (Prod.snd : ℝ≥0∞ × X → X))
  have body : Measurable (fun obs : ℝ≥0∞ × X =>
      f obs.2 * W (f obs.2 * obs.1, r obs.2)) :=
    hFlux.mul (hW.comp ((hFlux.mul measurable_fst).prodMk (hr.comp measurable_snd)))
  rw [law _ body]
  apply congrArg R
  funext obs
  simp only [mul_assoc, mul_left_comm]

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}

/-- Insert the accumulated selected scalar into the observable of the SAME
unweighted retained word. This holds at every fixed angular tuple, without
any source/support/regular-contact premise or finite-observable condition. -/
theorem normalizedFluxTracePairing_eq_unweighted_insert
    (selection : Selection tree) (d : ℕ) (epsilon : ℝ) :
    ∀ (full : data.IsFull) (choices : Choices selection) (theta : Angles selection d)
      (W : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞),
      Measurable W →
      normalizedFluxTracePairing selection choices full d epsilon theta W =
        normalizedUnweightedTracePairing selection choices full d epsilon theta
          (fun obs => obs.1 * W obs) := by
  induction selection with
  | leaf data wf =>
      intro full choices theta W _hW
      simp only [normalizedFluxTracePairing, normalizedUnweightedTracePairing, one_mul]
  | normalKeep deletion shape free next ih =>
      intro full choices theta W hW
      exact kept_insert (ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices theta)
        _ (normalStepKernel deletion full shape d epsilon) hW
  | normalSelect deletion shape free next ih =>
      intro full choices theta W hW
      exact selected_insert (ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices.2 theta.2)
        ((measurable_flux deletion choices.1).comp (measurable_id.prodMk measurable_const))
        ((measurable_restore deletion choices.1 epsilon).comp
          (measurable_id.prodMk measurable_const)) hW
  | sameSideTwo deletion shape sameSide free next ih =>
      intro full choices theta W hW
      exact kept_insert (ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices theta)
        _ (sameSideStepKernel deletion full shape sameSide d epsilon) hW
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed free next ih =>
      intro full choices theta W hW
      exact kept_insert (ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices theta)
        _ (mixedStepKernel deletion full shape upper lower upperSide lowerSide
          upperFixed lowerFixed d epsilon) hW
  | collisionKeep path site kind shape free next ih =>
      intro full choices theta W hW
      exact kept_insert (ih (generalCutOutput_free_isFull _ path
        (Finset.univ.erase site) full) choices.2 theta)
        _ (ActualNormalCRecoveredStep.stepKernel _ path site full kind shape choices.1
          d epsilon) hW
  | collisionSelect path site kind shape free next ih =>
      intro full choices theta W hW
      exact selected_insert (ih (generalCutOutput_free_isFull _ path
        (Finset.univ.erase site) full) choices.2 theta.2)
        ((ActualNormalCStepAngular.measurable_flux _ path site full kind shape choices.1).comp
          (measurable_id.prodMk measurable_const))
        ((ActualNormalCStepAngular.measurable_restore _ path site full kind shape choices.1
          epsilon).comp (measurable_id.prodMk measurable_const)) hW

/-- Parameter/angular measurability of the inserted-weight expression is
inherited from the established normalized trace, not from any deweighting
or change of an angular null set. -/
theorem measurable_unweighted_insert_parameter
    (selection : Selection tree) (d : ℕ) (epsilon : ℝ)
    (full : data.IsFull) (choices : Choices selection)
    {Theta : Type*} [MeasurableSpace Theta]
    {H : Theta × (ℝ≥0∞ ×
      Definition73AllEdgeRealAssociatedVariables d data.incidence) → ℝ≥0∞}
    (hH : Measurable H) :
    Measurable (fun input : Theta × Angles selection d =>
      normalizedUnweightedTracePairing selection choices full d epsilon input.2
        (fun obs => obs.1 * H (input.1, obs))) := by
  have same : (fun input : Theta × Angles selection d =>
      normalizedUnweightedTracePairing selection choices full d epsilon input.2
        (fun obs => obs.1 * H (input.1, obs))) =
      (fun input : Theta × Angles selection d =>
        normalizedFluxTracePairing selection choices full d epsilon input.2
          (fun obs => H (input.1, obs))) := by
    funext input
    exact (normalizedFluxTracePairing_eq_unweighted_insert selection d epsilon full choices
      input.2 (fun obs => H (input.1, obs))
      (hH.comp (measurable_const.prodMk measurable_id))).symm
  rw [same]
  exact measurable_normalizedFluxTracePairing_parameter selection d epsilon full choices hH

/-- The existing complete-Q pairing is the SAME unweighted retained word
applied to accumulated angular scalar times Q. The scalar is not identified
with physical original selectedFlux under an unweighted source law here. -/
theorem normalizedUnweightedTracePairing_weighted_wholeQ
    (selection : Selection tree) (d : ℕ) (epsilon : ℝ)
    (full : data.IsFull) (choices : Choices selection) (theta : Angles selection d)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (hQ : Measurable Q) :
    normalizedUnweightedTracePairing selection choices full d epsilon theta
      (fun obs => obs.1 * Q obs.2) = normalizedPairing selection choices full d epsilon theta Q :=
  (normalizedFluxTracePairing_eq_unweighted_insert selection d epsilon full choices theta
    (fun obs => Q obs.2) (hQ.comp measurable_snd)).symm.trans
      (normalizedFluxTracePairing_wholeQ selection d epsilon full choices theta Q)

end

end Boltzmann.Molecule.ActualMixedUnweightedTrace
