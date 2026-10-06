module

public import Boltzmann.Estimates.BlueprintActualCoveredNativeLayerRecursion
public import Boltzmann.Estimates.Section14InputGaussianEnvelope
public import Boltzmann.Estimates.Section92OriginalBottomDensityAE
public import Boltzmann.Estimates.Prop97QualifiedInterface
public import Boltzmann.Kinetic.FreeTransport

/-!
# The same Covered factors in the original PLUS source

The strict previous-layer estimate gives a pointwise Gaussian for the
literal Covered factor and the SAME solution's ordinary Bol bound. Every
original bottom end reads its actual earlier grid layer. The existing
original-bottom pushforward then transports the proved Covered AE equality
through the real PLUS free-transport shift, before any cut or fixed fiber.
Original support masks and every other original multiplier may stay inside
this same source integral. This does not select a new solution or kernel.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualCoveredOriginalPlusAmplitude

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Boltzmann.Kinetic BlueprintActualCoveredNativeLayerRecursion
open Boltzmann.Main.Section14ActualCompletePointwiseCoveredNativeRecursion
open Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualMeasurableLayerApproximation
open scoped ENNReal BigOperators

noncomputable section

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)

/-- This is the literal Covered factor, using a strictly earlier bound and
the ordinary Bol property of the SAME named solution. The latter must be
supplied by that solution's existing representative producer. -/
theorem covered_earlier_layer_abs_gaussian
    (beta : ℝ) (betaPositive : 0 < beta) (q : TimeDependentDensity d)
    (ell : ℕ) (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (k : ℕ) (earlier : k < ell) (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (standing : BolNormBounded beta (q (BlueprintNativeLayerRecursion.nativeGridTime p k)) Bq)
    (phase : PhasePoint d) :
    |(actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite k).1 phase| ≤
      (Bq + 1) * Real.exp (-(2 * beta / 5) * ‖phase.2‖ ^ 2) := by
  let g := (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite k).1
  let error := fun z => g z - (q (BlueprintNativeLayerRecursion.nativeGridTime p k) z).toReal
  have inRange : k ≤ p.L := earlier.le.trans before.ell_le
  have errorBound : bolNormReal (layerBeta p.L beta k) error ≤ 1 := by
    have power : p.epsilon ^ layerTheta p.L d k ≤ 1 :=
      Real.rpow_le_one p.epsilon_positive.le p.epsilon_lt_one.le (layerTheta_pos inRange d).le
    exact (before.bound k earlier).trans (by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal power)
  have errorFinite : bolNormReal (layerBeta p.L beta k) error ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) errorBound
  have errorCoefficient : (bolNormReal (layerBeta p.L beta k) error).toReal ≤ 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (by simp) errorBound
  have weight := layerBeta_anti (L := p.L) inRange betaPositive.le
  rw [layerBeta_last] at weight
  have weightLower : 2 * beta / 5 ≤ layerBeta p.L beta k := by linarith
  have errorEnvelope := section14_input_abs_gaussian (layerBeta p.L beta k) error
    errorFinite phase
  have errorGaussian : |error phase| ≤ Real.exp (-(2 * beta / 5) * ‖phase.2‖ ^ 2) := by
    calc
      _ ≤ (bolNormReal (layerBeta p.L beta k) error).toReal *
          Real.exp (-layerBeta p.L beta k * ‖phase.2‖ ^ 2) := errorEnvelope
      _ ≤ 1 * Real.exp (-(2 * beta / 5) * ‖phase.2‖ ^ 2) := by
        apply mul_le_mul errorCoefficient
        · apply Real.exp_le_exp.mpr
          nlinarith [sq_nonneg ‖phase.2‖]
        · positivity
        · exact zero_le_one
      _ = _ := one_mul _
  have realSolutionBound :
      bolNormReal beta (fun z => (q (BlueprintNativeLayerRecursion.nativeGridTime p k) z).toReal) ≤
        ENNReal.ofReal Bq := by
    apply le_trans _ standing
    unfold bolNormReal
    apply bolNorm_mono
    intro z
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  have realSolutionFinite := ne_top_of_le_ne_top ENNReal.ofReal_ne_top realSolutionBound
  have solutionCoefficient :
      (bolNormReal beta (fun z => (q (BlueprintNativeLayerRecursion.nativeGridTime p k) z).toReal)).toReal ≤
        Bq := by
    simpa only [ENNReal.toReal_ofReal BqNonnegative] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top realSolutionBound
  have solutionEnvelope := section14_input_abs_gaussian beta
    (fun z => (q (BlueprintNativeLayerRecursion.nativeGridTime p k) z).toReal)
    realSolutionFinite phase
  have solutionGaussian : |(q (BlueprintNativeLayerRecursion.nativeGridTime p k) phase).toReal| ≤
      Bq * Real.exp (-(2 * beta / 5) * ‖phase.2‖ ^ 2) := by
    apply solutionEnvelope.trans
    apply mul_le_mul solutionCoefficient
    · apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg ‖phase.2‖]
    · positivity
    · exact BqNonnegative
  have decompose : g phase = error phase +
      (q (BlueprintNativeLayerRecursion.nativeGridTime p k) phase).toReal := by
    dsimp only [error]
    ring
  change |g phase| ≤ _
  rw [decompose]
  calc
    _ ≤ |error phase| + |(q (BlueprintNativeLayerRecursion.nativeGridTime p k) phase).toReal| :=
      abs_add_le _ _
    _ ≤ Real.exp (-(2 * beta / 5) * ‖phase.2‖ ^ 2) +
        Bq * Real.exp (-(2 * beta / 5) * ‖phase.2‖ ^ 2) := add_le_add errorGaussian solutionGaussian
    _ = _ := by ring

private theorem original_bottom_earlier
    (data : MoleculeData) (lowest : 1 ≤ data.layers.bounds.ellLo)
    (ell : ℕ) (highest : data.layers.bounds.ellHi ≤ ell) (bottom : data.incidence.BottomEnd) :
    (data.layers.startLayerOfBottomEnd bottom).1 - 1 < ell := by
  have positive : 1 ≤ (data.layers.startLayerOfBottomEnd bottom).1 :=
    lowest.trans (AtomLayer.lower_le _)
  have bounded : (data.layers.startLayerOfBottomEnd bottom).1 ≤ ell :=
    (AtomLayer.le_upper _).trans highest
  omega

/-- The actual finite bottom product keeps its ORIGINAL line count and
energy. The SAME solution's standing bound controls the coefficient; all
strict previous-layer estimates are supplied by Before, not by a desired
bound on this product. Empty products are included. -/
theorem original_bottom_covered_product_gaussian
    (beta : ℝ) (betaPositive : 0 < beta) (q : TimeDependentDensity d)
    (ell : ℕ) (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (standing : ∀ k, k < ell →
      BolNormBounded beta (q (BlueprintNativeLayerRecursion.nativeGridTime p k)) Bq)
    (data : MoleculeData) (wf : data.WellFormed)
    (lowest : 1 ≤ data.layers.bounds.ellLo) (highest : data.layers.bounds.ellHi ≤ ell)
    (bottom : Definition73BottomEndPhaseConfiguration d data.incidence) :
    (∏ edge : data.incidence.BottomEnd,
      |(actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite
        ((data.layers.startLayerOfBottomEnd edge).1 - 1)).1
        (freeTransport (definition73BottomEndStartTime lowest p.tau edge) (bottom edge))|) ≤
      (Bq + 1) ^ data.incidence.lineCount *
        Real.exp (-(2 * beta / 5) * ∑ edge : data.incidence.BottomEnd, ‖(bottom edge).2‖ ^ 2) := by
  have product :
      (∏ edge : data.incidence.BottomEnd,
        |(actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite
          ((data.layers.startLayerOfBottomEnd edge).1 - 1)).1
          (freeTransport (definition73BottomEndStartTime lowest p.tau edge) (bottom edge))|) ≤
        ∏ edge : data.incidence.BottomEnd,
          ((Bq + 1) * Real.exp (-(2 * beta / 5) * ‖(bottom edge).2‖ ^ 2)) := by
    apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
    intro edge _
    have earlier := original_bottom_earlier data lowest ell highest edge
    exact covered_earlier_layer_abs_gaussian p hd two f0 finite beta betaPositive q ell before
      _ earlier Bq BqNonnegative (standing _ earlier) _
  have bottomCard : Fintype.card data.incidence.BottomEnd = data.incidence.lineCount := by
    calc
      _ = Fintype.card data.incidence.Line :=
        Fintype.card_congr wf.lineEndWellFormed.lineEquivBottomEnd.symm
      _ = _ := Identity.card
  apply product.trans_eq
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, bottomCard,
    ← Real.exp_sum, ← Finset.mul_sum]

/-- Every ORIGINAL bottom end supplies its actual shifted Covered AE
readback from a strictly earlier layer. This is phase-volume transport,
not an AE claim on any copied or fixed fiber. -/
theorem original_bottom_shifted_covered_ae
    (beta : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (data : MoleculeData) (lowest : 1 ≤ data.layers.bounds.ellLo)
    (highest : data.layers.bounds.ellHi ≤ ell) (bottom : data.incidence.BottomEnd) :
    (fun phase : PhasePoint d =>
      |actualMeasurableLayerApproximation p hd two f0 finite
        (definition73BottomEndStartTime lowest p.tau bottom)
        (freeTransport (definition73BottomEndStartTime lowest p.tau bottom) phase)|) =ᵐ[volume]
      fun phase =>
        |(actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite
          ((data.layers.startLayerOfBottomEnd bottom).1 - 1)).1
          (freeTransport (definition73BottomEndStartTime lowest p.tau bottom) phase)| := by
  have earlier := original_bottom_earlier data lowest ell highest bottom
  have agree := (before.actualAE ((data.layers.startLayerOfBottomEnd bottom).1 - 1) earlier).symm
  have transported := (measurePreserving_freeTransport
    (d := d) (definition73BottomEndStartTime lowest p.tau bottom)).quasiMeasurePreserving.ae agree
  exact transported.mono fun _ equal => congrArg abs equal

/-- The whole ORIGINAL scheduled source integral keeps every common
multiplier, including its original support, cells, links, physical clocks
and single gain, while its actual bottom factors become the SAME Covered
ones. No equality or desired bound is assumed on a cut fiber. -/
theorem original_bottom_lintegral_eq_covered
    (beta : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (data : MoleculeData) (wf : data.WellFormed)
    (lowest : 1 ≤ data.layers.bounds.ellLo) (highest : data.layers.bounds.ellHi ≤ ell)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (multiplier : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) :
    (∫⁻ state, multiplier state * ENNReal.ofReal
      (∏ bottom : data.incidence.BottomEnd,
        |actualMeasurableLayerApproximation p hd two f0 finite
          (definition73BottomEndStartTime lowest p.tau bottom)
          (freeTransport (definition73BottomEndStartTime lowest p.tau bottom) (state.1 bottom.val))|)
      ∂schedule.definition73ScheduledRegularJointMeasure presentations p.epsilon) =
      ∫⁻ state, multiplier state * ENNReal.ofReal
        (∏ bottom : data.incidence.BottomEnd,
          |(actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite
            ((data.layers.startLayerOfBottomEnd bottom).1 - 1)).1
            (freeTransport (definition73BottomEndStartTime lowest p.tau bottom) (state.1 bottom.val))|)
        ∂schedule.definition73ScheduledRegularJointMeasure presentations p.epsilon := by
  exact Section92OriginalBottomDensityAE.lintegral_original_bottom_density_congr schedule
    wf.linePathWellFormed presentations p.epsilon _ _
    (original_bottom_shifted_covered_ae p hd two f0 finite beta q ell before data lowest highest)
    multiplier

/-- The ORIGINAL qualified support mask is source-AE identity for the
ORIGINAL PLUS input. It can therefore remain in the common multiplier
when the bottom factors are replaced. Native factors' additional nonzero
points do not change the support used by the original classification. -/
theorem original_plus_support_mask_ae
    {source : InitialGainMolecule} {family : HardSphere.Proposition97Qualified.Family}
    {epsilon : ℝ}
    (input : HardSphere.Proposition97Qualified.QualifiedSourceInput source family d epsilon)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization) :
    (fun raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence =>
      ENNReal.ofReal (input.originalPlusQ
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm raw))) =ᵐ[
          schedule.definition73ScheduledRegularJointMeasure input.presentations epsilon]
      ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm ⁻¹'
        input.support).indicator
        (fun raw => ENNReal.ofReal (input.originalPlusQ
          ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm raw))) := by
  filter_upwards [schedule.ae_definition73ScheduledRegularJointMeasure_contact
    (d := d) source.molecule.wellFormed.linePathWellFormed input.presentations epsilon]
    with raw contact
  by_cases zero : input.originalPlusQ
      ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm raw) = 0
  · by_cases member : raw ∈
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm ⁻¹'
          input.support
    · rw [Set.indicator_of_mem member]
    · rw [Set.indicator_of_notMem member, zero, ENNReal.ofReal_zero]
  · have member : raw ∈
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm ⁻¹'
          input.support := by
      refine ⟨zero, ?_⟩
      rw [(definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).apply_symm_apply]
      exact contact
    rw [Set.indicator_of_mem member]

end

end Boltzmann.Estimates.Section92ActualCoveredOriginalPlusAmplitude
