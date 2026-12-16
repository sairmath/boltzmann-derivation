module

public import Boltzmann.Estimates.Section14ActualSeriesSmallTime
public import Boltzmann.Estimates.PointwiseCandidateDuhamel
public import Boltzmann.Kinetic.IntervalClassicalTimeShift
public import Boltzmann.Kinetic.StandingBound

/-! # Actual Section 14 tree series on a layer of the same solution representative -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Kinetic
open scoped ENNReal
noncomputable section

/-- The interval-joint measurability, spatial continuity and uniform original
Bol norm of ONE prescribed full-horizon representative give the actual tree
series on each paper layer. Its literal left-end slice supplies every input.
The harmless clipped extension is used only to meet the global measurable
interface; equality, the equation and all bounds on the layer are proved
from the SAME density. Consumer: P14.4, then P6.1/Theorem 1. -/
theorem section14ActualTreeSeries_eq_sameRepresentativeLayer
    {d L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
    (largeLayers : beta ≤ 40 * (L : ℝ)) (tau : PositiveLayerWidth) {T : ℝ}
    (timeBudget : (L : ℝ) * (tau.val : ℝ) ≤ T)
    (previous : ℕ) (inRange : previous + 1 ≤ L)
    {initial : NonnegativePhaseDensity d} {density : TimeDependentDensity d}
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial density)
    (joint : Measurable (fun p : {s : ℝ // s ∈ paperSolutionTimeInterval T} × PhasePoint d =>
      density p.1.val p.2))
    (spatial : ∀ s ∈ paperSolutionTimeInterval T, ∀ velocity,
      Continuous (fun position : Position d => density s (position, velocity)))
    {M : ℝ} (nonnegative : 0 ≤ M)
    (normBound : ∀ s ∈ paperSolutionTimeInterval T, bolNorm beta (density s) ≤ ENNReal.ofReal M)
    (unitTime : (tau.val : ℝ) ≤ 1) (weightTime : (tau.val : ℝ) ≤ (9 * beta / 20) / 2)
    (treeTime : 4096 * (section14FirstLayerTreeConstant d T beta * Real.sqrt (tau.val : ℝ)) * M ≤ 1 / 2)
    (comparisonTime : 8 * M * (Estimates.collisionLocalizationMass ((9 * beta / 20) / 4) d).toReal *
      (3 + 4 / (9 * beta / 20)) * Real.sqrt (tau.val : ℝ) < 1) :
    ∀ time ∈ paperSolutionTimeInterval (tau.val : ℝ), ∀ phase : PhasePoint d,
      section14ActualTreeSeries tau time (fun z => (density ((previous : ℝ) * (tau.val : ℝ)) z).toReal) phase =
        (density ((previous : ℝ) * (tau.val : ℝ) + time) (freeTransport time phase)).toReal := by
  let a := (previous : ℝ) * (tau.val : ℝ)
  have aNonnegative : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) (NNReal.coe_nonneg _)
  have endBound : a + (tau.val : ℝ) ≤ T := by
    have hcast : (previous : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast inRange
    calc
      a + (tau.val : ℝ) = ((previous : ℝ) + 1) * (tau.val : ℝ) := by dsimp only [a]; ring
      _ ≤ (L : ℝ) * (tau.val : ℝ) := mul_le_mul_of_nonneg_right hcast (NNReal.coe_nonneg _)
      _ ≤ T := timeBudget
  have hT : 0 ≤ T := (add_nonneg aNonnegative (NNReal.coe_nonneg _)).trans endBound
  have shiftedMember (s : ℝ) (hs : s ∈ paperSolutionTimeInterval (tau.val : ℝ)) :
      a+s ∈ paperSolutionTimeInterval T := ⟨add_nonneg aNonnegative hs.1, by linarith [hs.2]⟩
  have aMember : a ∈ paperSolutionTimeInterval T := ⟨aNonnegative, by linarith [NNReal.coe_nonneg tau.val]⟩
  have realNorm (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T) (eta : ℝ) :
      bolNormReal eta (fun z => (density s z).toReal) = bolNorm eta (density s) := by
    unfold bolNormReal
    congr 1
    funext z
    rw [abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (solution.finite_on_interval s hs z)]
  have realBound (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T) :
      (bolNormReal beta (fun z => (density s z).toReal)).toReal ≤ M := by
    rw [realNorm s hs beta]
    simpa only [ENNReal.toReal_ofReal nonnegative] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (normBound s hs)
  have realFinite (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T) :
      bolNormReal beta (fun z => (density s z).toReal) ≠ ⊤ := by
    rw [realNorm s hs beta]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (normBound s hs)
  have gaussian (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T) (z : PhasePoint d) :
      (density s z).toReal ≤ M * Real.exp (-beta * ‖z.2‖ ^ 2) := by
    have bound := Estimates.section14_input_abs_gaussian beta (fun z => (density s z).toReal) (realFinite s hs) z
    rw [abs_of_nonneg ENNReal.toReal_nonneg] at bound
    exact bound.trans (mul_le_mul_of_nonneg_right (realBound s hs) (Real.exp_nonneg _))
  let clipped : TimeDependentDensity d := fun s z => density (min T (max 0 (a+s))) z
  have clipMember (s : ℝ) : min T (max 0 (a+s)) ∈ paperSolutionTimeInterval T :=
    ⟨le_min hT (le_max_left _ _), min_le_left _ _⟩
  have clipEqual (s : ℝ) (hs : s ∈ paperSolutionTimeInterval (tau.val : ℝ)) :
      clipped s = density (a+s) := by
    have hm := shiftedMember s hs
    simp only [clipped, max_eq_right hm.1, min_eq_right hm.2]
  have clipJoint : Measurable (fun p : ℝ × PhasePoint d => clipped p.1 p.2) := by
    have coordinates : Measurable (fun p : ℝ × PhasePoint d =>
        ((⟨min T (max 0 (a+p.1)), clipMember p.1⟩ : {s : ℝ // s ∈ paperSolutionTimeInterval T}), p.2)) := by
      fun_prop
    exact joint.comp coordinates
  have clipIntervalJoint : Measurable
      (fun p : {s : ℝ // s ∈ paperSolutionTimeInterval (tau.val : ℝ)} × PhasePoint d => clipped p.1.val p.2) :=
    clipJoint.comp (measurable_subtype_coe.comp measurable_fst |>.prodMk measurable_snd)
  have clipGaussian : ∀ s ∈ paperSolutionTimeInterval (tau.val : ℝ), ∀ z : PhasePoint d,
      clipped s z ≤ ENNReal.ofReal M * ENNReal.ofReal (Real.exp (-beta * ‖z.2‖ ^ 2)) := by
    intro s hs z
    rw [clipEqual s hs, ← ENNReal.ofReal_toReal (solution.finite_on_interval (a+s) (shiftedMember s hs) z),
      ← ENNReal.ofReal_mul nonnegative]
    exact ENNReal.ofReal_le_ofReal (gaussian (a+s) (shiftedMember s hs) z)
  have classical : FiniteIntervalClassicalBoltzmannSolution (tau.val : ℝ) (density a) clipped :=
    (solution.shift_time aNonnegative endBound).congr_density (NNReal.coe_nonneg _)
      (fun s hs => (clipEqual s hs).symm)
  have mild : IntervalMildBoltzmannSolution (tau.val : ℝ) (density a) clipped :=
    IntervalMildBoltzmannSolution.of_intervalClassical classical.equation
      (fun t _ z => intervalIntegrable_intervalDuhamelIntegrand_of_pointwise_gaussian
        classical.equation.collision_finite clipIntervalJoint betaPositive clipGaussian t z)
  have inputNorm : bolNormReal (Boltzmann.layerBeta L beta previous) (fun z => (density a z).toReal) ≤
      ENNReal.ofReal M := by
    rw [realNorm a aMember]
    exact (bolNorm_mono_beta (le_trans (Boltzmann.layerBeta_le betaPositive.le) (by linarith)) _).trans
      (normBound a aMember)
  have treeNonnegative : 0 ≤ section14FirstLayerTreeConstant d T beta := by
    have ancestor := ActualAncestorWeightSummability.ancestorWeightConstant_nonneg
    unfold section14FirstLayerTreeConstant Estimates.section14FirstLayerSpatialConstant
    positivity
  have inputBound : (bolNormReal (Boltzmann.layerBeta L beta previous) (fun z => (density a z).toReal)).toReal ≤ M := by
    simpa only [ENNReal.toReal_ofReal nonnegative] using ENNReal.toReal_mono ENNReal.ofReal_ne_top inputNorm
  have identity := section14ActualTreeSeries_eq_prescribedSolution_of_smallTime hd positiveLayers betaPositive
    largeLayers tau timeBudget previous inRange (fun z => (density a z).toReal)
    (solution.measurable_toReal a aMember)
    (fun v => ENNReal.continuousOn_toReal.comp_continuous (spatial a aMember v)
      (fun x => solution.finite_on_interval a aMember (x,v)))
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top inputNorm) mild (fun _ => rfl) clipJoint
    (by positivity : 0 < 9*beta/20) nonnegative
    (section14IntermediateBeta_ge_last betaPositive.le inRange) inputBound
    (fun s hs z => (by
      rw [clipEqual s hs]
      apply (gaussian (a+s) (shiftedMember s hs) z).trans
      apply mul_le_mul_of_nonneg_left _ nonnegative
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg ‖z.2‖])) unitTime weightTime
    ((mul_le_mul_of_nonneg_left inputBound (by positivity)).trans treeTime) comparisonTime
  intro time member phase
  simpa only [clipEqual time member] using identity time member phase

end
end Boltzmann.Molecule
