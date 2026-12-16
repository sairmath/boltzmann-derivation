module

public import Boltzmann.Estimates.GaussianCollisionMoment
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# A finite nonnegative Gaussian density from a weighted real representative

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189. This constructs a candidate density from a jointly measurable
weighted real representative by clipping it to [0,max A 0] and undoing
the positive Maxwellian weight. Clipping is one-Lipschitz and does not
change the function on the source full-measure bounded event.

The exact a.e. density bridge proves finiteness of original values
before the real/ENNReal inverse. The candidate has pointwise Gaussian
bounds and actual finite collision integrals everywhere. It is not
identified with the original exceptional values and is not assumed
to satisfy a classical equation or an ordinary Bol-norm estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic MeasureTheory
open scoped ENNReal NNReal

noncomputable section

variable {d : ℕ}

/-- Clip the weighted real representative and undo its exact Gaussian weight. -/
def clippedMaxwellianDensity (b A : ℝ) (G : Boltzmann.PhasePoint d → ℝ) :
    NonnegativePhaseDensity d :=
  fun z ↦ ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2) * max 0 (min (max A 0) (G z)))

/-- The constructed density is jointly measurable whenever its real input is. -/
theorem measurable_clippedMaxwellianDensity (b A : ℝ)
    {G : Boltzmann.PhasePoint d → ℝ} (hG : Measurable G) :
    Measurable (clippedMaxwellianDensity b A G) := by
  unfold clippedMaxwellianDensity
  have hw : Measurable (fun z : Boltzmann.PhasePoint d ↦ Real.exp (-b * ‖z.2‖ ^ 2)) := by
    fun_prop
  exact (hw.mul (measurable_const.max (measurable_const.min hG))).ennreal_ofReal

/-- Every constructed density value is finite, including at exceptional phase points. -/
theorem clippedMaxwellianDensity_ne_top (b A : ℝ) (G : Boltzmann.PhasePoint d → ℝ)
    (z : Boltzmann.PhasePoint d) : clippedMaxwellianDensity b A G z ≠ ⊤ :=
  ENNReal.ofReal_ne_top

/-- The exact weighted candidate is the nonnegative clipped input. -/
theorem maxwellianWeight_mul_clippedMaxwellianDensity (b A : ℝ)
    (G : Boltzmann.PhasePoint d → ℝ) (z : Boltzmann.PhasePoint d) :
    maxwellianWeight b z * clippedMaxwellianDensity b A G z =
      ENNReal.ofReal (max 0 (min (max A 0) (G z))) := by
  rw [clippedMaxwellianDensity, maxwellianWeight,
    ENNReal.ofReal_mul (Real.exp_nonneg _), ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  simp only [neg_mul, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]

/-- The candidate obeys the original Gaussian constant pointwise, without
requiring any bound on its arbitrary real input at exceptional values. -/
theorem clippedMaxwellianDensity_le_gaussian (b A : ℝ)
    (G : Boltzmann.PhasePoint d → ℝ) (z : Boltzmann.PhasePoint d) :
    clippedMaxwellianDensity b A G z ≤
      ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)) := by
  apply le_gaussian_of_maxwellian
  rw [maxwellianWeight_mul_clippedMaxwellianDensity]
  have hc : max 0 (min (max A 0) (G z)) ≤ max A 0 :=
    max_le (le_max_right _ _) (min_le_left _ _)
  simpa only [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_zero] using
    ENNReal.ofReal_le_ofReal hc

/-- Clipping preserves the spatial Lipschitz constant of the WEIGHTED real
density at each velocity; no velocity regularity is assumed. -/
theorem lipschitzWith_weighted_clippedMaxwellianDensity (b A : ℝ)
    {G : Boltzmann.PhasePoint d → ℝ} {K : ℝ≥0}
    (hG : ∀ v : Boltzmann.Velocity d, LipschitzWith K (fun x ↦ G (x, v)))
    (v : Boltzmann.Velocity d) :
    LipschitzWith K (fun x : Boltzmann.Position d ↦
      Real.exp (b * ‖v‖ ^ 2) * (clippedMaxwellianDensity b A G (x, v)).toReal) := by
  have hidentity (x : Boltzmann.Position d) :
      Real.exp (b * ‖v‖ ^ 2) * (clippedMaxwellianDensity b A G (x, v)).toReal =
        max 0 (min (max A 0) (G (x, v))) := by
    have hr := congrArg ENNReal.toReal (maxwellianWeight_mul_clippedMaxwellianDensity b A G (x, v))
    simpa only [ENNReal.toReal_mul, maxwellianWeight,
      ENNReal.toReal_ofReal (Real.exp_nonneg _),
      ENNReal.toReal_ofReal (le_max_left _ _)] using hr
  simp_rw [hidentity]
  exact ((hG v).const_min (max A 0)).const_max 0

/-- An a.e.-equal weighted real representative reconstructs the original
density a.e. Original density finiteness is derived before the inverse. -/
theorem clippedMaxwellianDensity_ae_eq
    {b A : ℝ} {f : NonnegativePhaseDensity d} {G : Boltzmann.PhasePoint d → ℝ}
    (heq : G =ᵐ[volume] (fun z ↦ Real.exp (b * ‖z.2‖ ^ 2) * (f z).toReal))
    (bound : essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f z)
      volume ≤ ENNReal.ofReal A) :
    clippedMaxwellianDensity b A G =ᵐ[volume] f := by
  have hae : ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
      maxwellianWeight b z * f z ≤ ENNReal.ofReal A :=
    (ENNReal.ae_le_essSup _).mono fun _ hz ↦ hz.trans bound
  filter_upwards [heq, hae] with z hz hbound
  have hweight : maxwellianWeight b z ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)
  have hfinite : f z ≠ ⊤ := by
    intro htop
    have hproduct : maxwellianWeight b z * f z = ⊤ :=
      ENNReal.mul_eq_top.mpr (Or.inl ⟨hweight, htop⟩)
    exact (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound) hproduct
  have hnonneg : 0 ≤ G z := by rw [hz]; positivity
  have hle : G z ≤ max A 0 := by
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    rw [hz]
    simpa only [ENNReal.toReal_mul, maxwellianWeight,
      ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_ofReal'] using hr
  rw [clippedMaxwellianDensity, min_eq_right hle, max_eq_right hnonneg, hz,
    ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_mul (Real.exp_nonneg _),
    ENNReal.ofReal_toReal hfinite, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  simp only [neg_mul, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]

/-- Positive Gaussian decay supplies every physical candidate collision
finiteness certificate, with no candidate equation or integrability premise. -/
theorem collisionIntegralsFinite_clippedMaxwellianDensity
    {b : ℝ} (hb : 0 < b) (A : ℝ) (G : Boltzmann.PhasePoint d → ℝ)
    (x : Boltzmann.Position d) (v : Boltzmann.Velocity d) :
    CollisionIntegralsFinite (clippedMaxwellianDensity b A G) x v :=
  collisionIntegralsFinite_of_pointwise_gaussian A hb x
    (fun w ↦ clippedMaxwellianDensity_le_gaussian b A G (x, w)) v

end

end Boltzmann.Estimates
