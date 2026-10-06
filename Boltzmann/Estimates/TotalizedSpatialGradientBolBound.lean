module

public import Boltzmann.Estimates.ParameterizedSpatialDerivative
public import Boltzmann.Kinetic.BolNorm
public import Boltzmann.Estimates.BolNormFatou

/-!
# Ordinary Bol bounds for the literal totalized spatial gradient

Source context: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, equations (1.15), (1.17), and the gradient step after (A.10).
This is an explicitly totalized-function norm prerequisite, not a proof of
everywhere spatial differentiability or of the differentiated equation.

At genuine differentiability points the actual coordinate difference quotients
converge to the actual Euclidean gradient coordinates. At all other points
mathlib's literal `gradient` is zero. These two facts give a pointwise LIMINF
inequality. The ordinary closed-cell/all-velocity norm then admits the genuine
liminf Fatou bound, coordinate by coordinate. The Euclidean norm is bounded by
the sum of the coordinate magnitudes, costing only the explicit factor `d`.

No replacement gradient definition, exceptional-value mask, measurability,
velocity continuity, or identification of the canonical coordinate-limsup field
at nondifferentiability points is asserted. Existing Rademacher theorems retain
their separate EACH-velocity spatial-AE genuine-gradient interpretation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Filter Boltzmann.Kinetic
open scoped ENNReal Topology

noncomputable section

variable {d : ℕ}

/-- The actual totalized gradient coordinate is dominated by the liminf of
the actual weighted positive-radius coordinate quotients. The differentiable
and nondifferentiable cases are handled separately and explicitly. -/
theorem bolIntegrand_abs_gradient_coordinate_le_liminf
    (beta : ℝ) (F : PhasePoint d → ℝ) (i : Fin d) (z : PhasePoint d) :
    bolIntegrand beta (fun p ↦ ENNReal.ofReal
      |(gradient (fun x : Position d ↦ F (x, p.2)) p.1) i|) z ≤
      liminf (fun n : ℕ ↦ bolIntegrand beta
        (fun p ↦ ENNReal.ofReal |spatialCoordinateDifferenceQuotient F i n p|) z) atTop := by
  by_cases hd : DifferentiableAt ℝ (fun x : Position d ↦ F (x, z.2)) z.1
  · have hcoord :
        (fderiv ℝ (fun x : Position d ↦ F (x, z.2)) z.1)
          (EuclideanSpace.single i 1) =
          (gradient (fun x : Position d ↦ F (x, z.2)) z.1) i := by
      have hinner : inner ℝ (gradient (fun x : Position d ↦ F (x, z.2)) z.1)
          (EuclideanSpace.single i 1) =
          (fderiv ℝ (fun x : Position d ↦ F (x, z.2)) z.1)
            (EuclideanSpace.single i 1) := inner_gradient_left
      simpa only [EuclideanSpace.inner_single_right, conj_trivial, one_mul] using hinner.symm
    have hlim := (tendsto_spatialCoordinateDifferenceQuotient_of_hasFDerivAt
      hd.hasFDerivAt i).abs
    rw [hcoord] at hlim
    have hweighted := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul hlim :
        Tendsto (fun n : ℕ ↦ Real.exp (beta * ‖z.2‖ ^ 2) *
          |spatialCoordinateDifferenceQuotient F i n z|) atTop
          (𝓝 (Real.exp (beta * ‖z.2‖ ^ 2) *
            |(gradient (fun x : Position d ↦ F (x, z.2)) z.1) i|)))
    simpa only [bolIntegrand, maxwellianWeight,
      Function.comp_def, ENNReal.ofReal_mul (Real.exp_nonneg _)] using
      hweighted.liminf_eq.ge
  · simp only [bolIntegrand, gradient_eq_zero_of_not_differentiableAt hd,
      PiLp.zero_apply, abs_zero, ENNReal.ofReal_zero, mul_zero, zero_le]

private theorem euclidean_norm_le_sum_abs (u : Position d) :
    ‖u‖ ≤ ∑ i : Fin d, |u i| := by
  have hu : (∑ i : Fin d, EuclideanSpace.single i (u i)) = u := by
    ext j
    simp [EuclideanSpace.single]
  calc
    ‖u‖ = ‖∑ i : Fin d, EuclideanSpace.single i (u i)‖ := congrArg norm hu.symm
    _ ≤ ∑ i : Fin d, ‖EuclideanSpace.single i (u i)‖ := norm_sum_le _ _
    _ = ∑ i : Fin d, |u i| := by simp [EuclideanSpace.single, Real.norm_eq_abs]

/-- A uniform ordinary Bol bound for the actual normalized coordinate
quotients bounds each coordinate of the literal totalized gradient. -/
theorem bolNorm_abs_gradient_coordinate_le_of_quotient_bound
    {beta : ℝ} {F : PhasePoint d → ℝ} {B : ℝ≥0∞} (i : Fin d)
    (hquot : ∀ n : ℕ, bolNorm beta (fun z ↦
      ENNReal.ofReal |spatialCoordinateDifferenceQuotient F i n z|) ≤ B) :
    bolNorm beta (fun z ↦ ENNReal.ofReal
      |(gradient (fun x : Position d ↦ F (x, z.2)) z.1) i|) ≤ B :=
  bolNorm_le_of_bolIntegrand_le_liminf_of_uniform
    (bolIntegrand_abs_gradient_coordinate_le_liminf beta F i) hquot

/-- A uniform actual coordinate-quotient bound gives an ordinary Bol bound
for the SAME real function's literal totalized Euclidean gradient. This does
not assert differentiability at points where mathlib's gradient is zero. -/
theorem bolNorm_totalized_spatialGradient_le_dim_mul_of_quotient_bound
    {beta : ℝ} {F : PhasePoint d → ℝ} {B : ℝ≥0∞}
    (hquot : ∀ i : Fin d, ∀ n : ℕ, bolNorm beta (fun z ↦
      ENNReal.ofReal |spatialCoordinateDifferenceQuotient F i n z|) ≤ B) :
    bolNorm beta (fun z ↦ ENNReal.ofReal
      ‖gradient (fun x : Position d ↦ F (x, z.2)) z.1‖) ≤ (d : ℝ≥0∞) * B := by
  let G : PhasePoint d → Position d := fun z ↦
    gradient (fun x : Position d ↦ F (x, z.2)) z.1
  have hcell (k : Fin d → ℤ) :
      bolLocalSup beta (fun z ↦ ENNReal.ofReal ‖G z‖) k ≤
        ∑ i : Fin d, bolLocalSup beta (fun z ↦ ENNReal.ofReal |G z i|) k := by
    apply iSup_le
    intro z
    have hnorm : ENNReal.ofReal ‖G z.1‖ ≤ ∑ i : Fin d, ENNReal.ofReal |G z.1 i| := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ abs_nonneg (G z.1 i))]
      exact ENNReal.ofReal_le_ofReal (euclidean_norm_le_sum_abs (G z.1))
    calc
      bolIntegrand beta (fun z ↦ ENNReal.ofReal ‖G z‖) z.1 ≤
          maxwellianWeight beta z.1 * ∑ i : Fin d, ENNReal.ofReal |G z.1 i| :=
        mul_le_mul' le_rfl hnorm
      _ = ∑ i : Fin d, bolIntegrand beta (fun z ↦ ENNReal.ofReal |G z i|) z.1 := by
        simp only [Finset.mul_sum, bolIntegrand]
      _ ≤ ∑ i : Fin d, bolLocalSup beta (fun z ↦ ENNReal.ofReal |G z i|) k := by
        apply Finset.sum_le_sum
        intro i _
        exact le_iSup (fun w : {w : PhasePoint d // ‖w.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ)} ↦
          bolIntegrand beta (fun z ↦ ENNReal.ofReal |G z i|) w.1) z
  calc
    bolNorm beta (fun z ↦ ENNReal.ofReal ‖G z‖) ≤
        ∑' k : Fin d → ℤ, ∑ i : Fin d,
          bolLocalSup beta (fun z ↦ ENNReal.ofReal |G z i|) k :=
      ENNReal.tsum_le_tsum hcell
    _ = ∑ i : Fin d, bolNorm beta (fun z ↦ ENNReal.ofReal |G z i|) := by
      simpa only [bolNorm, tsum_fintype] using
        (ENNReal.tsum_comm (f := fun (k : Fin d → ℤ) (i : Fin d) ↦
          bolLocalSup beta (fun z ↦ ENNReal.ofReal |G z i|) k))
    _ ≤ ∑ _i : Fin d, B := Finset.sum_le_sum fun i _ ↦
      bolNorm_abs_gradient_coordinate_le_of_quotient_bound i (hquot i)
    _ = (d : ℝ≥0∞) * B := by simp

/-- Finiteness is a consequence of the actual quotient bound with finite
amplitude, not a consequence of converting an infinite gradient norm to real. -/
theorem bolNorm_totalized_spatialGradient_ne_top_of_quotient_bound
    {beta : ℝ} {F : PhasePoint d → ℝ} {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hquot : ∀ i : Fin d, ∀ n : ℕ, bolNorm beta (fun z ↦
      ENNReal.ofReal |spatialCoordinateDifferenceQuotient F i n z|) ≤ B) :
    bolNorm beta (fun z ↦ ENNReal.ofReal
      ‖gradient (fun x : Position d ↦ F (x, z.2)) z.1‖) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hB)
    (bolNorm_totalized_spatialGradient_le_dim_mul_of_quotient_bound hquot)

end

end Boltzmann.Estimates
