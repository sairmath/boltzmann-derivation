module

public import Boltzmann.Estimates.MildJointBolControl
public import Boltzmann.Estimates.IntervalMassPropagation

/-!
# Genuine normalized initial regularity of each actual time slice

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189: normalized initial density, the actual equation (1.13),
the JOINT initial norm (1.17), and the same-schedule bounds in (A.5).

The specified density q and its genuine spatial derivative D are not
reselected. Actual classical measurability and characteristic continuity
discharge the joint norm theorem. The same-schedule Gaussian cap implies
the positive fixed-base essential bound needed by the actual unit-mass
propagation theorem; no evolved mass or time-integrability input is added.

Each resulting probability density has function literally q t, including
every phase point. Its genuine initial regularity uses half the CURRENT
weight, so the predicate's doubled weight is exactly the original current
weight. The finite joint coefficient is established before its real inverse
is used. This proves admissible time-slice data, not a restarted solution,
continuation, old/new solution identification or general class equivalence.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open Boltzmann.Estimates Boltzmann.Statistical MeasureTheory Set
open scoped ENNReal

noncomputable section

private theorem weighted_bound_of_gaussian
    {d : ℕ} {b A : ℝ} {f : NonnegativePhaseDensity d}
    (source : ∀ z : PhasePoint d,
      f z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b*‖z.2‖^2)))
    (z : PhasePoint d) : maxwellianWeight b z * f z ≤ ENNReal.ofReal A := by
  calc
    _ ≤ maxwellianWeight b z *
        (ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b*‖z.2‖^2))) :=
      mul_le_mul' le_rfl (source z)
    _ = ENNReal.ofReal A * (ENNReal.ofReal (Real.exp (b*‖z.2‖^2)) *
        ENNReal.ofReal (Real.exp (-b*‖z.2‖^2))) := by
      unfold maxwellianWeight
      ring
    _ = ENNReal.ofReal A := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      simp only [show b*‖z.2‖^2 + -b*‖z.2‖^2 = 0 by ring,
        Real.exp_zero, ENNReal.ofReal_one, mul_one]

/-- The SAME actual classical/mild density gives normalized, genuinely
spatially differentiable time-slice initial data at half the current
weight, with a proved finite joint bound and exact pointwise equality. -/
theorem FiniteIntervalClassicalBoltzmannSolution.exists_timeSlice_initialRegularity_of_gaussian
    {d : ℕ} {T b c beta0 beta A Bsrc : ℝ}
    (f₀ : OneParticleProbabilityDensity d) {q : TimeDependentDensity d}
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ q)
    (mild : IntervalMildBoltzmannSolution T f₀ q)
    (hT : 0 < T) (hb : 0 < b) (hc : 0 < c) (hbase : b ≤ beta0-c*T)
    (hcover : LatticeBallsCover d)
    (regularity : TheoremOneClassicalInitialRegularity beta Bsrc f₀)
    (hbeta0 : beta0 ≤ 2*beta)
    (source : ∀ s ∈ paperSolutionTimeInterval T, ∀ z : PhasePoint d,
      q s z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-(beta0-c*s)*‖z.2‖^2)))
    (D : ℝ → PhasePoint d → Position d →L[ℝ] ℝ)
    (hD : ∀ s ∈ paperSolutionTimeInterval T, ∀ z : PhasePoint d,
      HasFDerivAt (fun x : Position d => (q s (x,z.2)).toReal) (D s z) z.1) :
    let theta := c/(8*T)
    let F := 1 + ENNReal.ofReal (Real.exp theta) * dyadicBolLocalizationCoefficient theta d
    let Kw := 4 * collisionLocalizationMass b d * ENNReal.ofReal A *
      ENNReal.ofReal ((2/Real.sqrt c)*Real.exp theta) * weightedLatticeDyadicCoefficient theta d
    let Ku := spatialIncrementBolCollisionCoefficient b c T (ENNReal.ofReal A) d
    let N := (Nat.card {j : Fin d → ℤ // ‖latticePosition j‖ ≤ 1 + 2 * ((d : ℝ) + 1)} : ℝ≥0∞)
    let J := 2*F*ENNReal.ofReal (Real.exp ((1+2*Kw.toReal*Real.sqrt Real.pi)^2*T)) +
      (d : ℝ≥0∞)*2*F*N*ENNReal.ofReal (Real.exp ((1+2*Ku.toReal*Real.sqrt Real.pi)^2*T))
    J ≠ ⊤ ∧ ∀ t ∈ Icc 0 T,
      0 < (beta0-c*t)/2 ∧
      ∃ p : OneParticleProbabilityDensity d,
        (p : NonnegativePhaseDensity d) = q t ∧
        TheoremOneClassicalInitialRegularity ((beta0-c*t)/2)
          ((J*ENNReal.ofReal Bsrc).toReal) p := by
  dsimp only
  have hcurrent (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T) : b ≤ beta0-c*s :=
    hbase.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hs.2 hc.le) beta0)
  have sourceBase (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T) (z : PhasePoint d) :
      q s z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b*‖z.2‖^2)) := by
    apply (source s hs z).trans
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (hcurrent s hs)) (sq_nonneg _))))
  have hess (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T) :
      essSup (fun z : PhasePoint d => maxwellianWeight b z * q s z) volume ≤
        ENNReal.ofReal A :=
    essSup_le_of_ae_le _ (Filter.Eventually.of_forall
      (weighted_bound_of_gaussian (sourceBase s hs)))
  have hjoint := mild.joint_bolNorm_le_of_initial_regularity
    (d := d) (T := T) (b := b) (c := c) (beta0 := beta0)
    (beta := beta) (A := A) (Bsrc := Bsrc) f₀ hT hb hc hbase hcover regularity hbeta0
    solution.measurable_on_interval solution.equation.characteristic_continuousOn source D hD
  refine ⟨hjoint.1, ?_⟩
  intro t ht
  have hmass : totalMass (q t) = 1 :=
    solution.unitMass_of_essSup_of_unitMass hb hess f₀.lintegral_eq_one ht
  let p : OneParticleProbabilityDensity d :=
    { toFun := q t
      measurable_toFun := solution.measurable_on_interval t ht
      lintegral_eq_one := hmass }
  refine ⟨div_pos (hb.trans_le (hcurrent t ht)) (by norm_num), p, rfl, ?_⟩
  refine
    { finite := solution.finite_on_interval t ht
      spatial_differentiable := fun z => (hD t ht z).differentiableAt
      joint_bound := ?_ }
  have heq (z : PhasePoint d) : theoremOneInitialSpatialDerivative p z = D t z :=
    (hD t ht z).fderiv
  simp only [show 2*((beta0-c*t)/2) = beta0-c*t by ring, heq]
  exact ((hjoint.2 t ht).2.1).trans_eq
    (ENNReal.ofReal_toReal (ENNReal.mul_ne_top hjoint.1 ENNReal.ofReal_ne_top)).symm

end

end Boltzmann.Kinetic
