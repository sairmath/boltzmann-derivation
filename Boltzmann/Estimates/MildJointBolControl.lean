module

public import Boltzmann.Estimates.MildGaussianBolNormBound
public import Boltzmann.Estimates.MildSpatialGradientBolControl
public import Boltzmann.Kinetic.StandingBound

/-!
# Joint ordinary density and genuine-gradient Bol control

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the literal norm (1.15), JOINT initial bound (1.17), and (A.5).
The SAME specified mild density and the SAME genuine every-point spatial
derivative field are retained. Actual initial weight monotonicity and the
original joint bound supply initial density norm finiteness. The proved
Gaussian mild-density theorem then DERIVES a uniform finite ordinary
density norm; no evolving finite-norm premise is supplied.

The genuine derivative implies spatial continuity. The original local
mean-value initial modulus and proved increment/quotient/Fatou argument
give the gradient bound without derivative continuity. Exact finite
extended-real product identities factor out ofReal Bsrc. Thus negative
Bsrc is not silently converted as though nonnegative; its original
ofReal/max convention remains unchanged. The numerical coefficient
depends only on d,A,b,c,T. The weighted-lattice density coefficient and
the unweighted increment coefficient are kept DISTINCT.

No density, derivative, time horizon or Gaussian reserve is reselected.
This is a generic same-mild-density implication, not a constructor,
old/new solution identification, general weak-solution equivalence,
differentiated collision equation or global continuation theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open Boltzmann.Estimates Boltzmann.Statistical MeasureTheory Set
open scoped ENNReal

noncomputable section

private theorem ofReal_comparison_factor {F X : ℝ≥0∞} (hF : F ≠ ⊤)
    (hX : X ≠ ⊤) (E : ℝ) :
    ENNReal.ofReal (2*(F*X).toReal*E) = 2*F*ENNReal.ofReal E*X := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_toReal (ENNReal.mul_ne_top hF hX)]
  norm_num; ring

/-- The original JOINT initial regularity and an actual same-schedule
Gaussian mild density with a genuine every-point derivative yield a
finite joint ordinary bound, linear in the original ofReal Bsrc. Neither
an evolving density norm nor an evolving gradient bound is assumed. -/
theorem IntervalMildBoltzmannSolution.joint_bolNorm_le_of_initial_regularity
    {d : ℕ} {T b c beta0 beta A Bsrc : ℝ}
    (f₀ : OneParticleProbabilityDensity d) {q : TimeDependentDensity d}
    (mild : IntervalMildBoltzmannSolution T f₀ q)
    (hT : 0 < T) (hb : 0 < b) (hc : 0 < c) (hbase : b ≤ beta0-c*T)
    (hcover : LatticeBallsCover d)
    (regularity : TheoremOneClassicalInitialRegularity beta Bsrc f₀)
    (hbeta0 : beta0 ≤ 2*beta)
    (hq : ∀ s ∈ paperSolutionTimeInterval T, Measurable (q s))
    (hchar : ∀ w : PhasePoint d,
      ContinuousOn (fun s : ℝ => (q s (freeTransport s w)).toReal)
        (paperSolutionTimeInterval T))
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
      bolNorm (beta0-c*t) (q t) +
        bolNorm (beta0-c*t) (fun z : PhasePoint d => ENNReal.ofReal
          ‖gradient (fun x : Position d => (q t (x,z.2)).toReal) z.1‖) ≤ J*ENNReal.ofReal Bsrc ∧
      bolNorm (beta0-c*t) (q t) +
        bolNorm (beta0-c*t) (fun z : PhasePoint d => ENNReal.ofReal ‖D t z‖) ≤ J*ENNReal.ofReal Bsrc ∧
      bolNorm (beta0-c*t) (q t) ≠ ⊤ ∧
      bolNorm (beta0-c*t) (fun z : PhasePoint d => ENNReal.ofReal
        ‖gradient (fun x : Position d => (q t (x,z.2)).toReal) z.1‖) ≠ ⊤ ∧
      bolNorm (beta0-c*t) (fun z : PhasePoint d => ENNReal.ofReal ‖D t z‖) ≠ ⊤ ∧
      (∀ z : PhasePoint d,
        HasGradientAt (fun x : Position d => (q t (x,z.2)).toReal)
          (gradient (fun x : Position d => (q t (x,z.2)).toReal) z.1) z.1 ∧
        (InnerProductSpace.toDual ℝ (Position d))
          (gradient (fun x : Position d => (q t (x,z.2)).toReal) z.1) = D t z ∧
        ‖gradient (fun x : Position d => (q t (x,z.2)).toReal) z.1‖ = ‖D t z‖) := by
  dsimp only
  let F := 1 + ENNReal.ofReal (Real.exp (c/(8*T))) * dyadicBolLocalizationCoefficient (c/(8*T)) d
  let Kw := 4 * collisionLocalizationMass b d * ENNReal.ofReal A *
    ENNReal.ofReal ((2/Real.sqrt c)*Real.exp (c/(8*T))) * weightedLatticeDyadicCoefficient (c/(8*T)) d
  let Ku := spatialIncrementBolCollisionCoefficient b c T (ENNReal.ofReal A) d
  let N : ℝ≥0∞ := (Nat.card {j : Fin d → ℤ // ‖latticePosition j‖ ≤ 1 + 2 * ((d : ℝ) + 1)} : ℝ≥0∞)
  have hF : F ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨by norm_num, freeTransport_bolNorm_coefficient_ne_top hc hT⟩
  have hKw : Kw ≠ ⊤ := by
    dsimp only [Kw]
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (by norm_num) (collisionLocalizationMass_ne_top hb))
        ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
      (weightedLatticeDyadicCoefficient_ne_top (div_pos hc (by positivity)) d)
  have hKu : Ku ≠ ⊤ := spatialIncrementBolCollisionCoefficient_ne_top hb hc hT ENNReal.ofReal_ne_top
  have hN : N ≠ ⊤ := by simp [N]
  have hiBound : bolNorm beta0 f₀ ≤ ENNReal.ofReal Bsrc :=
    (bolNorm_mono_beta hbeta0 (f₀ : NonnegativePhaseDensity d)).trans
      ((le_add_right le_rfl).trans regularity.joint_bound)
  have hiFinite : bolNorm beta0 f₀ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hiBound
  have hinitialProduct : F * bolNorm beta0 f₀ ≠ ⊤ := ENNReal.mul_ne_top hF hiFinite
  have hgradientProduct : F * (N * ENNReal.ofReal Bsrc) ≠ ⊤ :=
    ENNReal.mul_ne_top hF (ENNReal.mul_ne_top hN ENNReal.ofReal_ne_top)
  have hspatial (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T) (v : Velocity d) :
      Continuous (fun x : Position d => (q s (x,v)).toReal) :=
    continuous_iff_continuousAt.mpr (fun x => (hD s hs (x,v)).continuousAt)
  let Pw := 2*F*ENNReal.ofReal (Real.exp ((1+2*Kw.toReal*Real.sqrt Real.pi)^2*T))
  let Pu := (d : ℝ≥0∞)*2*F*N*ENNReal.ofReal (Real.exp ((1+2*Ku.toReal*Real.sqrt Real.pi)^2*T))
  have hPw : Pw ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (by norm_num) hF) ENNReal.ofReal_ne_top
  have hPu : Pu ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (by simp) (by norm_num)) hF) hN) ENNReal.ofReal_ne_top
  let M := Pw * ENNReal.ofReal Bsrc
  have hM : M ≠ ⊤ := ENNReal.mul_ne_top hPw ENNReal.ofReal_ne_top
  have hdensity := mild.bolNorm_uniformly_bounded_of_initial_finite_gaussian
    (d := d) (T := T) (b := b) (c := c) (beta0 := beta0) (A := A)
    (initial := f₀) (q := q) hT hb hc hbase hcover hq hspatial hchar source hiFinite
  have hnorm (t : ℝ) (ht : t ∈ Icc 0 T) : bolNorm (beta0-c*t) (q t) ≤ M := by
    have hraw : bolNorm (beta0-c*t) (q t) ≤ ENNReal.ofReal
        (2*(F*bolNorm beta0 f₀).toReal*Real.exp ((1+2*Kw.toReal*Real.sqrt Real.pi)^2*T)) :=
      (hdensity t ht).1
    rw [ofReal_comparison_factor hF hiFinite] at hraw
    exact hraw.trans (mul_le_mul' le_rfl hiBound)
  have hgradient := mild.bolNorm_genuine_spatialGradient_le_of_initial_regularity
    (d := d) (T := T) (b := b) (c := c) (beta0 := beta0) (beta := beta) (B₀ := Bsrc)
    (C := ENNReal.ofReal A) (M := M) f₀ hT hb hc hbase hcover
    ENNReal.ofReal_ne_top hM regularity hbeta0 hq hchar source hnorm D hD
  have hfactor : (d : ℝ≥0∞) * ENNReal.ofReal
      (2*(F*(N*ENNReal.ofReal Bsrc)).toReal *
        Real.exp ((1+2*Ku.toReal*Real.sqrt Real.pi)^2*T)) = Pu*ENNReal.ofReal Bsrc := by
    rw [ofReal_comparison_factor hF (ENNReal.mul_ne_top hN ENNReal.ofReal_ne_top)]
    dsimp only [Pu]
    ring
  refine ⟨ENNReal.add_ne_top.mpr ⟨hPw, hPu⟩, ?_⟩
  intro t ht
  have hg := hgradient t ht
  have hgb : bolNorm (beta0-c*t) (fun z : PhasePoint d => ENNReal.ofReal
      ‖gradient (fun x : Position d => (q t (x,z.2)).toReal) z.1‖) ≤ Pu*ENNReal.ofReal Bsrc :=
    hg.1.1.trans_eq hfactor
  have hdb : bolNorm (beta0-c*t) (fun z : PhasePoint d => ENNReal.ofReal ‖D t z‖) ≤
      Pu*ENNReal.ofReal Bsrc := hg.2.1.1.trans_eq hfactor
  refine ⟨?_, ?_, ne_top_of_le_ne_top hM (hnorm t ht), hg.1.2, hg.2.1.2, hg.2.2⟩
  · exact (add_le_add (hnorm t ht) hgb).trans_eq (add_mul Pw Pu (ENNReal.ofReal Bsrc)).symm
  · exact (add_le_add (hnorm t ht) hdb).trans_eq (add_mul Pw Pu (ENNReal.ofReal Bsrc)).symm

end

end Boltzmann.Kinetic
