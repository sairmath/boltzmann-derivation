module

public import Boltzmann.Estimates.PhysicalGaussianSolutionBolControl
public import Boltzmann.Estimates.MildSpatialGradientBolControl

/-!
# Local construction from the original joint initial regularity

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, especially the literal norm (1.15), JOINT initial bound (1.17),
and the density/gradient bounds in (A.5).

The positive horizon is chosen before the normalized initial density.
All numerical margins use max Bsrc 0 and the original positive beta.
The literal lattice cover and the two summands of the unchanged joint
initial inequality give the actual initial Gaussian bounds. Genuine
initial differentiability and initial norm finiteness are consequences
of that same initial predicate, not extra constructor hypotheses.

The complete previous constructor tuple is retained for ONE q and D,
including both honest larger zero-extension horizons and all iterate
rates. Its proved finite uniform density norm then discharges the actual
same-q gradient theorem. Both ordinary gradient and derivative-field
norms are finite, with genuine HasGradientAt and exact Riesz/norm bridges
at every admitted point. No derivative continuity, velocity regularity,
mass conservation, old/new solution identification, continuation or
general Theorem 1 equivalence is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Estimates Boltzmann.Statistical
open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

private theorem gaussian_cap_of_bolNorm_le
    {d : ℕ} {eta C : ℝ} {f : NonnegativePhaseDensity d}
    (hcover : LatticeBallsCover d) (hbound : bolNorm eta f ≤ ENNReal.ofReal C)
    (z : PhasePoint d) :
    f z ≤ ENNReal.ofReal (max C 0) * ENNReal.ofReal (Real.exp (-eta*‖z.2‖^2)) := by
  obtain ⟨k, hk⟩ := hcover z.1
  have hcell := le_gaussian_mul_bolLocalSup (beta := eta) f k
    (show z ∈ latticeCell d k from hk)
  have hlocal := (ENNReal.le_tsum k).trans hbound
  have hcap := hcell.trans (mul_le_mul' le_rfl hlocal)
  simpa only [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_zero, mul_comm] using hcap

/-- The original normalized JOINT initial data produce a local actual
classical/mild solution with all previous iteration fields and genuine
ordinary density, derivative and Euclidean-gradient norm control.
The horizon depends only on the numerical source inputs, before f0. -/
theorem theoremOneClassical_exists_pos_local_solution_density_gradient_bolNorm
    {d : ℕ} {beta Bsrc : ℝ} (hbeta : 0 < beta) (hcover : LatticeBallsCover d) :
    let A := max Bsrc 0 + 1
    ∃ T : ℝ, 0 < T ∧
      (∀ s ∈ Icc 0 T, beta ≤ 2*beta-beta*s) ∧
      ∀ f₀ : OneParticleProbabilityDensity d,
        TheoremOneClassicalInitialRegularity beta Bsrc f₀ →
        ∃ q : TimeDependentDensity d, ∃ D : ℝ → PhasePoint d → Position d →L[ℝ] ℝ,
          Measurable (fun p : ℝ × PhasePoint d => q p.1 p.2) ∧
          (∀ t : ℝ, ∀ z : PhasePoint d, q t z ≠ ⊤) ∧
          (∃ Tzero : ℝ, T ≤ Tzero ∧
            ∀ t : ℝ, t ∉ Icc 0 Tzero → ∀ z : PhasePoint d, q t z = 0) ∧
          (∀ z : PhasePoint d, q 0 z = f₀ z) ∧
          (∀ t ∈ Icc 0 T, ∀ z : PhasePoint d,
            q t z ≤ ENNReal.ofReal A *
              ENNReal.ofReal (Real.exp (-(2*beta-beta*t) * ‖z.2‖ ^ 2))) ∧
          (∀ t ∈ Icc 0 T, ∀ z : PhasePoint d,
            Tendsto (fun n : ℕ => (physicalFrozenGainLossIterate f₀ n t z).toReal)
              atTop (𝓝 ((q t z).toReal))) ∧
          (∀ n : ℕ,
            Measurable (fun p : ℝ × PhasePoint d => physicalFrozenGainLossIterate f₀ n p.1 p.2) ∧
            (∀ z : PhasePoint d, physicalFrozenGainLossIterate f₀ n 0 z = f₀ z) ∧
            (∀ t ∈ Icc 0 T, ∀ z : PhasePoint d,
              physicalFrozenGainLossIterate f₀ n t z ≤ ENNReal.ofReal A *
                ENNReal.ofReal (Real.exp (-(2*beta-beta*t) * ‖z.2‖ ^ 2)))) ∧
          (∀ n : ℕ, ∀ t ∈ Icc 0 T, ∀ z : PhasePoint d,
            Real.exp ((2*beta-beta*t) * ‖z.2‖ ^ 2) *
              |(physicalFrozenGainLossIterate f₀ n t z).toReal - (q t z).toReal| ≤
                (2*A)*(1/4 : ℝ)^n/(1-(1/4 : ℝ))) ∧
          (∀ t ∈ Icc 0 T, ∀ z : PhasePoint d,
            physicalFrozenGainLossStep f₀ q t z = q t z) ∧
          (∀ w : PhasePoint d,
            ContinuousOn (fun t : ℝ => (q t (freeTransport t w)).toReal) (Icc 0 T)) ∧
          (∀ t ∈ Icc 0 T, ∀ v : Velocity d,
            LipschitzWith (Real.toNNReal (A * Real.exp (-(2*beta-beta*t)*‖v‖^2)))
              (fun x : Position d => (q t (x,v)).toReal)) ∧
          (∀ t ∈ Icc 0 T, ∀ v : Velocity d,
            LipschitzWith (Real.toNNReal A) (fun x : Position d => (q t (x,v)).toReal)) ∧
          (∀ v : Velocity d,
            ContinuousOn (fun p : ℝ × Position d => (q p.1 (p.2,v)).toReal)
              ((Icc 0 T) ×ˢ (univ : Set (Position d)))) ∧
          Measurable (fun p : ℝ × PhasePoint d => D p.1 p.2) ∧
          (∃ Tderivative : ℝ, T ≤ Tderivative ∧
            ∀ t : ℝ, t ∉ Icc 0 Tderivative → ∀ z : PhasePoint d, D t z = 0) ∧
          (∀ z : PhasePoint d,
            D 0 z = fderiv ℝ (fun x : Position d => (f₀ (x,z.2)).toReal) z.1) ∧
          (∀ t ∈ Icc 0 T, ∀ z : PhasePoint d,
            ‖D t z‖ ≤ A * Real.exp (-(2*beta-beta*t)*‖z.2‖^2)) ∧
          (∀ t ∈ Icc 0 T, ∀ z : PhasePoint d,
            Tendsto (fun n : ℕ => fderiv ℝ (fun x : Position d =>
              (physicalFrozenGainLossIterate f₀ n t (x,z.2)).toReal) z.1)
              atTop (𝓝 (D t z))) ∧
          (∀ n : ℕ, ∀ t ∈ Icc 0 T, ∀ z : PhasePoint d,
            Real.exp ((2*beta-beta*t)*‖z.2‖^2) *
              ‖fderiv ℝ (fun x : Position d =>
                (physicalFrozenGainLossIterate f₀ n t (x,z.2)).toReal) z.1 - D t z‖ ≤
                  (2*A+2*A/((1/2 : ℝ)-(1/4 : ℝ)))*(1/2 : ℝ)^n/(1-(1/2 : ℝ))) ∧
          (∀ t ∈ Icc 0 T, ∀ v : Velocity d,
            TendstoUniformly (fun n : ℕ => fun x : Position d =>
              fderiv ℝ (fun y : Position d =>
                (physicalFrozenGainLossIterate f₀ n t (y,v)).toReal) x)
              (fun x => D t (x,v)) atTop) ∧
          (∀ t ∈ Icc 0 T, ∀ z : PhasePoint d,
            HasFDerivAt (fun x : Position d => (q t (x,z.2)).toReal) (D t z) z.1) ∧
          FiniteIntervalClassicalBoltzmannSolution T f₀ q ∧
          IntervalMildBoltzmannSolution T f₀ q ∧
          (let theta := beta/(8*T)
           let F := 1 + ENNReal.ofReal (Real.exp theta) * dyadicBolLocalizationCoefficient theta d
           let K := 4 * collisionLocalizationMass beta d * ENNReal.ofReal A *
             ENNReal.ofReal ((2/Real.sqrt beta)*Real.exp theta) * weightedLatticeDyadicCoefficient theta d
           ∀ t ∈ Icc 0 T,
             bolNorm (2*beta-beta*t) (q t) ≤
               ENNReal.ofReal (2 * (F * bolNorm (2*beta) f₀).toReal *
                 Real.exp ((1+2*K.toReal*Real.sqrt Real.pi)^2*T)) ∧
             bolNorm (2*beta-beta*t) (q t) ≠ ⊤) ∧
          (let F := 1 + ENNReal.ofReal (Real.exp (beta/(8*T))) *
             dyadicBolLocalizationCoefficient (beta/(8*T)) d
           let K := spatialIncrementBolCollisionCoefficient beta beta T (ENNReal.ofReal A) d
           let G := (Nat.card {j : Fin d → ℤ // ‖latticePosition j‖ ≤ 1 + 2 * ((d : ℝ) + 1)} : ℝ≥0∞) *
             ENNReal.ofReal Bsrc
           let L := ENNReal.ofReal
             (2*(F*G).toReal*Real.exp ((1+2*K.toReal*Real.sqrt Real.pi)^2*T))
           ∀ t ∈ Icc 0 T,
             (bolNorm (2*beta-beta*t) (fun z : PhasePoint d => ENNReal.ofReal
               ‖gradient (fun x : Position d => (q t (x,z.2)).toReal) z.1‖) ≤ (d : ℝ≥0∞)*L ∧
              bolNorm (2*beta-beta*t) (fun z : PhasePoint d => ENNReal.ofReal
               ‖gradient (fun x : Position d => (q t (x,z.2)).toReal) z.1‖) ≠ ⊤) ∧
             (bolNorm (2*beta-beta*t) (fun z : PhasePoint d => ENNReal.ofReal ‖D t z‖) ≤ (d : ℝ≥0∞)*L ∧
              bolNorm (2*beta-beta*t) (fun z : PhasePoint d => ENNReal.ofReal ‖D t z‖) ≠ ⊤) ∧
             (∀ z : PhasePoint d,
               HasGradientAt (fun x : Position d => (q t (x,z.2)).toReal)
                 (gradient (fun x : Position d => (q t (x,z.2)).toReal) z.1) z.1 ∧
               (InnerProductSpace.toDual ℝ (Position d))
                 (gradient (fun x : Position d => (q t (x,z.2)).toReal) z.1) = D t z ∧
               ‖gradient (fun x : Position d => (q t (x,z.2)).toReal) z.1‖ = ‖D t z‖)) := by
  dsimp only
  let M := max Bsrc 0
  let A := M + 1
  have hM : 0 ≤ M := le_max_right _ _
  have hmargin : M < A := lt_add_one _
  obtain ⟨T, hT, hbase, hconstruct⟩ :=
    exists_pos_physicalGaussianLimit_classical_solution_bolNorm_bounded
      (d := d) (A0 := M) (A := A) (B0 := M) (B := A)
      (b := beta) (c := beta) (beta0 := 2*beta) (r := 1/4) (sigma := 1/2)
      hbeta hbeta (by linarith) hM hmargin hM hmargin
      (by norm_num) (by norm_num) (by norm_num) hcover
  refine ⟨T, hT, hbase, ?_⟩
  intro f₀ regularity
  have hinitial : ∀ z : PhasePoint d,
      f₀ z ≤ ENNReal.ofReal M * ENNReal.ofReal (Real.exp (-(2*beta)*‖z.2‖^2)) :=
    gaussian_cap_of_bolNorm_le hcover ((le_add_right le_rfl).trans regularity.joint_bound)
  have hinitialD (z : PhasePoint d) :
      ‖fderiv ℝ (fun x : Position d => (f₀ (x,z.2)).toReal) z.1‖ ≤
        M * Real.exp (-(2*beta)*‖z.2‖^2) := by
    have he := gaussian_cap_of_bolNorm_le hcover
      ((le_add_left le_rfl).trans regularity.joint_bound) z
    have hr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) he
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _),
      ENNReal.toReal_ofReal (le_max_right Bsrc 0), ENNReal.toReal_ofReal (Real.exp_nonneg _),
      theoremOneInitialSpatialDerivative, theoremOneInitialRealDensity, M] using hr
  obtain ⟨q, D, hqjoint, hqfinite, hqoutside, hqinitial, hqcap, hqconv,
    hiter, hrate, hfixed, hchar, hspatial, hspatialB, htimePosition,
    hDjoint, hDoutside, hDinitial, hDcap, hDconv, hDrate, hDuniform, hDactual,
    hclassical, hmild, hnorm⟩ :=
    hconstruct f₀ f₀.measurable_toFun hinitial regularity.spatial_differentiable
      hinitialD regularity.norms_ne_top.1
  let theta := beta/(8*T)
  let F : ℝ≥0∞ := 1 + ENNReal.ofReal (Real.exp theta) * dyadicBolLocalizationCoefficient theta d
  let K := 4 * collisionLocalizationMass beta d * ENNReal.ofReal A *
    ENNReal.ofReal ((2/Real.sqrt beta)*Real.exp theta) * weightedLatticeDyadicCoefficient theta d
  let N := ENNReal.ofReal (2 * (F * bolNorm (2*beta) f₀).toReal *
    Real.exp ((1+2*K.toReal*Real.sqrt Real.pi)^2*T))
  have hN : N ≠ ⊤ := ENNReal.ofReal_ne_top
  have hqmeas (s : ℝ) (_hs : s ∈ paperSolutionTimeInterval T) : Measurable (q s) :=
    hqjoint.comp measurable_prodMk_left
  have hnormN : ∀ s ∈ paperSolutionTimeInterval T, bolNorm (2*beta-beta*s) (q s) ≤ N :=
    fun s hs => (hnorm s hs).1
  have hgradient := hmild.bolNorm_genuine_spatialGradient_le_of_initial_regularity
    (d := d) (T := T) (b := beta) (c := beta) (beta0 := 2*beta)
    (beta := beta) (B₀ := Bsrc) (C := ENNReal.ofReal A) (M := N)
    f₀ hT hbeta hbeta (hbase T ⟨hT.le, le_rfl⟩) hcover ENNReal.ofReal_ne_top hN
    regularity le_rfl hqmeas hchar hqcap hnormN D hDactual
  exact ⟨q, D, hqjoint, hqfinite, hqoutside, hqinitial, hqcap, hqconv,
    hiter, hrate, hfixed, hchar, hspatial, hspatialB, htimePosition,
    hDjoint, hDoutside, hDinitial, hDcap, hDconv, hDrate, hDuniform, hDactual,
    hclassical, hmild, hnorm, hgradient⟩

end

end Boltzmann.Main
