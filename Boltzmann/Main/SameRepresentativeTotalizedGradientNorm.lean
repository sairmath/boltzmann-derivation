module

public import Boltzmann.Main.ClosedHorizonIncrementPropagation
public import Boltzmann.Estimates.CoordinateQuotientBolControl
public import Boltzmann.Estimates.TotalizedSpatialGradientBolBound

/-!
# Original-source ordinary totalized-gradient norm for the same representative

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, exact norm (1.15), JOINT initial bound (1.17), and the gradient
discussion after (A.10).

The already proved actual small-shift propagation supplies normalized
coordinate-quotient bounds for the SPECIFIED density at the ORIGINAL
target beta. Exact real normalization, coordinate derivative convergence
at differentiability points, zero value of mathlib's literal totalized
gradient elsewhere, and genuine lower-limit Fatou give a finite ordinary
gradient-function norm. The finite-dimensional cost is explicitly d.

This is a norm theorem for the literal TOTALIZED gradient, not a proof
that every spatial point is differentiable. Existing EACH-time EACH-v
spatial-AE genuine-gradient witnesses remain separate. No ordinary norm
is transferred to the canonical limsup field at nondifferentiability
points. No new gradient definition, density representative, velocity mask,
AE-invariance of ordinary suprema or upper-limsup Fatou rule is used.

The density and this gradient-function norm also have a joint finite
bound. This does not discharge the paper's general solution-class
convention or an everywhere-classical interpretation of (A.5), and does
not prove the differentiated collision equation or Theorem 1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Estimates Boltzmann.Statistical MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- From the unchanged original source and already constructed SAME-q fields,
the literal totalized spatial gradient has a uniformly bounded, genuinely
finite ordinary Bol norm. Everywhere differentiability is NOT asserted. -/
theorem theoremOneClassical_sameRepresentative_totalizedGradient_bolNorm_le_and_ne_top
    {d : ℕ} {beta T A B₀ : ℝ} {f q : TimeDependentDensity d}
    (f₀ : OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hd : 2 ≤ d) (hcover : LatticeBallsCover d)
    (hbeta : 0 < beta) (hT : 0 ≤ T)
    (bound : maxwellianEssSupBound beta A f T)
    (regularity : TheoremOneClassicalInitialRegularity beta B₀ f₀)
    (mild : IntervalMildBoltzmannSolution T f₀ q)
    (hq : ∀ s ∈ paperSolutionTimeInterval T, Measurable (q s))
    (spatial : ∀ s ∈ Icc 0 T, ∀ v : Boltzmann.Velocity d,
      Continuous (fun x : Boltzmann.Position d ↦ q s (x, v)))
    (equal : ∀ s ∈ Icc 0 T, ∀ v : Boltzmann.Velocity d,
      ∀ᵐ x : Boltzmann.Position d ∂volume, q s (x, v) = f s (x, v))
    (hchar : ∀ w : Boltzmann.PhasePoint d,
      ContinuousOn (fun s : ℝ ↦ (q s (freeTransport s w)).toReal)
        (paperSolutionTimeInterval T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    bolNorm beta (fun z : Boltzmann.PhasePoint d ↦ ENNReal.ofReal
        ‖gradient (fun x : Boltzmann.Position d ↦ (q t (x, z.2)).toReal) z.1‖) ≤
      (d : ℝ≥0∞) * theoremOneSpatialIncrementBolCoefficient beta T A B₀ d ∧
    bolNorm beta (fun z : Boltzmann.PhasePoint d ↦ ENNReal.ofReal
        ‖gradient (fun x : Boltzmann.Position d ↦ (q t (x, z.2)).toReal) z.1‖) ≠ ⊤ := by
  let F : Boltzmann.PhasePoint d → ℝ := fun z ↦ (q t z).toReal
  let B := theoremOneSpatialIncrementBolCoefficient beta T A B₀ d
  have hincrement : ∀ h : Boltzmann.Position d, ‖h‖ ≤ 1 →
      bolNorm beta (fun z : Boltzmann.PhasePoint d ↦
        ENNReal.ofReal |F (z.1 + h, z.2) - F z|) ≤ ENNReal.ofReal ‖h‖ * B := by
    intro h hh
    exact theoremOneClassical_sameRepresentative_beta_increment_le_of_nonneg
      f₀ solution hd hcover hbeta hT bound regularity mild hq spatial equal hchar h hh ht
  have hquot : ∀ i : Fin d, ∀ n : ℕ, bolNorm beta (fun z ↦
      ENNReal.ofReal |spatialCoordinateDifferenceQuotient F i n z|) ≤ B := by
    intro i n
    exact bolNorm_spatialCoordinateDifferenceQuotient_le_of_smallShift_bound
      (beta := beta) (B := B) F hincrement i n
  exact ⟨bolNorm_totalized_spatialGradient_le_dim_mul_of_quotient_bound
      (beta := beta) (F := F) (B := B) hquot,
    bolNorm_totalized_spatialGradient_ne_top_of_quotient_bound
      (beta := beta) (F := F) (B := B)
      (theoremOneSpatialIncrementBolCoefficient_ne_top beta T A B₀ d) hquot⟩

/-- The SAME density and its literal totalized-gradient function obey a joint
finite ordinary-norm bound. This is not an everywhere HasGradientAt claim
or a replacement of an opaque legacy gradient-bound predicate. -/
theorem theoremOneClassical_sameRepresentative_totalized_jointBolNorm_le_and_ne_top
    {d : ℕ} {beta T A B₀ : ℝ} {f q : TimeDependentDensity d}
    (f₀ : OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hd : 2 ≤ d) (hcover : LatticeBallsCover d)
    (hbeta : 0 < beta) (hT : 0 ≤ T)
    (bound : maxwellianEssSupBound beta A f T)
    (regularity : TheoremOneClassicalInitialRegularity beta B₀ f₀)
    (mild : IntervalMildBoltzmannSolution T f₀ q)
    (hq : ∀ s ∈ paperSolutionTimeInterval T, Measurable (q s))
    (spatial : ∀ s ∈ Icc 0 T, ∀ v : Boltzmann.Velocity d,
      Continuous (fun x : Boltzmann.Position d ↦ q s (x, v)))
    (equal : ∀ s ∈ Icc 0 T, ∀ v : Boltzmann.Velocity d,
      ∀ᵐ x : Boltzmann.Position d ∂volume, q s (x, v) = f s (x, v))
    (hchar : ∀ w : Boltzmann.PhasePoint d,
      ContinuousOn (fun s : ℝ ↦ (q s (freeTransport s w)).toReal)
        (paperSolutionTimeInterval T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let J := bolNorm beta (q t) +
      bolNorm beta (fun z : Boltzmann.PhasePoint d ↦ ENNReal.ofReal
        ‖gradient (fun x : Boltzmann.Position d ↦ (q t (x, z.2)).toReal) z.1‖)
    J ≤ theoremOneSpatialEssentialDensityCoefficient beta T A B₀ d +
      (d : ℝ≥0∞) * theoremOneSpatialIncrementBolCoefficient beta T A B₀ d ∧ J ≠ ⊤ := by
  have hgrad := theoremOneClassical_sameRepresentative_totalizedGradient_bolNorm_le_and_ne_top
    f₀ solution hd hcover hbeta hT bound regularity mild hq spatial equal hchar ht
  have hdensity := theoremOneClassical_bolNorm_continuous_representative_le_and_ne_top
    f₀ solution hd hcover hbeta hT bound regularity ht (q t) (spatial t ht) (equal t ht)
  exact ⟨add_le_add hdensity.1 hgrad.1, ENNReal.add_ne_top.mpr ⟨hdensity.2, hgrad.2⟩⟩

end

end Boltzmann.Main
