module

public import Boltzmann.Main.ActualClassicalGradientRepresentative
public import Boltzmann.Main.SameRepresentativeReservedGaussian
public import Boltzmann.Main.SameRepresentativeReservedNorm
public import Boltzmann.Estimates.MildSolutionUniqueness

/-!
# Original-source uniqueness through the specified continuous representatives

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and 188--189,
the original equation (1.13), source assumptions (1.16)--(1.17), and actual
Duhamel/half-singular comparison (A.6)--(A.10).

For TWO original finite interval-classical solutions with the SAME initial
probability density, each specified representative retains its own genuine
mild equation, spatial continuity, every-velocity spatial-AE equality and
characteristic continuity. The proved original-source reserve supplies both
actual pointwise Gaussian caps and finite ordinary norms along the SAME
reserved schedule. These are derived comparison-class facts, not additional
norm or Gaussian hypotheses. The genuine two-mild-solution comparison then
gives pointwise equality of these specified representatives on the full
closed interval, including zero horizon.

The final theorem takes ONLY the unchanged original source hypotheses. It
constructs a representative for each solution exactly once, rebuilds each
actual mild record from THAT witness's retained initial/L1/Duhamel fields,
and applies the specified-representative comparison. Equality is transferred
back to the ORIGINAL densities separately at EACH time and EVERY velocity,
on their genuine spatial-AE equality events. No equality at original
exceptional positions, uncountable AE intersection, ordinary-norm AE
invariance, everywhere spatial derivative, or general solution-class
equivalence is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Estimates MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The specified actual representatives of two same-initial original-source
solutions coincide pointwise. All Gaussian and finite ordinary comparison
norms are derived from the original source and exact representation fields. -/
theorem theoremOneClassical_sameRepresentatives_eq_on_interval
    {d : ℕ} {beta T A B₀ : ℝ} {f g qF qG : TimeDependentDensity d}
    (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (solutionF : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (solutionG : FiniteIntervalClassicalBoltzmannSolution T f₀ g)
    (hd : 2 ≤ d) (hcover : LatticeBallsCover d)
    (hbeta : 0 < beta) (hT : 0 ≤ T)
    (boundF : maxwellianEssSupBound beta A f T)
    (boundG : maxwellianEssSupBound beta A g T)
    (regularity : Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B₀ f₀)
    (mildF : IntervalMildBoltzmannSolution T f₀ qF)
    (mildG : IntervalMildBoltzmannSolution T f₀ qG)
    (hqF : ∀ s ∈ paperSolutionTimeInterval T, Measurable (qF s))
    (hqG : ∀ s ∈ paperSolutionTimeInterval T, Measurable (qG s))
    (spatialF : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Boltzmann.Velocity d,
      Continuous (fun x : Boltzmann.Position d ↦ qF s (x, v)))
    (spatialG : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Boltzmann.Velocity d,
      Continuous (fun x : Boltzmann.Position d ↦ qG s (x, v)))
    (equalF : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Boltzmann.Velocity d,
      ∀ᵐ x : Boltzmann.Position d ∂volume, qF s (x, v) = f s (x, v))
    (equalG : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Boltzmann.Velocity d,
      ∀ᵐ x : Boltzmann.Position d ∂volume, qG s (x, v) = g s (x, v))
    (charF : ∀ w : Boltzmann.PhasePoint d,
      ContinuousOn (fun s : ℝ ↦ (qF s (freeTransport s w)).toReal) (paperSolutionTimeInterval T))
    (charG : ∀ w : Boltzmann.PhasePoint d,
      ContinuousOn (fun s : ℝ ↦ (qG s (freeTransport s w)).toReal) (paperSolutionTimeInterval T)) :
    ∀ t ∈ paperSolutionTimeInterval T, ∀ z : Boltzmann.PhasePoint d, qF t z = qG t z := by
  let eta := theoremOneReservedWeight beta T
  let c := beta / (2 * (T + 1))
  let C := ENNReal.ofReal B₀ + ENNReal.ofReal T *
    gaussianGainReserveCoefficient A (3 * beta / 2) (2 * beta) d
  let M := theoremOneSpatialEssentialDensityCoefficient beta T A B₀ d
  have hp := theoremOneReservedWeight_properties hbeta hT
  have hcapF := theoremOneClassical_sameRepresentative_pointwise_gaussian_preliminary
    f₀ solutionF hd hcover (gamma := 3 * beta / 2) (by positivity) (by linarith)
    hT boundF regularity spatialF equalF
  have hcapG := theoremOneClassical_sameRepresentative_pointwise_gaussian_preliminary
    f₀ solutionG hd hcover (gamma := 3 * beta / 2) (by positivity) (by linarith)
    hT boundG regularity spatialG equalG
  have hC : C ≠ ⊤ := hcapF.1
  have hsource {q : TimeDependentDensity d}
      (hcap : ∀ s ∈ paperSolutionTimeInterval T, ∀ z : Boltzmann.PhasePoint d,
        q s z ≤ ENNReal.ofReal C.toReal *
          ENNReal.ofReal (Real.exp (-(3 * beta / 2) * ‖z.2‖ ^ 2))) :
      ∀ s ∈ paperSolutionTimeInterval T, ∀ z : Boltzmann.PhasePoint d,
        q s z ≤ C * ENNReal.ofReal (Real.exp (-eta s * ‖z.2‖ ^ 2)) := by
    intro s hs z
    have hb := hcap s hs z
    rw [ENNReal.ofReal_toReal hC] at hb
    apply hb.trans
    apply mul_le_mul' le_rfl
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (hp.2.2.1 s hs).2.1) (sq_nonneg _)
  have hsourceF := hsource hcapF.2
  have hsourceG := hsource hcapG.2
  have hfiniteF (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T) (z : Boltzmann.PhasePoint d) :
      qF s z ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) (hsourceF s hs z)
  have hfiniteG (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T) (z : Boltzmann.PhasePoint d) :
      qG s z ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) (hsourceG s hs z)
  have hrealF : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Boltzmann.Velocity d,
      Continuous (fun x : Boltzmann.Position d ↦ (qF s (x, v)).toReal) := by
    intro s hs v
    exact ENNReal.continuousOn_toReal.comp_continuous (spatialF s hs v)
      (fun x ↦ hfiniteF s hs (x, v))
  have hrealG : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Boltzmann.Velocity d,
      Continuous (fun x : Boltzmann.Position d ↦ (qG s (x, v)).toReal) := by
    intro s hs v
    exact ENNReal.continuousOn_toReal.comp_continuous (spatialG s hs v)
      (fun x ↦ hfiniteG s hs (x, v))
  have hM : M ≠ ⊤ := theoremOneSpatialEssentialDensityCoefficient_ne_top beta T A B₀ d
  have hnormF : ∀ s ∈ paperSolutionTimeInterval T, bolNorm (eta s) (qF s) ≤ M := by
    intro s hs
    exact (theoremOneClassical_sameRepresentative_reserved_bolNorm_le_and_ne_top
      f₀ solutionF hd hcover hbeta hT boundF regularity hs (qF s) (spatialF s hs) (equalF s hs)).1
  have hnormG : ∀ s ∈ paperSolutionTimeInterval T, bolNorm (eta s) (qG s) ≤ M := by
    intro s hs
    exact (theoremOneClassical_sameRepresentative_reserved_bolNorm_le_and_ne_top
      f₀ solutionG hd hcover hbeta hT boundG regularity hs (qG s) (spatialG s hs) (equalG s hs)).1
  have hdecay : ∀ t ∈ paperSolutionTimeInterval T, ∀ s ∈ Ioo 0 t,
      eta t - eta s ≤ -(c * (t - s)) := by
    intro t _ s _
    rw [hp.2.2.2.2 s t]
    exact le_of_eq (by ring)
  exact mildF.eq_on_interval_of_finite_bolNorm_gaussian
    (betaBase := beta) (c := c) (eta := eta) (C := C) (Mf := M) (Mg := M)
    mildG hT hbeta hp.1 hC hM hM hcover hqF hqG hp.2.2.2.1.continuousOn
    hrealF hrealG charF charG hsourceF hsourceG hnormF hnormG
    (fun t ht ↦ (hp.2.2.1 t ht).1) hdecay

/-- Two original finite interval-classical solutions with the same initial
law and original source bounds agree at EACH admitted time and EVERY fixed
velocity, for spatial-AE positions. Exceptional original values are not
changed or asserted equal. No representative hypotheses remain. -/
theorem theoremOneClassical_forall_velocity_ae_position_eq
    {d : ℕ} {beta T A B₀ : ℝ} {f g : TimeDependentDensity d}
    (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (solutionF : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (solutionG : FiniteIntervalClassicalBoltzmannSolution T f₀ g)
    (hd : 2 ≤ d) (hcover : LatticeBallsCover d)
    (hbeta : 0 < beta) (hT : 0 ≤ T)
    (boundF : maxwellianEssSupBound beta A f T)
    (boundG : maxwellianEssSupBound beta A g T)
    (regularity : Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B₀ f₀) :
    ∀ t ∈ paperSolutionTimeInterval T, ∀ v : Boltzmann.Velocity d,
      ∀ᵐ x : Boltzmann.Position d ∂volume, f t (x, v) = g t (x, v) := by
  obtain ⟨_, qF, finiteF, hFjoint, hFprops, hFchar, hFinitial, hFduhamel, _⟩ :=
    theoremOneClassical_exists_classical_gradient_allVelocity_bolRepresentative
      f₀ solutionF hd hcover hbeta hT boundF regularity
  obtain ⟨_, qG, finiteG, hGjoint, hGprops, hGchar, hGinitial, hGduhamel, _⟩ :=
    theoremOneClassical_exists_classical_gradient_allVelocity_bolRepresentative
      f₀ solutionG hd hcover hbeta hT boundG regularity
  have hFmeas (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T) : Measurable (qF s) :=
    hFjoint.comp ((measurable_const : Measurable (fun _ : Boltzmann.PhasePoint d ↦
      (⟨s, hs⟩ : {s : ℝ // s ∈ paperSolutionTimeInterval T}))).prodMk measurable_id)
  have hGmeas (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T) : Measurable (qG s) :=
    hGjoint.comp ((measurable_const : Measurable (fun _ : Boltzmann.PhasePoint d ↦
      (⟨s, hs⟩ : {s : ℝ // s ∈ paperSolutionTimeInterval T}))).prodMk measurable_id)
  let mildF : IntervalMildBoltzmannSolution T f₀ qF := {
    collision_finite := finiteF
    initial_eq := hFinitial
    integrand_intervalIntegrable := fun t ht z ↦ (hFduhamel t ht z.2 z.1).1
    duhamel := fun t ht z ↦ (hFduhamel t ht z.2 z.1).2 }
  let mildG : IntervalMildBoltzmannSolution T f₀ qG := {
    collision_finite := finiteG
    initial_eq := hGinitial
    integrand_intervalIntegrable := fun t ht z ↦ (hGduhamel t ht z.2 z.1).1
    duhamel := fun t ht z ↦ (hGduhamel t ht z.2 z.1).2 }
  have heq := theoremOneClassical_sameRepresentatives_eq_on_interval
    f₀ solutionF solutionG hd hcover hbeta hT boundF boundG regularity mildF mildG hFmeas hGmeas
    (fun s hs ↦ (hFprops s hs).2.1) (fun s hs ↦ (hGprops s hs).2.1)
    (fun s hs ↦ (hFprops s hs).2.2.1) (fun s hs ↦ (hGprops s hs).2.2.1) hFchar hGchar
  intro t ht v
  filter_upwards [(hFprops t ht).2.2.1 v, (hGprops t ht).2.2.1 v] with x hxF hxG
  exact hxF.symm.trans ((heq t ht (x, v)).trans hxG)

end

end Boltzmann.Main
