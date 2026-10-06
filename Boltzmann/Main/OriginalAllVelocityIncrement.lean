module

public import Boltzmann.Main.TheoremOneFixedVelocityPreliminary
public import Boltzmann.Main.ReservedWeightFreeTransport
public import Boltzmann.Estimates.InitialAllVelocityIncrement
public import Boltzmann.Estimates.SpatialEssentialIncrementPropagation

/-!
# Original-source all-velocity spatial increment propagation

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189. The original JOINT initial density/actual Euclidean spatial
gradient bound supplies the initial increment modulus. Genuine original
Duhamel and a fixed positive Gaussian reserve supply the finite
all-velocity spatial-AE background amplitude. It is not replaced by the
phase-essential source amplitude at exceptional incoming velocities.

The reserved schedule has an actual positive decay and remains above
the unchanged target beta. Every generic premise of the proved increment
Gronwall comparison is discharged from the original source assumptions.
The resulting finite real coefficient is independent of time and shift.
The conclusion retains every velocity BEFORE the spatial AE event for
each admitted time and shift, including zero horizon. No common spatial
event, original-pointwise regularity, velocity continuity, ordinary
gradient norm, or complete (A.5) is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Estimates MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The actual original source provides the finite weighted background
cap at every velocity for the entire reserved schedule. No evolved
all-velocity cap or initial pointwise bound is added as a premise. -/
theorem theoremOneClassical_reserved_forall_velocity_ae_weighted_preliminary
    {d : ℕ} {beta T A B₀ : ℝ} {f : TimeDependentDensity d}
    (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hd : 2 ≤ d) (hcover : LatticeBallsCover d)
    (hbeta : 0 < beta) (hT : 0 ≤ T)
    (bound : maxwellianEssSupBound beta A f T)
    (regularity : Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B₀ f₀) :
    let C := ENNReal.ofReal B₀ + ENNReal.ofReal T *
      gaussianGainReserveCoefficient A (3 * beta / 2) (2 * beta) d
    C ≠ ⊤ ∧ ∀ t ∈ Icc 0 T, ∀ v : Boltzmann.Velocity d,
      ∀ᵐ x : Boltzmann.Position d ∂volume,
        maxwellianWeight (theoremOneReservedWeight beta T t) (x, v) * f t (x, v) ≤ C := by
  dsimp only
  have hgamma : 0 < 3 * beta / 2 := by linarith
  have hgap : 3 * beta / 2 < 2 * beta := by linarith
  have hinitial := regularity.weighted_density_le hcover
  have hzero := solution.forall_velocity_ae_position_maxwellian_le_of_essSup_of_initial_bound
    hd hgamma hgap bound hinitial 0 ⟨le_rfl, hT⟩
  refine ⟨hzero.1, ?_⟩
  intro t ht v
  have hactual := solution.forall_velocity_ae_position_maxwellian_le_of_essSup_of_initial_bound
    hd hgamma hgap bound hinitial t ht
  filter_upwards [hactual.2 v] with x hx
  exact (mul_le_mul'
    (maxwellianWeight_mono_beta
      ((theoremOneReservedWeight_properties hbeta hT).2.2.1 t ht).2.1 (x, v)) le_rfl).trans hx

/-- A shift- and time-independent comparison coefficient for the actual
all-velocity spatial increment, using the genuine preliminary amplitude. -/
def theoremOneAllVelocitySpatialIncrementCoefficient
    (beta T A B₀ : ℝ) (d : ℕ) : ℝ :=
  2 * max B₀ 0 * Real.exp ((1 + 2 *
    (collisionIncrementGaussianCoefficient beta
      (ENNReal.ofReal B₀ + ENNReal.ofReal T *
        gaussianGainReserveCoefficient A (3 * beta / 2) (2 * beta) d).toReal
      (beta / (2 * (T + 1))) d).toReal * Real.sqrt Real.pi) ^ 2 * T)

/-- The genuine real comparison coefficient is nonnegative. -/
theorem theoremOneAllVelocitySpatialIncrementCoefficient_nonneg
    (beta T A B₀ : ℝ) (d : ℕ) :
    0 ≤ theoremOneAllVelocitySpatialIncrementCoefficient beta T A B₀ d := by
  unfold theoremOneAllVelocitySpatialIncrementCoefficient
  exact mul_nonneg (mul_nonneg (by norm_num) (le_max_right B₀ 0)) (Real.exp_nonneg _)

/-- Every generic increment-comparison input is discharged from the
unchanged original source. The uniform coefficient does not depend on
the shift or target time, and the reserved weight stays literal. -/
theorem theoremOneClassical_reserved_spatialEssentialIncrement_le
    {d : ℕ} {beta T A B₀ : ℝ} {f : TimeDependentDensity d}
    (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hd : 2 ≤ d) (hcover : LatticeBallsCover d)
    (hbeta : 0 < beta) (hT : 0 ≤ T)
    (bound : maxwellianEssSupBound beta A f T)
    (regularity : Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B₀ f₀)
    (h : Boltzmann.Position d) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (⨆ v : Boltzmann.Velocity d, essSup (fun x : Boltzmann.Position d ↦
      maxwellianWeight (theoremOneReservedWeight beta T t) (x, v) *
        ENNReal.ofReal |spatialDensityIncrement (f t) h x v|) volume) ≤
      ENNReal.ofReal (theoremOneAllVelocitySpatialIncrementCoefficient beta T A B₀ d) *
        ENNReal.ofReal ‖h‖ := by
  have hp := theoremOneReservedWeight_properties hbeta hT
  obtain ⟨hC, hsource⟩ := theoremOneClassical_reserved_forall_velocity_ae_weighted_preliminary
    f₀ solution hd hcover hbeta hT bound regularity
  have hdecay : ∀ t ∈ paperSolutionTimeInterval T, ∀ s ∈ Ico 0 t,
      theoremOneReservedWeight beta T t - theoremOneReservedWeight beta T s ≤
        -((beta / (2 * (T + 1))) * (t - s)) := by
    intro t _ht s _hs
    rw [hp.2.2.2.2 s t]
    exact le_of_eq (by ring)
  have hweightzero : theoremOneReservedWeight beta T 0 ≤ 2 * beta := by
    rw [hp.2.1]
    linarith
  have hinitial := regularity.iSup_essSup_position_spatialDensityIncrement_le hcover hweightzero h
  have hinitial' : (⨆ v : Boltzmann.Velocity d, essSup (fun x : Boltzmann.Position d ↦
      maxwellianWeight (theoremOneReservedWeight beta T 0) (x, v) *
        ENNReal.ofReal |spatialDensityIncrement f₀ h x v|) volume) ≤
      ENNReal.ofReal (max B₀ 0) * ENNReal.ofReal ‖h‖ := by
    simpa only [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_zero] using hinitial
  have hactual :=
    solution.iSup_essSup_position_spatialDensityIncrement_le_exp_mul_norm_of_initial_bound
      hd hbeta hp.1 (le_max_right B₀ 0) (theoremOneReservedWeight beta T)
      hp.2.2.2.1.continuousOn (fun s hs ↦ (hp.2.2.1 s hs).1)
      hdecay hC hsource h hinitial' t ht
  apply hactual.trans
  apply mul_le_mul' _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  unfold theoremOneAllVelocitySpatialIncrementCoefficient
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (le_max_right B₀ 0))
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)

/-- At the original beta, every velocity has the actual spatial-AE
increment modulus derived from the original source, with one numerical
coefficient independent of admitted time and spatial shift. -/
theorem theoremOneClassical_forall_velocity_ae_position_spatialIncrement_modulus
    {d : ℕ} {beta T A B₀ : ℝ} {f : TimeDependentDensity d}
    (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hd : 2 ≤ d) (hcover : LatticeBallsCover d)
    (hbeta : 0 < beta) (hT : 0 ≤ T)
    (bound : maxwellianEssSupBound beta A f T)
    (regularity : Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B₀ f₀)
    (h : Boltzmann.Position d) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ v : Boltzmann.Velocity d, ∀ᵐ x : Boltzmann.Position d ∂volume,
      maxwellianWeight beta (x, v) * ENNReal.ofReal |spatialDensityIncrement (f t) h x v| ≤
        ENNReal.ofReal (theoremOneAllVelocitySpatialIncrementCoefficient beta T A B₀ d) *
          ENNReal.ofReal ‖h‖ := by
  have hactual := theoremOneClassical_reserved_spatialEssentialIncrement_le
    f₀ solution hd hcover hbeta hT bound regularity h ht
  have hweight := ((theoremOneReservedWeight_properties hbeta hT).2.2.1 t ht).1
  intro v
  filter_upwards [ENNReal.ae_le_essSup (fun x : Boltzmann.Position d ↦
    maxwellianWeight (theoremOneReservedWeight beta T t) (x, v) *
      ENNReal.ofReal |spatialDensityIncrement (f t) h x v|)] with x hx
  exact (mul_le_mul' (maxwellianWeight_mono_beta hweight (x, v)) le_rfl).trans
    (hx.trans ((le_iSup (fun u : Boltzmann.Velocity d ↦
      essSup (fun y : Boltzmann.Position d ↦
        maxwellianWeight (theoremOneReservedWeight beta T t) (y, u) *
          ENNReal.ofReal |spatialDensityIncrement (f t) h y u|) volume) v).trans hactual))

end

end Boltzmann.Main
