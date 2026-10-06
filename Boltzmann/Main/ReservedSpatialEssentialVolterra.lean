module

public import Boltzmann.Main.TheoremOneFixedVelocityPreliminary
public import Boltzmann.Estimates.WeightedSpatialDuhamelSummation
public import Boltzmann.Main.ReservedWeightFreeTransport
public import Boltzmann.Estimates.ENNHalfSingularConversion

/-!
# Actual-source reserved-weight spatial-essential Volterra comparison

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189. The actual original solution, source essential bound at twice
beta, normalized initial datum, JOINT initial density/gradient bound,
and explicit literal lattice cover are retained. The auxiliary reserved
schedule remains above the unchanged final target beta.

Actual local Duhamel and measurable dyadic lattice/time summation yield
the extended weighted evolution inequality. The genuine fixed-reserve
source preliminary bound proves positive-scale finiteness and actual
half-singular time integrability BEFORE any real conversion.
On positive horizons the exact collision and free coefficients are finite.
The proved scalar comparison therefore gives a bound independent of the
auxiliary lattice scale; its scale-dependent preliminary constant is not
present in the final exponential estimate.

These are every-velocity spatial-essential density estimates, not an
ordinary Bol-norm identification, gradient propagation, or full (A.5).
No evolution inequality, norm finiteness, time integrability, or evolved
spatial/velocity regularity is supplied as a source premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Estimates MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The actual source supplies the extended weighted Volterra inequality
on the reserved schedule. Zero time and zero horizon are included here,
without assuming the collision coefficient finite at a zero horizon. -/
theorem theoremOneClassical_reserved_weightedSpatialEssential_volterra
    {d : ℕ} {beta T A B₀ lambda : ℝ} {f : TimeDependentDensity d}
    (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hd : 2 ≤ d) (hcover : LatticeBallsCover d)
    (hbeta : 0 < beta) (hT : 0 ≤ T)
    (hlambda : 0 ≤ lambda) (hlambdaone : lambda ≤ 1)
    (bound : maxwellianEssSupBound beta A f T)
    (regularity : Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B₀ f₀)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let N : ℝ → ℝ≥0∞ := fun s ↦ ∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k) *
      ⨆ v : Boltzmann.Velocity d, essSup
        (fun x : Boltzmann.Position d ↦
          bolIntegrand (theoremOneReservedWeight beta T s) (f s) (x, v))
        (volume.restrict {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})
    let K := weightedSpatialCollisionCoefficient beta A (beta / (2 * (T + 1))) T d
    let B := theoremOneFreeTransportCoefficient beta T d * ENNReal.ofReal B₀
    N t ≤ B + ∫⁻ s in Ioc 0 t, K * ENNReal.ofReal ((t - s) ^ (-1 / 2 : ℝ)) * N s := by
  dsimp only
  have hp := theoremOneReservedWeight_properties hbeta hT
  have hsource : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦
        maxwellianWeight (theoremOneReservedWeight beta T s) z * f s z)
        volume ≤ ENNReal.ofReal A :=
    fun _ hs ↦ theoremOneReservedWeight_essSup hbeta hT bound hs
  have hdecay : ∀ s ∈ Ioo 0 t,
      theoremOneReservedWeight beta T t - theoremOneReservedWeight beta T s ≤
        -((beta / (2 * (T + 1))) * (t - s)) := by
    intro s _hs
    rw [hp.2.2.2.2 s t]
    exact le_of_eq (by ring)
  have hactual := solution.tsum_weighted_iSup_essSup_position_duhamel_le
    hd hcover hbeta hp.1 hlambda hlambdaone hp.2.2.2.1.continuousOn
    (fun s hs ↦ (hp.2.2.1 s hs).1) hsource t ht (hp.2.2.1 t ht).1 hdecay
  apply hactual.trans
  apply add_le_add
    (theoremOneClassical_reserved_weightedSpatialEssential_freeTransport_le
      hcover hbeta hT hlambda f₀ regularity ht)
  norm_num

/-- On a positive horizon, actual-source preliminary finiteness and
half-singular time L1 justify the LOSSLESS real Volterra comparison.
Neither property nor the evolution inequality is an extra hypothesis. -/
theorem theoremOneClassical_reserved_weightedSpatialEssential_toReal_volterra_of_pos
    {d : ℕ} {beta T A B₀ lambda : ℝ} {f : TimeDependentDensity d}
    (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hd : 2 ≤ d) (hcover : LatticeBallsCover d)
    (hbeta : 0 < beta) (hT : 0 < T)
    (hlambda : 0 < lambda) (hlambdaone : lambda ≤ 1)
    (bound : maxwellianEssSupBound beta A f T)
    (regularity : Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B₀ f₀)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let N : ℝ → ℝ≥0∞ := fun s ↦ ∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k) *
      ⨆ v : Boltzmann.Velocity d, essSup
        (fun x : Boltzmann.Position d ↦
          bolIntegrand (theoremOneReservedWeight beta T s) (f s) (x, v))
        (volume.restrict {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})
    let K := weightedSpatialCollisionCoefficient beta A (beta / (2 * (T + 1))) T d
    let B := theoremOneFreeTransportCoefficient beta T d * ENNReal.ofReal B₀
    (N t).toReal ≤ B.toReal + K.toReal *
      ∫ s in (0 : ℝ)..t, (t - s) ^ (-1 / 2 : ℝ) * (N s).toReal := by
  dsimp only
  let N : ℝ → ℝ≥0∞ := fun s ↦ ∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k) *
      ⨆ v : Boltzmann.Velocity d, essSup
        (fun x : Boltzmann.Position d ↦
          bolIntegrand (theoremOneReservedWeight beta T s) (f s) (x, v))
        (volume.restrict {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})
  let K := weightedSpatialCollisionCoefficient beta A (beta / (2 * (T + 1))) T d
  let B := theoremOneFreeTransportCoefficient beta T d * ENNReal.ofReal B₀
  have hp := theoremOneReservedWeight_properties hbeta hT.le
  obtain ⟨_hmeas, hbounded, hintegrable⟩ :=
    theoremOneClassical_weightedSpatialEssential_preliminary
      f₀ solution hd hcover (by linarith : 0 < 3 * beta / 2)
      (by linarith : 3 * beta / 2 < 2 * beta) hT.le bound regularity
      (theoremOneReservedWeight beta T) hp.2.2.2.1.continuousOn
      (fun s hs ↦ (hp.2.2.1 s hs).2.1) lambda hlambda
  have hN : ∀ s ∈ Icc 0 T, N s ≠ ⊤ := fun s hs ↦ (hbounded s hs).2
  have hK : K ≠ ⊤ := weightedSpatialCollisionCoefficient_ne_top hbeta hp.1 hT
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top
    (theoremOneFreeTransportCoefficient_ne_top hbeta hT.le d) ENNReal.ofReal_ne_top
  have hactual : N t ≤ B + ∫⁻ s in Ioc 0 t,
      K * ENNReal.ofReal ((t - s) ^ (-1 / 2 : ℝ)) * N s :=
    theoremOneClassical_reserved_weightedSpatialEssential_volterra
      f₀ solution hd hcover hbeta hT.le hlambda.le hlambdaone bound regularity ht
  exact toReal_le_add_halfSingularIntegral_of_ennreal_le
    hK hN ht (hintegrable t ht) hB hactual

/-- Genuine scalar comparison gives a scale-INDEPENDENT exponential
bound for every positive auxiliary scale at most one. All measurable
preliminary bounds and the Volterra inequality are derived above from
the unchanged actual source, not postulated scalar inputs. -/
theorem theoremOneClassical_reserved_weightedSpatialEssential_toReal_le_exp_of_pos
    {d : ℕ} {beta T A B₀ lambda : ℝ} {f : TimeDependentDensity d}
    (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hd : 2 ≤ d) (hcover : LatticeBallsCover d)
    (hbeta : 0 < beta) (hT : 0 < T)
    (hlambda : 0 < lambda) (hlambdaone : lambda ≤ 1)
    (bound : maxwellianEssSupBound beta A f T)
    (regularity : Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B₀ f₀)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let N : ℝ → ℝ≥0∞ := fun s ↦ ∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k) *
      ⨆ v : Boltzmann.Velocity d, essSup
        (fun x : Boltzmann.Position d ↦
          bolIntegrand (theoremOneReservedWeight beta T s) (f s) (x, v))
        (volume.restrict {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})
    let K := weightedSpatialCollisionCoefficient beta A (beta / (2 * (T + 1))) T d
    let B := theoremOneFreeTransportCoefficient beta T d * ENNReal.ofReal B₀
    (N t).toReal ≤ 2 * B.toReal * Real.exp ((1 + 2 * K.toReal * Real.sqrt Real.pi) ^ 2 * t) := by
  dsimp only
  let N : ℝ → ℝ≥0∞ := fun s ↦ ∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k) *
      ⨆ v : Boltzmann.Velocity d, essSup
        (fun x : Boltzmann.Position d ↦
          bolIntegrand (theoremOneReservedWeight beta T s) (f s) (x, v))
        (volume.restrict {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})
  let K := weightedSpatialCollisionCoefficient beta A (beta / (2 * (T + 1))) T d
  let B := theoremOneFreeTransportCoefficient beta T d * ENNReal.ofReal B₀
  let C := ENNReal.ofReal B₀ + ENNReal.ofReal T *
    gaussianGainReserveCoefficient A (3 * beta / 2) (2 * beta) d
  let M : ℝ≥0∞ :=
    (∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k)) * C
  have hp := theoremOneReservedWeight_properties hbeta hT.le
  obtain ⟨hC, _hGaussian⟩ :=
    theoremOneClassical_forall_velocity_ae_position_gaussian_preliminary
      f₀ solution hd hcover (by linarith : 0 < 3 * beta / 2)
      (by linarith : 3 * beta / 2 < 2 * beta) hT.le bound regularity
  have hM : M ≠ ⊤ := ENNReal.mul_ne_top
    (summable_latticeExponentialWeight hlambda d).tsum_ofReal_ne_top hC
  obtain ⟨hmeas, hbounded, _hintegrable⟩ :=
    theoremOneClassical_weightedSpatialEssential_preliminary
      f₀ solution hd hcover (by linarith : 0 < 3 * beta / 2)
      (by linarith : 3 * beta / 2 < 2 * beta) hT.le bound regularity
      (theoremOneReservedWeight beta T) hp.2.2.2.1.continuousOn
      (fun s hs ↦ (hp.2.2.1 s hs).2.1) lambda hlambda
  have hw : AEStronglyMeasurable (fun s : ℝ ↦ (N s).toReal)
      (volume.restrict (Icc 0 T)) :=
    (aemeasurable_restrict_of_measurable_subtype measurableSet_Icc hmeas).aestronglyMeasurable
  have hbounds : ∀ s ∈ Icc 0 T, 0 ≤ (N s).toReal ∧ (N s).toReal ≤ M.toReal := by
    intro s hs
    exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono hM (hbounded s hs).1⟩
  have hvolterra : ∀ s ∈ Icc 0 T, (N s).toReal ≤ B.toReal + K.toReal *
      ∫ u in (0 : ℝ)..s, (s - u) ^ (-1 / 2 : ℝ) * (N u).toReal := by
    intro s hs
    exact theoremOneClassical_reserved_weightedSpatialEssential_toReal_volterra_of_pos
      f₀ solution hd hcover hbeta hT hlambda hlambdaone bound regularity hs
  exact le_two_mul_exp_of_nonneg_bounded_halfSingularVolterra hT.le
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg hw hbounds hvolterra t ht

end

end Boltzmann.Main
