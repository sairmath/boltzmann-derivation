module

public import Boltzmann.Estimates.FixedVelocityGaussianCollision
public import Boltzmann.Estimates.FixedVelocityDuhamelIntegrability

/-!
# Original Duhamel formula at every fixed velocity and almost every position

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, equations (1.13)--(1.16) and the Duhamel formula (A.6).
The source dimension restriction `2 ≤ d` is explicit. The original finite
interval-classical solution and its literal closed physical time carrier
are retained; there is no representative replacement.

The genuine two-outgoing fixed-incoming null pullbacks give a gain bound
and a partner-frequency bound at every velocity on a source-AE position
event for each physical time. The actual finite incoming density factor
is retained in the loss bound. For a fixed incoming velocity, genuine
spatial translation and measurable time-position Fubini give these bounds
at almost every integration time for almost every terminal position.

Compact continuity of the original characteristic density then supplies
the needed finite incoming bound inside the separate gain/loss time-L1
theorem. That theorem proves actual time integrability BEFORE invoking
the original characteristic FTC. No incoming pointwise Gaussian bound,
one-sided-derivative shortcut, continuity of the collision operator,
spatial regularity, cover, finite ordinary norm, or assumed Duhamel/time-L1
premise is used. The position exception may depend on the chosen velocity
and target time; no common-all-velocity or common-all-time event is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {d : ℕ} {T : ℝ} {initial : NonnegativePhaseDensity d}
  {f : TimeDependentDensity d} {A b : ℝ}

private theorem measurableSet_imp_of_measurable_subtype
    {Ω : Type*} [MeasurableSpace Ω] {s : Set Ω} {P : Ω → Prop}
    (hs : MeasurableSet s) (hP : MeasurableSet {p : s | P p.1}) :
    MeasurableSet {p : Ω | p ∈ s → P p} := by
  have heq : {p : Ω | p ∈ s → P p} =
      (Subtype.val '' {p : s | ¬ P p.1})ᶜ := by
    ext p
    constructor
    · intro hp
      rintro ⟨q, hq, rfl⟩
      exact hq (hp q.2)
    · intro hp hps
      by_contra hn
      exact hp ⟨⟨p, hps⟩, hn, rfl⟩
  rw [heq]
  exact (MeasurableSet.subtype_image hs hP.compl).compl

private theorem measurableSet_characteristic_gain_loss_bound
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (t : ℝ) (v : Boltzmann.Velocity d) (G L : ℝ≥0∞) :
    MeasurableSet {p : ℝ × Boltzmann.Position d |
      p.1 ∈ paperSolutionTimeInterval T →
        collisionGain (f p.1) (freeTransport (p.1 - t) (p.2, v)).1 v ≤ G ∧
          collisionLoss (f p.1) (freeTransport (p.1 - t) (p.2, v)).1 v ≤
            f p.1 (freeTransport (p.1 - t) (p.2, v)) * L} := by
  let domain : Set (ℝ × Boltzmann.Position d) :=
    {p | p.1 ∈ paperSolutionTimeInterval T}
  have hdomain : MeasurableSet domain := measurableSet_Icc.preimage measurable_fst
  let coordinates := fun p : domain =>
    ((⟨p.1.1, p.2⟩ : {s : ℝ // s ∈ paperSolutionTimeInterval T}),
      freeTransport (p.1.1 - t) (p.1.2, v))
  have hc : Measurable coordinates := by
    unfold coordinates freeTransport
    fun_prop
  have hg : Measurable (fun p : domain =>
      collisionGain (f p.1.1) (freeTransport (p.1.1 - t) (p.1.2, v)).1 v) := by
    simpa only [coordinates, Function.comp_def, freeTransport_velocity] using
      solution.measurable_jointCollisionGain.comp hc
  have hl : Measurable (fun p : domain =>
      collisionLoss (f p.1.1) (freeTransport (p.1.1 - t) (p.1.2, v)).1 v) := by
    simpa only [coordinates, Function.comp_def, freeTransport_velocity] using
      solution.measurable_jointCollisionLoss.comp hc
  have hf : Measurable (fun p : domain =>
      f p.1.1 (freeTransport (p.1.1 - t) (p.1.2, v))) :=
    solution.measurable_jointDensity.comp hc
  have hgood : MeasurableSet {p : domain |
      collisionGain (f p.1.1) (freeTransport (p.1.1 - t) (p.1.2, v)).1 v ≤ G ∧
        collisionLoss (f p.1.1) (freeTransport (p.1.1 - t) (p.1.2, v)).1 v ≤
          f p.1.1 (freeTransport (p.1.1 - t) (p.1.2, v)) * L} :=
    (measurableSet_le hg measurable_const).inter
      (measurableSet_le hl (hf.mul_const L))
  exact measurableSet_imp_of_measurable_subtype hdomain hgood

/-- At every fixed incoming velocity, the actual source essential bound
gives the separate gain and incoming-density-times-frequency bounds at
AE position and AE integration time. No collision time-integrability
premise is used in this genuine measurable Fubini step. -/
theorem FiniteIntervalClassicalBoltzmannSolution.forall_velocity_ae_position_ae_gain_loss_bound_of_essSup
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hd : 2 ≤ d)
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d => maxwellianWeight b z * f s z)
        volume ≤ ENNReal.ofReal A)
    (t : ℝ) (ht : t ∈ paperSolutionTimeInterval T) (v : Boltzmann.Velocity d) :
    ∀ᵐ x : Boltzmann.Position d ∂volume,
      ∀ᵐ s : ℝ ∂volume.restrict (uIoc 0 t),
        collisionGain (f s) (freeTransport (s - t) (x, v)).1 v ≤
            gaussianCollisionMajorant A b v ∧
          collisionLoss (f s) (freeTransport (s - t) (x, v)).1 v ≤
            f s (freeTransport (s - t) (x, v)) * gaussianCollisionFrequencyMajorant A b v := by
  have each : ∀ s : ℝ, ∀ᵐ x : Boltzmann.Position d ∂volume,
      s ∈ paperSolutionTimeInterval T →
        collisionGain (f s) (freeTransport (s - t) (x, v)).1 v ≤
            gaussianCollisionMajorant A b v ∧
          collisionLoss (f s) (freeTransport (s - t) (x, v)).1 v ≤
            f s (freeTransport (s - t) (x, v)) * gaussianCollisionFrequencyMajorant A b v := by
    intro s
    by_cases hs : s ∈ paperSolutionTimeInterval T
    · have hposition :=
        ae_position_forall_velocity_collisionGain_and_lossFrequency_le_gaussianMajorants_of_essSup
          hd (bound s hs)
      have htranslated := (measurePreserving_add_right
        (volume : Measure (Boltzmann.Position d)) ((s - t) • v)).quasiMeasurePreserving.ae hposition
      filter_upwards [htranslated] with x hx
      intro _hs
      refine ⟨(hx v).1, ?_⟩
      rw [collisionLoss_eq_density_mul_frequency _ _ (solution.finite_on_interval s hs _)]
      exact mul_le_mul_right (hx v).2 _
    · exact Filter.Eventually.of_forall fun _ h => (hs h).elim
  have horder := (Measure.ae_ae_comm (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (Boltzmann.Position d)))
    (measurableSet_characteristic_gain_loss_bound solution t v
      (gaussianCollisionMajorant A b v) (gaussianCollisionFrequencyMajorant A b v))).mp
        (Filter.Eventually.of_forall each)
  filter_upwards [horder] with x hx
  filter_upwards [ae_restrict_of_ae hx,
    ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_uIoc] with s hs hst
  rw [uIoc_of_le ht.1] at hst
  exact hs ⟨hst.1.le, hst.2.trans ht.2⟩

/-- The original collision integrand is genuinely interval integrable at
every fixed velocity and almost every position. Positive Gaussian weight
supplies the two finite coefficients; compact characteristic continuity
supplies the incoming-density bound before the L1 conclusion. -/
theorem FiniteIntervalClassicalBoltzmannSolution.forall_velocity_ae_position_intervalIntegrable_duhamel_of_essSup
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hd : 2 ≤ d) (hb : 0 < b)
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d => maxwellianWeight b z * f s z)
        volume ≤ ENNReal.ofReal A)
    (t : ℝ) (ht : t ∈ paperSolutionTimeInterval T) (v : Boltzmann.Velocity d) :
    ∀ᵐ x : Boltzmann.Position d ∂volume,
      IntervalIntegrable
        (intervalDuhamelIntegrand T f solution.equation.collision_finite t (x, v)) volume 0 t := by
  filter_upwards
    [solution.forall_velocity_ae_position_ae_gain_loss_bound_of_essSup hd bound t ht v]
      with x hx
  exact solution.intervalIntegrable_duhamel_of_ae_gain_loss_bound t ht (x, v)
    (gaussianCollisionMajorant_ne_top A hb v) (gaussianCollisionFrequencyMajorant_ne_top A hb v)
    (hx.mono fun _ h => h.1) (hx.mono fun _ h => h.2)

/-- The actual original Duhamel identity now holds at every fixed velocity
and almost every position, after the preceding theorem has derived its
time-integrability premise. The target time is any admitted time, including zero. -/
theorem FiniteIntervalClassicalBoltzmannSolution.forall_velocity_ae_position_duhamel_of_essSup
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hd : 2 ≤ d) (hb : 0 < b)
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d => maxwellianWeight b z * f s z)
        volume ≤ ENNReal.ofReal A)
    (t : ℝ) (ht : t ∈ paperSolutionTimeInterval T) (v : Boltzmann.Velocity d) :
    ∀ᵐ x : Boltzmann.Position d ∂volume,
      (f t (x, v)).toReal = (transportDensity t initial (x, v)).toReal +
        ∫ s in (0 : ℝ)..t,
          intervalDuhamelIntegrand T f solution.equation.collision_finite t (x, v) s := by
  filter_upwards
    [solution.forall_velocity_ae_position_intervalIntegrable_duhamel_of_essSup hd hb bound t ht v]
      with x hx
  exact solution.equation.duhamel_of_intervalIntegrable t ht (x, v) hx

end

end Boltzmann.Kinetic
