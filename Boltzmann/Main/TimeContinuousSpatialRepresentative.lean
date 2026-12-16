module

public import Boltzmann.Main.CharacteristicUniformSpatialRepresentative
public import Boltzmann.Estimates.CommonVelocitySpatialRepresentative
public import Boltzmann.Estimates.LipschitzRepresentativeTimeContinuity
public import Boltzmann.Estimates.ClippedMaxwellianRepresentative
public import Boltzmann.Main.TheoremOneMassNormalization

/-!
# A spatial representative continuous along every characteristic

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189. The unchanged source assumptions supply one velocity event for
all characteristic-time spatial slices. The synchronized measurable null
hull is used for every admitted time: its complement supports each-time
spatial AE equality, and its velocities are set to zero at all positions
and times.

Uniform spatial Lipschitz control and original characteristic continuity
then prove continuity of the selected representative at every position.
This uses a countable sequence of spatial AE equalities, not an
uncountable intersection or any velocity regularity. True inverse shear
and continuous variable-weight clipping give actual candidate
characteristic continuity, including at the closed-time endpoints.

All seven existing candidate properties are retained: joint
measurability, EACH-time phase AE equality, unit mass, finite values,
pointwise Gaussian decay, all-velocity weighted spatial Lipschitz
control, and physical collision finiteness everywhere. The conclusion
adds every-characteristic time continuity only. It does not assert a
candidate equation, identify original exceptional values, propagate an
ordinary Bol norm, or extend dynamics outside the physical interval.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Estimates MeasureTheory Set
open scoped NNReal ENNReal

noncomputable section

/-- The actual source inputs produce a jointly measurable Gaussian candidate
with all seven established spatial representative properties and continuous
real density along EVERY characteristic on the exact closed time carrier. -/
theorem theoremOneClassical_exists_timeContinuous_gaussian_spatialLipschitzRepresentative
    {d : ℕ} {beta T A B₀ : ℝ} {f : TimeDependentDensity d}
    (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hcover : LatticeBallsCover d) (hbeta : 0 < beta) (hT : 0 ≤ T)
    (bound : maxwellianEssSupBound beta A f T)
    (regularity : Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B₀ f₀) :
    ∃ g : {s : ℝ // s ∈ Icc 0 T} → NonnegativePhaseDensity d,
      Measurable (fun p : {s : ℝ // s ∈ Icc 0 T} × Boltzmann.PhasePoint d ↦ g p.1 p.2) ∧
        (∀ s, g s =ᵐ[volume] f s.1) ∧
        (∀ s, totalMass (g s) = 1) ∧
        (∀ s, ∀ z : Boltzmann.PhasePoint d, g s z ≠ ⊤) ∧
        (∀ s, ∀ z : Boltzmann.PhasePoint d, g s z ≤ ENNReal.ofReal A *
          ENNReal.ofReal (Real.exp (-theoremOneDecreasingWeight beta T s.1 * ‖z.2‖ ^ 2))) ∧
        (∀ s, ∀ v : Boltzmann.Velocity d,
          LipschitzWith (Real.toNNReal (2 * max B₀ 0 *
            Real.exp ((1 + 2 *
              (collisionIncrementGaussianCoefficient beta A (beta / (T + 1)) d).toReal *
                Real.sqrt Real.pi) ^ 2 * T)))
            (fun x : Boltzmann.Position d ↦
              Real.exp (theoremOneDecreasingWeight beta T s.1 * ‖v‖ ^ 2) *
                (g s (x, v)).toReal)) ∧
        (∀ s, ∀ x : Boltzmann.Position d, ∀ v : Boltzmann.Velocity d,
          CollisionIntegralsFinite (g s) x v) ∧
        ∀ w : Boltzmann.PhasePoint d,
          Continuous (fun s : {s : ℝ // s ∈ Icc 0 T} ↦
            (g s (freeTransport s.1 w)).toReal) := by
  let I := {s : ℝ // s ∈ Icc 0 T}
  let K : ℝ≥0 := Real.toNNReal (2 * max B₀ 0 *
    Real.exp ((1 + 2 *
      (collisionIncrementGaussianCoefficient beta A (beta / (T + 1)) d).toReal *
        Real.sqrt Real.pi) ^ 2 * T))
  let F : Boltzmann.Position d × (I × Boltzmann.Velocity d) → ℝ := fun p ↦
    Real.exp (theoremOneDecreasingWeight beta T p.2.1.1 * ‖p.2.2‖ ^ 2) *
      (f p.2.1.1 (freeTransport p.2.1.1 (p.1, p.2.2))).toReal
  have hm : Measurable (fun p : Boltzmann.Position d × (I × Boltzmann.Velocity d) ↦
      (p.2.1, (p.1, p.2.2))) :=
    measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd)
  have hweight : Measurable (fun p : Boltzmann.Position d × (I × Boltzmann.Velocity d) ↦
      Real.exp (theoremOneDecreasingWeight beta T p.2.1.1 * ‖p.2.2‖ ^ 2)) := by
    dsimp only [I]
    unfold theoremOneDecreasingWeight
    fun_prop
  have hF : Measurable F := hweight.mul (solution.measurable_characteristicRealDensity.comp hm)
  have hslices : ∀ᵐ v : Boltzmann.Velocity d ∂volume, ∀ s : I,
      ∃ R : Boltzmann.Position d → ℝ,
        LipschitzWith K R ∧ R =ᵐ[volume] (fun x : Boltzmann.Position d ↦ F (x, (s, v))) :=
    (theoremOneClassical_ae_velocity_forall_time_existsUnique_characteristic_spatialLipschitzRepresentative
      f₀ solution hcover hbeta hT bound regularity).mono fun _ hv s ↦ (hv s).exists
  obtain ⟨R, hR, _, hRF, hRLip, N, _, _, houtside, hzero⟩ :=
    exists_measurable_spatialLipschitz_representative_common_velocity
      (volume : Measure (Boltzmann.Velocity d)) hF hslices
  have hFcontinuous (x : Boltzmann.Position d) (v : Boltzmann.Velocity d) :
      Continuous (fun s : I ↦ F (x, (s, v))) := by
    have hw : Continuous (fun s : I ↦
        Real.exp (theoremOneDecreasingWeight beta T s.1 * ‖v‖ ^ 2)) := by
      unfold theoremOneDecreasingWeight
      fun_prop
    exact hw.mul (solution.equation.characteristic_continuousOn (x, v)).domRestrict
  have hRcontinuous (x : Boltzmann.Position d) (v : Boltzmann.Velocity d) :
      Continuous (fun s : I ↦ R (x, (s, v))) := by
    by_cases hv : v ∈ N
    · have heq : (fun s : I ↦ R (x, (s, v))) = fun _ : I ↦ (0 : ℝ) :=
        funext fun s ↦ hzero v hv s x
      rw [heq]
      exact continuous_const
    · exact continuous_parameter_of_ae_eq_uniform_spatial_lipschitz
        (fun s ↦ hRLip s v) (fun s ↦ houtside v hv s)
        (Filter.Eventually.of_forall fun y ↦ hFcontinuous y v) x
  let G : I × Boltzmann.PhasePoint d → ℝ := fun p ↦
    R (p.2.1 - p.1.1 • p.2.2, (p.1, p.2.2))
  have hshear : Measurable (fun p : I × Boltzmann.PhasePoint d ↦
      (p.2.1 - p.1.1 • p.2.2, (p.1, p.2.2))) := by
    dsimp only [I]
    fun_prop
  have hG : Measurable G := hR.comp hshear
  have hGF (s : I) : (fun z : Boltzmann.PhasePoint d ↦ G (s, z)) =ᵐ[volume]
      (fun z : Boltzmann.PhasePoint d ↦
        Real.exp (theoremOneDecreasingWeight beta T s.1 * ‖z.2‖ ^ 2) * (f s.1 z).toReal) := by
    have hraw := hRF s
    rw [← Boltzmann.phasePoint_volume_eq_prod d] at hraw
    have hback := (measurePreserving_freeTransport (-s.1)).quasiMeasurePreserving.ae hraw
    filter_upwards [hback] with z hz
    change R ((freeTransport (-s.1) z).1, (s, (freeTransport (-s.1) z).2)) =
      Real.exp (theoremOneDecreasingWeight beta T s.1 * ‖(freeTransport (-s.1) z).2‖ ^ 2) *
        (f s.1 (freeTransport s.1 (freeTransport (-s.1) z))).toReal at hz
    rw [← freeTransport_add, add_neg_cancel, freeTransport_zero] at hz
    simpa only [G, freeTransport, neg_smul, sub_eq_add_neg] using hz
  have hGLip (s : I) (v : Boltzmann.Velocity d) :
      LipschitzWith K (fun x : Boltzmann.Position d ↦ G (s, (x, v))) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [G, dist_sub_right] using
      (hRLip s v).dist_le_mul (x - s.1 • v) (y - s.1 • v)
  let g : I → NonnegativePhaseDensity d := fun s ↦
    clippedMaxwellianDensity (theoremOneDecreasingWeight beta T s.1) A (fun z ↦ G (s, z))
  have hg : Measurable (fun p : I × Boltzmann.PhasePoint d ↦ g p.1 p.2) := by
    change Measurable (fun p : I × Boltzmann.PhasePoint d ↦ ENNReal.ofReal
      (Real.exp (-theoremOneDecreasingWeight beta T p.1.1 * ‖p.2.2‖ ^ 2) *
        max 0 (min (max A 0) (G p))))
    have hw : Measurable (fun p : I × Boltzmann.PhasePoint d ↦
        Real.exp (-theoremOneDecreasingWeight beta T p.1.1 * ‖p.2.2‖ ^ 2)) := by
      dsimp only [I]
      unfold theoremOneDecreasingWeight
      fun_prop
    exact (hw.mul (measurable_const.max (measurable_const.min hG))).ennreal_ofReal
  have hgeq (s : I) : g s =ᵐ[volume] f s.1 :=
    clippedMaxwellianDensity_ae_eq (hGF s)
      (theoremOneDecreasingWeight_essSup hbeta hT bound s.2)
  refine ⟨g, hg, hgeq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    calc
      _ = totalMass (f s.1) := lintegral_congr_ae (hgeq s)
      _ = 1 := theoremOneClassical_totalMass_eq_one f₀ solution hbeta bound s.2
  · intro s z
    exact clippedMaxwellianDensity_ne_top _ A _ z
  · intro s z
    exact clippedMaxwellianDensity_le_gaussian _ A _ z
  · intro s v
    exact lipschitzWith_weighted_clippedMaxwellianDensity _ A (hGLip s) v
  · intro s x v
    have hb : 0 < theoremOneDecreasingWeight beta T s.1 := hbeta.trans_le
      ((theoremOneDecreasingWeight_properties hbeta hT).2.2.1 s.1 s.2).1
    exact collisionIntegralsFinite_clippedMaxwellianDensity hb A _ x v
  · intro w
    have hidentity (s : I) :
        (g s (freeTransport s.1 w)).toReal =
          Real.exp (-theoremOneDecreasingWeight beta T s.1 * ‖w.2‖ ^ 2) *
            max 0 (min (max A 0) (R (w.1, (s, w.2)))) := by
      dsimp only [g, clippedMaxwellianDensity, G, freeTransport]
      rw [ENNReal.toReal_ofReal (by positivity)]
      simp only [add_sub_cancel_right]
    have hw : Continuous (fun s : I ↦
        Real.exp (-theoremOneDecreasingWeight beta T s.1 * ‖w.2‖ ^ 2)) := by
      unfold theoremOneDecreasingWeight
      fun_prop
    apply (hw.mul (continuous_const.max
      (continuous_const.min (hRcontinuous w.1 w.2)))).congr
    intro s
    exact (hidentity s).symm

end

end Boltzmann.Main
