module

public import Boltzmann.Main.CharacteristicUniformSpatialRepresentative
public import Boltzmann.Estimates.CommonParameterSpatialRepresentative
public import Boltzmann.Estimates.ClippedMaxwellianRepresentative
public import Boltzmann.Main.TheoremOneMassNormalization

/-!
# A jointly measurable candidate preserving every physical time slice

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189. The unchanged source assumptions first give one velocity-AE
event supporting weighted characteristic spatial representatives for
EVERY admitted time. The common-parameter selection theorem uses a
measurable null hull only in velocity; no time slice is discarded.

Actual joint characteristic measurability and normalized spatial averages
give the jointly measurable real representative. The genuine inverse
characteristic shear returns to physical coordinates. Clipping with the
explicit measurable decreasing weight gives a nonnegative finite density
on the literal closed time carrier, with an everywhere Gaussian bound and
the same uniform spatial Lipschitz constant. Each time slice is phase-AE
equal to the original solution and has unit mass. Physical collision
finiteness follows everywhere from positive Gaussian decay.

The conclusion is time/phase jointly measurable and EACH-time phase-AE
equal, not merely product-AE in time and phase. It does not identify the
original exceptional point values, assert characteristic derivatives for
the candidate, extend dynamics outside [0,T], or propagate an ordinary
Bol norm. No candidate equation or new evolved regularity is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Estimates MeasureTheory Set
open scoped NNReal ENNReal

noncomputable section

/-- The original source inputs produce a time/phase jointly measurable
finite Gaussian candidate, spatially Lipschitz in weighted real form at
every time and velocity, phase-AE equal to the original at EACH admitted
time, with unit mass and physical collision finiteness at every time. -/
theorem theoremOneClassical_exists_timeJoint_gaussian_spatialLipschitzRepresentative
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
        ∀ s, ∀ x : Boltzmann.Position d, ∀ v : Boltzmann.Velocity d,
          CollisionIntegralsFinite (g s) x v := by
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
  obtain ⟨R, hR, hRF, hRLip, _⟩ :=
    exists_measurable_spatialLipschitz_representative_forall_parameter
      (volume : Measure (Boltzmann.Velocity d)) hF hslices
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
  refine ⟨g, hg, hgeq, ?_, ?_, ?_, ?_, ?_⟩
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

end

end Boltzmann.Main
