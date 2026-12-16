module

public import Boltzmann.Estimates.WeightedGainMass
public import Boltzmann.Estimates.SpatialMassWeight
public import Boltzmann.Estimates.SpatialWeightedMass

/-!
# Uniform spatially weighted gain under free-transport shifts

Source context: locked arXiv:2408.07818v3, complete Definition 1.4 and
Theorem 1, printed pages 5--7, and Proposition A.1 with its complete proof,
pages 188--189. These are implementation localization estimates for the
actual gain term in (A.6), not a spatial mass propagation theorem.

The existing spatial weight shift estimate is first dominated by one
exponential velocity weight depending only on the displacement bound T.
Tonelli and the proved AE-position gain estimate then give a coefficient
independent of the permitted scale a and displacement r. The exact
measure-preserving free-transport substitution also gives the formula
with gain evaluated on the characteristic itself.

The actual density, spatial weight, positive collision kernel, phase
volume, and unnormalized full-sphere measure are retained. No weighted
mass identity, global unweighted mass-finiteness, or desired gain bound
is assumed. No time propagation or Gronwall conclusion is asserted.
-/

@[expose] public section

namespace Boltzmann.Kinetic

open MeasureTheory Boltzmann.HardSphere
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option warningAsError true

variable {d : ℕ} {f : NonnegativePhaseDensity d} {A b a r T : ℝ}

/-- The spatial shift cost is bounded before integration by one exponential
velocity weight independent of the permitted scale and displacement. -/
theorem spatialMassWeight_add_smul_le_uniform
    (ha : 0 ≤ a) (haone : a ≤ 1) (hr : |r| ≤ T)
    (x : Boltzmann.Position d) (v : Boltzmann.Velocity d) :
    ENNReal.ofReal (spatialMassWeight a (x + r • v)) ≤
      ENNReal.ofReal (spatialMassWeight a x) *
        ENNReal.ofReal (Real.exp ((((d : ℝ) + 1) * T) * ‖v‖)) := by
  have hscale : a * |r| ≤ T := by
    calc
      a * |r| ≤ 1 * |r| := mul_le_mul_of_nonneg_right haone (abs_nonneg r)
      _ ≤ T := by simpa only [one_mul] using hr
  have hexponent : ((d : ℝ) + 1) * a * ‖r • v‖ ≤
      (((d : ℝ) + 1) * T) * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hscale (show (0 : ℝ) ≤ (d : ℝ) + 1 by positivity))
        (norm_nonneg v)]
  have hreal := (spatialMassWeight_add_le ha x (r • v)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexponent)
      (spatialMassWeight_nonneg a x))
  simpa only [ENNReal.ofReal_mul (spatialMassWeight_nonneg a x)] using
    ENNReal.ofReal_le_ofReal hreal

private theorem measurable_spatialMassWeight_ofReal (a : ℝ) :
    Measurable (fun x : Boltzmann.Position d ↦ ENNReal.ofReal (spatialMassWeight a x)) := by
  unfold spatialMassWeight
  fun_prop

private theorem measurable_gain_phase (hf : Measurable f) :
    Measurable (fun z : Boltzmann.PhasePoint d ↦ collisionGain f z.1 z.2) := by
  have hfamily : Measurable (fun p : Unit × Boltzmann.PhasePoint d ↦ f p.2) :=
    hf.comp measurable_snd
  exact (measurable_collisionGain_with_parameter
    (α := Unit) (d := d) (F := fun _ : Unit ↦ f) hfamily).of_uncurry_left
    (f := fun _ : Unit ↦ fun z : Boltzmann.PhasePoint d ↦ collisionGain f z.1 z.2) (x := ())

/-- The actual shifted spatially weighted gain is bounded by the actual
unshifted spatially weighted mass, with a coefficient uniform in `a` and `r`.
No mass identity or global mass-finiteness hypothesis is used. -/
theorem lintegral_spatialMassWeight_shift_mul_collisionGain_le
    (hf : Measurable f) (hb : 0 < b)
    (ha : 0 < a) (haone : a ≤ 1) (hr : |r| ≤ T)
    (bound : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight b z * f z) volume ≤ ENNReal.ofReal A) :
    (∫⁻ z : Boltzmann.PhasePoint d,
      ENNReal.ofReal (spatialMassWeight a (z.1 + r • z.2)) * collisionGain f z.1 z.2 ∂volume) ≤
      (4 * collisionSphereMeasure d Set.univ * ENNReal.ofReal A *
        exponentialGaussianFirstMoment b (((d : ℝ) + 1) * T) d) *
          spatialWeightedMass (fun x ↦ ENNReal.ofReal (spatialMassWeight a x)) f := by
  let c : ℝ := ((d : ℝ) + 1) * T
  let C : ℝ≥0∞ := 4 * collisionSphereMeasure d Set.univ * ENNReal.ofReal A *
    exponentialGaussianFirstMoment b c d
  let W : Boltzmann.Position d → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (spatialMassWeight a x)
  let E : Boltzmann.Velocity d → ℝ≥0∞ := fun v ↦ ENNReal.ofReal (Real.exp (c * ‖v‖))
  have hT : 0 ≤ T := (abs_nonneg r).trans hr
  have hc : 0 ≤ c := mul_nonneg (by positivity) hT
  have hC : C ≠ ⊤ := exponentialGainMassBound_coefficient_ne_top A c hb
  have hW : Measurable W := measurable_spatialMassWeight_ofReal a
  have hE : Measurable E := by dsimp [E]; fun_prop
  have hGain := measurable_gain_phase hf
  have hmajorant : Measurable (fun z : Boltzmann.PhasePoint d ↦
      W z.1 * (E z.2 * collisionGain f z.1 z.2)) :=
    (hW.comp measurable_fst).mul ((hE.comp measurable_snd).mul hGain)
  have hweighted : Measurable (fun z : Boltzmann.PhasePoint d ↦ W z.1 * f z) :=
    (hW.comp measurable_fst).mul hf
  calc
    (∫⁻ z : Boltzmann.PhasePoint d,
        ENNReal.ofReal (spatialMassWeight a (z.1 + r • z.2)) * collisionGain f z.1 z.2 ∂volume) ≤
        ∫⁻ z : Boltzmann.PhasePoint d, W z.1 * (E z.2 * collisionGain f z.1 z.2) ∂volume := by
      apply lintegral_mono
      intro z
      calc
        ENNReal.ofReal (spatialMassWeight a (z.1 + r • z.2)) * collisionGain f z.1 z.2 ≤
            (W z.1 * E z.2) * collisionGain f z.1 z.2 :=
          mul_le_mul' (spatialMassWeight_add_smul_le_uniform ha.le haone hr z.1 z.2) le_rfl
        _ = _ := mul_assoc _ _ _
    _ = ∫⁻ x : Boltzmann.Position d,
        W x * (∫⁻ v : Boltzmann.Velocity d, E v * collisionGain f x v ∂volume) ∂volume := by
      rw [Boltzmann.phasePoint_volume_eq_prod, lintegral_prod _ hmajorant.aemeasurable]
      apply lintegral_congr
      intro x
      exact lintegral_const_mul' (W x) _ ENNReal.ofReal_ne_top
    _ ≤ ∫⁻ x : Boltzmann.Position d,
        C * (W x * (∫⁻ v : Boltzmann.Velocity d, f (x, v) ∂volume)) ∂volume := by
      apply lintegral_mono_ae
      filter_upwards [ae_lintegral_exp_mul_collisionGain_le_density_of_essSup hf hb hc bound]
        with x hx
      calc
        W x * (∫⁻ v : Boltzmann.Velocity d, E v * collisionGain f x v ∂volume) ≤
            W x * (C * (∫⁻ v : Boltzmann.Velocity d, f (x, v) ∂volume)) := mul_le_mul' le_rfl hx
        _ = _ := by ring
    _ = (4 * collisionSphereMeasure d Set.univ * ENNReal.ofReal A *
        exponentialGaussianFirstMoment b (((d : ℝ) + 1) * T) d) *
          spatialWeightedMass (fun x ↦ ENNReal.ofReal (spatialMassWeight a x)) f := by
      rw [lintegral_const_mul' C _ hC]
      congr 1
      rw [spatialWeightedMass, Boltzmann.phasePoint_volume_eq_prod,
        lintegral_prod _ hweighted.aemeasurable]
      apply lintegral_congr
      intro x
      exact (lintegral_const_mul' (W x) _ ENNReal.ofReal_ne_top).symm

/-- Exact measure-preserving change of variables places the characteristic
shift on the spatial weight, with the opposite sign and unchanged gain. -/
theorem lintegral_spatialMassWeight_mul_collisionGain_freeTransport_eq
    (hf : Measurable f) (a r : ℝ) :
    (∫⁻ z : Boltzmann.PhasePoint d,
      ENNReal.ofReal (spatialMassWeight a z.1) *
        collisionGain f (freeTransport r z).1 (freeTransport r z).2 ∂volume) =
      ∫⁻ z : Boltzmann.PhasePoint d,
        ENNReal.ofReal (spatialMassWeight a (z.1 - r • z.2)) *
          collisionGain f z.1 z.2 ∂volume := by
  have hmeasurable : Measurable (fun z : Boltzmann.PhasePoint d ↦
      ENNReal.ofReal (spatialMassWeight a z.1) *
        collisionGain f (freeTransport r z).1 (freeTransport r z).2) :=
    ((measurable_spatialMassWeight_ofReal a).comp measurable_fst).mul
      ((measurable_gain_phase hf).comp (measurable_freeTransport r))
  have h := (measurePreserving_freeTransport (-r)).lintegral_comp hmeasurable
  simpa only [← freeTransport_add, add_neg_cancel, freeTransport_zero,
    freeTransport_position, neg_smul, sub_eq_add_neg] using h.symm

/-- The same uniform coefficient controls gain evaluated on the actual
free-transport characteristic. The spatial weighted mass is an integral,
not an assumed conserved quantity. -/
theorem lintegral_spatialMassWeight_mul_collisionGain_freeTransport_le
    (hf : Measurable f) (hb : 0 < b)
    (ha : 0 < a) (haone : a ≤ 1) (hr : |r| ≤ T)
    (bound : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight b z * f z) volume ≤ ENNReal.ofReal A) :
    (∫⁻ z : Boltzmann.PhasePoint d,
      ENNReal.ofReal (spatialMassWeight a z.1) *
        collisionGain f (freeTransport r z).1 (freeTransport r z).2 ∂volume) ≤
      (4 * collisionSphereMeasure d Set.univ * ENNReal.ofReal A *
        exponentialGaussianFirstMoment b (((d : ℝ) + 1) * T) d) *
          spatialWeightedMass (fun x ↦ ENNReal.ofReal (spatialMassWeight a x)) f := by
  rw [lintegral_spatialMassWeight_mul_collisionGain_freeTransport_eq hf a r]
  have hr' : |(-r)| ≤ T := by simpa only [abs_neg] using hr
  simpa only [neg_smul, sub_eq_add_neg] using
    lintegral_spatialMassWeight_shift_mul_collisionGain_le hf hb ha haone hr' bound

end

end Boltzmann.Kinetic
