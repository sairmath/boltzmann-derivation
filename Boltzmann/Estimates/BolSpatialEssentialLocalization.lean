module

public import Boltzmann.Estimates.BolLocalizationShift
public import Boltzmann.Estimates.FreeTransportGaussianShell
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Group.Measure

/-!
# Spatially essential localization with every velocity retained

Source: locked arXiv:2408.07818v3, complete printed pages 188--189,
the characteristic spatial localization in (A.9) and free term of (A.6).
The local carrier is the original closed Euclidean radius-sqrt(d) ball. Only position
is measured essentially; the velocity supremum remains universal.

For each chosen outgoing velocity, countably many lattice-cell AE events
are transported by an actual position translation. No uncountable
intersection over outgoing velocities is taken. This yields a genuine
spatially essential localization and its Gaussian free-transport bound,
without density measurability or evolved spatial regularity assumptions.

These expressions do not replace the original ordinary Bol norm and are
not phase essential suprema. The existing spatial-only representation
bridge identifies them with original local suprema only under explicit
spatial lower semicontinuity at every velocity. Phase-essential spatial
Lipschitz propagation alone does not provide that every-velocity premise.
No collision integration, norm propagation, or full (A.5) is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ}

private theorem measurableSet_spatialCell (k : Fin d → ℤ) :
    MeasurableSet {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)} := by
  exact (isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const))
    continuous_const).measurableSet

/-- Exact A.9 geometry at AE position for every fixed incoming velocity
and every chosen outgoing velocity. Only countably many lattice events
are intersected; the outgoing velocity need not equal the incoming one. -/
theorem ae_position_bolIntegrand_characteristic_shift_le_tsum_iSup_essSup_position
    (hcover : LatticeBallsCover d) {beta r R : ℝ}
    (f : NonnegativePhaseDensity d) (k : Fin d → ℤ)
    (v u : Boltzmann.Velocity d) (hshift : |r| * ‖v‖ ≤ R) :
    ∀ᵐ x : Boltzmann.Position d
        ∂volume.restrict {x | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)},
      bolIntegrand beta f (x - r • v, u) ≤
        ∑' j : {j : Fin d → ℤ //
          ‖latticePosition j - latticePosition k‖ ≤ R + 2 * ((d : ℝ) + 1)},
          ⨆ w : Boltzmann.Velocity d, essSup
            (fun y : Boltzmann.Position d ↦ bolIntegrand beta f (y, w))
            (volume.restrict {y | ‖y - latticePosition j.1‖ ≤ Real.sqrt (d : ℝ)}) := by
  have each (j : Fin d → ℤ) : ∀ᵐ y : Boltzmann.Position d ∂volume,
      ‖y - latticePosition j‖ ≤ Real.sqrt (d : ℝ) → bolIntegrand beta f (y, u) ≤
        essSup (fun q : Boltzmann.Position d ↦ bolIntegrand beta f (q, u))
          (volume.restrict {q | ‖q - latticePosition j‖ ≤ Real.sqrt (d : ℝ)}) := by
    exact (ae_restrict_iff' (measurableSet_spatialCell j)).mp (ENNReal.ae_le_essSup _)
  have allCells : ∀ᵐ y : Boltzmann.Position d ∂volume, ∀ j : Fin d → ℤ,
      ‖y - latticePosition j‖ ≤ Real.sqrt (d : ℝ) → bolIntegrand beta f (y, u) ≤
        essSup (fun q : Boltzmann.Position d ↦ bolIntegrand beta f (q, u))
          (volume.restrict {q | ‖q - latticePosition j‖ ≤ Real.sqrt (d : ℝ)}) :=
    ae_all_iff.mpr each
  have translated := (measurePreserving_add_right
    (volume : Measure (Boltzmann.Position d)) (-(r • v))).quasiMeasurePreserving.ae allCells
  simp only [← sub_eq_add_neg] at translated
  filter_upwards [ae_restrict_of_ae translated,
    ae_restrict_mem (μ := (volume : Measure (Boltzmann.Position d)))
      (measurableSet_spatialCell k)] with x hxgood hx
  obtain ⟨j, hj⟩ := hcover (x - r • v)
  have nearby : ‖latticePosition j - latticePosition k‖ ≤ R + 2 * ((d : ℝ) + 1) := by
    have first : ‖latticePosition j - (x - r • v)‖ ≤ Real.sqrt (d : ℝ) := by
      rw [norm_sub_rev]
      exact hj
    have displacement : ‖(x - r • v) - x‖ ≤ R := by
      simpa only [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs] using hshift
    have second := norm_sub_le_norm_sub_add_norm_sub (x - r • v) x (latticePosition k)
    have total := norm_sub_le_norm_sub_add_norm_sub
      (latticePosition j) (x - r • v) (latticePosition k)
    linarith only [first, displacement, second, total, hx,
      bolLocalization_sqrt_le_dimension_add_one d]
  calc
    _ ≤ essSup (fun q : Boltzmann.Position d ↦ bolIntegrand beta f (q, u))
        (volume.restrict {q | ‖q - latticePosition j‖ ≤ Real.sqrt (d : ℝ)}) := hxgood j hj
    _ ≤ ⨆ w : Boltzmann.Velocity d, essSup
        (fun q : Boltzmann.Position d ↦ bolIntegrand beta f (q, w))
        (volume.restrict {q | ‖q - latticePosition j‖ ≤ Real.sqrt (d : ℝ)}) :=
      le_iSup (fun w : Boltzmann.Velocity d ↦ essSup
        (fun q : Boltzmann.Position d ↦ bolIntegrand beta f (q, w))
        (volume.restrict {q | ‖q - latticePosition j‖ ≤ Real.sqrt (d : ℝ)})) u
    _ ≤ _ := ENNReal.le_tsum (f := fun q : {q : Fin d → ℤ //
        ‖latticePosition q - latticePosition k‖ ≤ R + 2 * ((d : ℝ) + 1)} ↦
      ⨆ w : Boltzmann.Velocity d, essSup
        (fun y : Boltzmann.Position d ↦ bolIntegrand beta f (y, w))
        (volume.restrict {y | ‖y - latticePosition q.1‖ ≤ Real.sqrt (d : ℝ)})) ⟨j, nearby⟩

private theorem bolIntegrand_transport_weightDifference
    (betaTime betaInitial r : ℝ) (f : NonnegativePhaseDensity d)
    (x : Boltzmann.Position d) (v : Boltzmann.Velocity d) :
    bolIntegrand betaTime (fun z ↦ f (freeTransport (-r) z)) (x, v) =
      ENNReal.ofReal (Real.exp ((betaTime - betaInitial) * ‖v‖ ^ 2)) *
        bolIntegrand betaInitial f (x - r • v, v) := by
  simp only [bolIntegrand, maxwellianWeight, freeTransport, neg_smul, ← sub_eq_add_neg]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  have hexponent : betaTime * ‖v‖ ^ 2 =
      (betaTime - betaInitial) * ‖v‖ ^ 2 + betaInitial * ‖v‖ ^ 2 := by ring
  rw [hexponent]

/-- Actual free transport has a dyadic local bound at spatial-essential,
every-velocity scope. The exact outgoing Gaussian and original closed
cells are retained; infinite local values are permitted. -/
theorem iSup_essSup_position_bolIntegrand_freeTransport_le_dyadic
    (hcover : LatticeBallsCover d) {betaTime betaInitial c r T : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hrT : r ≤ T)
    (hdecay : betaTime - betaInitial ≤ -(c * r))
    (f : NonnegativePhaseDensity d) (k : Fin d → ℤ) :
    (⨆ v : Boltzmann.Velocity d, essSup
      (fun x : Boltzmann.Position d ↦
        bolIntegrand betaTime (fun z ↦ f (freeTransport (-r) z)) (x, v))
      (volume.restrict {x | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})) ≤
      ENNReal.ofReal (Real.exp (c / (8 * T))) *
        ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) *
          ∑' j : {j : Fin d → ℤ //
            ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
            ⨆ w : Boltzmann.Velocity d, essSup
              (fun y : Boltzmann.Position d ↦ bolIntegrand betaInitial f (y, w))
              (volume.restrict {y | ‖y - latticePosition j.1‖ ≤ Real.sqrt (d : ℝ)}) := by
  apply iSup_le
  intro v
  obtain ⟨n, hshift, hgaussian⟩ :=
    exists_freeTransport_dyadic_displacement_gaussian_shell hc hr hrT v
  let W : ℕ → ℝ≥0∞ := fun m ↦
    ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ m) ^ 2))
  let N : ℕ → ℝ≥0∞ := fun m ↦
    ∑' j : {j : Fin d → ℤ //
      ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ m + 2 * ((d : ℝ) + 1)},
      ⨆ w : Boltzmann.Velocity d, essSup
        (fun y : Boltzmann.Position d ↦ bolIntegrand betaInitial f (y, w))
        (volume.restrict {y | ‖y - latticePosition j.1‖ ≤ Real.sqrt (d : ℝ)})
  have hweight : ENNReal.ofReal (Real.exp ((betaTime - betaInitial) * ‖v‖ ^ 2)) ≤
      ENNReal.ofReal (Real.exp (c / (8 * T))) * W n := by
    calc
      _ ≤ ENNReal.ofReal (Real.exp (-(c * r) * ‖v‖ ^ 2)) :=
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right hdecay (sq_nonneg _)))
      _ ≤ ENNReal.ofReal (Real.exp (c / (8 * T)) *
          Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) := ENNReal.ofReal_le_ofReal hgaussian
      _ = _ := ENNReal.ofReal_mul (Real.exp_nonneg _)
  refine essSup_le_of_ae_le _ ?_
  filter_upwards
    [ae_position_bolIntegrand_characteristic_shift_le_tsum_iSup_essSup_position
      hcover f k v v hshift] with x hx
  rw [bolIntegrand_transport_weightDifference]
  calc
    _ ≤ (ENNReal.ofReal (Real.exp (c / (8 * T))) * W n) * N n := mul_le_mul' hweight hx
    _ = ENNReal.ofReal (Real.exp (c / (8 * T))) * (W n * N n) := mul_assoc _ _ _
    _ ≤ ENNReal.ofReal (Real.exp (c / (8 * T))) * ∑' m : ℕ, W m * N m :=
      mul_le_mul' le_rfl (ENNReal.le_tsum (f := fun m : ℕ ↦ W m * N m) n)
    _ = _ := rfl

end

end Boltzmann.Estimates
