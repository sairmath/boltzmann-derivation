module

public import Boltzmann.Estimates.BolNormTimeSpatialRegularity
public import Boltzmann.Estimates.SingularVolterra

/-!
# Actual two-density difference norms: time regularity and finite preliminaries

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and 188--189,
the literal ordinary norm (1.15), collision formula (1.13), and the actual
time-integrated local comparison (A.7)--(A.10). This is a two-density norm
prerequisite, not an evolution estimate, uniqueness theorem, or full (A.5).

Both specified densities are retained. Their actual absolute real difference
is bounded pointwise by their sum, using both finite real inverses first.
The ORIGINAL closed-cell supremum and lattice sum therefore give a finite
difference-norm bound from the two finite density-norm bounds, before any
norm is converted to real. No lattice cover is required for this same-cell
comparison, and no position-uniform constant is summed over the lattice.

Every-velocity real spatial continuity and the two genuine characteristic
continuities give the literal difference's required continuities. The actual
ordinary local and total norms are lower semicontinuous and measurable on
the exact closed-time subtype, even when infinite. Actual restricted real
measurability and the proved finite preliminary bounds then imply genuine
half-singular time integrability. No difference equation, assumed norm
finiteness or time measurability, velocity regularity, joint-density
measurability, or outside-time hypothesis is used. Zero target time is kept.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Both actual finite real inverses precede the same-cell triangle bound.
The finite density-norm bounds then imply genuine difference-norm finiteness
before its exact real preliminary bound is obtained. -/
theorem bolNorm_densityDifference_finite_real_bounds_of_bolNorm_le
    {d : ℕ} {beta : ℝ} {f g : NonnegativePhaseDensity d} {Mf Mg : ℝ≥0∞}
    (hfFinite : ∀ z : PhasePoint d, f z ≠ ⊤)
    (hgFinite : ∀ z : PhasePoint d, g z ≠ ⊤)
    (hMf : Mf ≠ ⊤) (hMg : Mg ≠ ⊤)
    (hnormF : bolNorm beta f ≤ Mf) (hnormG : bolNorm beta g ≤ Mg) :
    let D := bolNorm beta (fun z : PhasePoint d ↦ ENNReal.ofReal |(f z).toReal - (g z).toReal|)
    D ≤ Mf + Mg ∧ D ≠ ⊤ ∧ 0 ≤ D.toReal ∧ D.toReal ≤ Mf.toReal + Mg.toReal := by
  dsimp only
  have hpoint (z : PhasePoint d) :
      ENNReal.ofReal |(f z).toReal - (g z).toReal| ≤ f z + g z := by
    calc
      _ ≤ ENNReal.ofReal ((f z).toReal + (g z).toReal) := by
        apply ENNReal.ofReal_le_ofReal
        exact abs_sub_le_iff.mpr ⟨by linarith [ENNReal.toReal_nonneg (a := g z)],
          by linarith [ENNReal.toReal_nonneg (a := f z)]⟩
      _ = _ := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (hfFinite z), ENNReal.ofReal_toReal (hgFinite z)]
  have hcell (k : Fin d → ℤ) :
      bolLocalSup beta (fun z : PhasePoint d ↦ ENNReal.ofReal |(f z).toReal - (g z).toReal|) k ≤
        bolLocalSup beta f k + bolLocalSup beta g k := by
    apply iSup_le
    intro z
    calc
      _ ≤ maxwellianWeight beta z.1 * (f z.1 + g z.1) := mul_le_mul' le_rfl (hpoint z.1)
      _ = bolIntegrand beta f z.1 + bolIntegrand beta g z.1 := mul_add _ _ _
      _ ≤ _ := add_le_add
        (le_iSup (fun w : {w : PhasePoint d // ‖w.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ)} ↦
          bolIntegrand beta f w.1) z)
        (le_iSup (fun w : {w : PhasePoint d // ‖w.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ)} ↦
          bolIntegrand beta g w.1) z)
  have hbound : bolNorm beta
      (fun z : PhasePoint d ↦ ENNReal.ofReal |(f z).toReal - (g z).toReal|) ≤ Mf + Mg := by
    calc
      _ ≤ ∑' k : Fin d → ℤ, (bolLocalSup beta f k + bolLocalSup beta g k) :=
        ENNReal.tsum_le_tsum hcell
      _ = bolNorm beta f + bolNorm beta g := ENNReal.tsum_add
      _ ≤ _ := add_le_add hnormF hnormG
  have hsum : Mf + Mg ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hMf, hMg⟩
  refine ⟨hbound, ne_top_of_le_ne_top hsum hbound, ENNReal.toReal_nonneg, ?_⟩
  simpa only [ENNReal.toReal_add hMf hMg] using ENNReal.toReal_mono hsum hbound

variable {d : ℕ} {T : ℝ} {eta : ℝ → ℝ} {f g : TimeDependentDensity d}

/-- The actual ordinary closed-cell/all-velocity local supremum of the
absolute real density difference is lower semicontinuous on the physical
time subtype, without assuming finite norms or a difference equation. -/
theorem lowerSemicontinuous_bolLocalSup_densityDifference_on_interval
    (heta : ContinuousOn eta (paperSolutionTimeInterval T))
    (hfSpatial : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Velocity d,
      Continuous (fun x : Position d ↦ (f s (x, v)).toReal))
    (hgSpatial : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Velocity d,
      Continuous (fun x : Position d ↦ (g s (x, v)).toReal))
    (hfChar : ∀ w : PhasePoint d,
      ContinuousOn (fun s : ℝ ↦ (f s (freeTransport s w)).toReal) (paperSolutionTimeInterval T))
    (hgChar : ∀ w : PhasePoint d,
      ContinuousOn (fun s : ℝ ↦ (g s (freeTransport s w)).toReal) (paperSolutionTimeInterval T))
    (k : Fin d → ℤ) :
    LowerSemicontinuous (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} ↦
      bolLocalSup (eta s.1) (fun z : PhasePoint d ↦
        ENNReal.ofReal |(f s.1 z).toReal - (g s.1 z).toReal|) k) := by
  apply lowerSemicontinuous_bolLocalSup_of_spatial_of_characteristic
    (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} ↦ s.1)
    continuous_subtype_val (fun s ↦ eta s.1)
    (fun s z ↦ ENNReal.ofReal |(f s.1 z).toReal - (g s.1 z).toReal|)
  · intro s v
    have hdelta := ((hfSpatial s.1 s.2 v).sub (hgSpatial s.1 s.2 v)).abs
    exact ((ENNReal.continuous_const_mul
      (a := ENNReal.ofReal (Real.exp (eta s.1 * ‖v‖ ^ 2))) ENNReal.ofReal_ne_top).comp
        (ENNReal.continuous_ofReal.comp hdelta)).lowerSemicontinuous
  · intro w
    have hdelta := ((hfChar w).domRestrict.sub (hgChar w).domRestrict).abs
    have hweight : Continuous (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} ↦
        Real.exp (eta s.1 * ‖w.2‖ ^ 2)) := (heta.domRestrict.mul_const _).rexp
    have hc := ENNReal.continuous_ofReal.comp (hweight.mul hdelta)
    apply (hc.congr _).lowerSemicontinuous
    intro s
    simp only [Function.comp_apply, Pi.mul_apply, Set.domRestrict_def]
    rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
    rfl

/-- The actual lattice sum inherits lower semicontinuity, including infinite
values, without any extra regularity or finiteness assumption. -/
theorem lowerSemicontinuous_bolNorm_densityDifference_on_interval
    (heta : ContinuousOn eta (paperSolutionTimeInterval T))
    (hfSpatial : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Velocity d,
      Continuous (fun x : Position d ↦ (f s (x, v)).toReal))
    (hgSpatial : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Velocity d,
      Continuous (fun x : Position d ↦ (g s (x, v)).toReal))
    (hfChar : ∀ w : PhasePoint d,
      ContinuousOn (fun s : ℝ ↦ (f s (freeTransport s w)).toReal) (paperSolutionTimeInterval T))
    (hgChar : ∀ w : PhasePoint d,
      ContinuousOn (fun s : ℝ ↦ (g s (freeTransport s w)).toReal) (paperSolutionTimeInterval T)) :
    LowerSemicontinuous (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} ↦
      bolNorm (eta s.1) (fun z : PhasePoint d ↦
        ENNReal.ofReal |(f s.1 z).toReal - (g s.1 z).toReal|)) :=
  lowerSemicontinuous_tsum fun k ↦
    lowerSemicontinuous_bolLocalSup_densityDifference_on_interval
      heta hfSpatial hgSpatial hfChar hgChar k

/-- Actual local and total extended norm measurability, real norm
measurability, and restricted-time scalar measurability all follow from
the proved topology. Real measurability alone is not a finiteness claim. -/
theorem measurable_densityDifference_bolNorms_on_interval
    (heta : ContinuousOn eta (paperSolutionTimeInterval T))
    (hfSpatial : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Velocity d,
      Continuous (fun x : Position d ↦ (f s (x, v)).toReal))
    (hgSpatial : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Velocity d,
      Continuous (fun x : Position d ↦ (g s (x, v)).toReal))
    (hfChar : ∀ w : PhasePoint d,
      ContinuousOn (fun s : ℝ ↦ (f s (freeTransport s w)).toReal) (paperSolutionTimeInterval T))
    (hgChar : ∀ w : PhasePoint d,
      ContinuousOn (fun s : ℝ ↦ (g s (freeTransport s w)).toReal) (paperSolutionTimeInterval T)) :
    (∀ k : Fin d → ℤ, Measurable (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} ↦
      bolLocalSup (eta s.1) (fun z : PhasePoint d ↦
        ENNReal.ofReal |(f s.1 z).toReal - (g s.1 z).toReal|) k)) ∧
    Measurable (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} ↦
      bolNorm (eta s.1) (fun z : PhasePoint d ↦
        ENNReal.ofReal |(f s.1 z).toReal - (g s.1 z).toReal|)) ∧
    Measurable (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} ↦
      (bolNorm (eta s.1) (fun z : PhasePoint d ↦
        ENNReal.ofReal |(f s.1 z).toReal - (g s.1 z).toReal|)).toReal) ∧
    AEStronglyMeasurable (fun s : ℝ ↦
      (bolNorm (eta s) (fun z : PhasePoint d ↦
        ENNReal.ofReal |(f s z).toReal - (g s z).toReal|)).toReal)
      (volume.restrict (Icc 0 T)) := by
  have hnorm := (lowerSemicontinuous_bolNorm_densityDifference_on_interval
    heta hfSpatial hgSpatial hfChar hgChar).measurable
  have hreal := ENNReal.measurable_toReal.comp hnorm
  exact ⟨fun k ↦ (lowerSemicontinuous_bolLocalSup_densityDifference_on_interval
      heta hfSpatial hgSpatial hfChar hgChar k).measurable,
    hnorm, hreal,
    (aemeasurable_restrict_of_measurable_subtype measurableSet_Icc hreal).aestronglyMeasurable⟩

/-- The two genuine finite density-norm bounds and actual continuity fields
prove half-singular integrability of the actual difference norm. No desired
difference finiteness, time measurability or integrability is assumed. -/
theorem intervalIntegrable_halfSingularKernel_bolNorm_densityDifference_of_bolNorm_le
    {Mf Mg : ℝ≥0∞}
    (hfFinite : ∀ s ∈ paperSolutionTimeInterval T, ∀ z : PhasePoint d, f s z ≠ ⊤)
    (hgFinite : ∀ s ∈ paperSolutionTimeInterval T, ∀ z : PhasePoint d, g s z ≠ ⊤)
    (hMf : Mf ≠ ⊤) (hMg : Mg ≠ ⊤)
    (hnormF : ∀ s ∈ paperSolutionTimeInterval T, bolNorm (eta s) (f s) ≤ Mf)
    (hnormG : ∀ s ∈ paperSolutionTimeInterval T, bolNorm (eta s) (g s) ≤ Mg)
    (heta : ContinuousOn eta (paperSolutionTimeInterval T))
    (hfSpatial : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Velocity d,
      Continuous (fun x : Position d ↦ (f s (x, v)).toReal))
    (hgSpatial : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Velocity d,
      Continuous (fun x : Position d ↦ (g s (x, v)).toReal))
    (hfChar : ∀ w : PhasePoint d,
      ContinuousOn (fun s : ℝ ↦ (f s (freeTransport s w)).toReal) (paperSolutionTimeInterval T))
    (hgChar : ∀ w : PhasePoint d,
      ContinuousOn (fun s : ℝ ↦ (g s (freeTransport s w)).toReal) (paperSolutionTimeInterval T))
    {t : ℝ} (ht : t ∈ paperSolutionTimeInterval T) :
    IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (-1 / 2 : ℝ) *
      (bolNorm (eta s) (fun z : PhasePoint d ↦
        ENNReal.ofReal |(f s z).toReal - (g s z).toReal|)).toReal) volume 0 t := by
  apply intervalIntegrable_halfSingularKernel_mul_of_bounded
    (measurable_densityDifference_bolNorms_on_interval
      heta hfSpatial hgSpatial hfChar hgChar).2.2.2 (M := Mf.toReal + Mg.toReal) _ ht
  intro s hs
  exact (bolNorm_densityDifference_finite_real_bounds_of_bolNorm_le
    (hfFinite s hs) (hgFinite s hs) hMf hMg (hnormF s hs) (hnormG s hs)).2.2

end

end Boltzmann.Estimates
