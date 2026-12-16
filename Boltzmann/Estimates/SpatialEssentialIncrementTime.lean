module

public import Boltzmann.Estimates.SpatialEssentialTimeLSC
public import Boltzmann.Kinetic.CollisionSpatialIncrement
public import Boltzmann.Estimates.SingularVolterra

/-!
# Time regularity of the original all-velocity spatial-essential increment

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189. The quantity below is the supremum over EVERY velocity outside
the spatial essential supremum of the actual real spatial increment.
It is not the phase essential supremum and is not an ordinary Bol norm.

The original characteristic equation gives continuity of both translated
and untranslated real density curves. True spatial translations preserve
the full-space essential supremum, so characteristic coordinates give
time lower semicontinuity through the proved parameterized essential
supremum theorem. Only countable AE intersections enter that theorem;
there is no arbitrary temporal-supremum measurability premise, moving
spatial cell, evolved spatial regularity, or velocity regularity.

A genuine weighted Gaussian cap at each fixed velocity and AE position
gives a uniform preliminary bound by twice its finite amplitude. Both
density values are finite before their real-to-extended inverses are used.
The actual time measurability and finite bound then supply the genuine
half-singular-kernel time integrability needed for the subsequent
Volterra comparison. No desired increment modulus or evolution estimate
is assumed. The physical closed-time carrier and zero-time case remain
unchanged, and no outside-interval regularity is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {d : ℕ} {T : ℝ} {initial : NonnegativePhaseDensity d}
  {f : TimeDependentDensity d}

private theorem continuous_weighted_spatialIncrement_characteristic
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (eta : ℝ → ℝ) (heta : ContinuousOn eta (paperSolutionTimeInterval T))
    (h x : Boltzmann.Position d) (v : Boltzmann.Velocity d) :
    Continuous (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} =>
      maxwellianWeight (eta s.1) (freeTransport s.1 (x, v)) *
        ENNReal.ofReal |spatialDensityIncrement (f s.1) h
          (freeTransport s.1 (x, v)).1 v|) := by
  have hbase := (solution.equation.characteristic_continuousOn (x, v)).domRestrict
  have hshift := (solution.equation.characteristic_continuousOn (x + h, v)).domRestrict
  have hdiff : Continuous (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} =>
      spatialDensityIncrement (f s.1) h (freeTransport s.1 (x, v)).1 v) := by
    have hsub := hshift.sub hbase
    change Continuous (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} =>
      (f s.1 (freeTransport s.1 (x + h, v))).toReal -
        (f s.1 (freeTransport s.1 (x, v))).toReal) at hsub
    simpa only [spatialDensityIncrement, freeTransport, add_right_comm x h] using hsub
  have hc : Continuous (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} =>
      ENNReal.ofReal (Real.exp (eta s.1 * ‖v‖ ^ 2) *
        |spatialDensityIncrement (f s.1) h (freeTransport s.1 (x, v)).1 v|)) :=
    ENNReal.continuous_ofReal.comp
      (((heta.domRestrict.mul_const _).rexp).mul hdiff.abs)
  simpa only [ENNReal.ofReal_mul (Real.exp_nonneg _), maxwellianWeight, freeTransport_velocity]
    using hc

/-- Original characteristic continuity gives lower semicontinuity of the
literal all-velocity spatial-essential increment size on the physical
time subtype, including infinite values. No spatial regularity is needed. -/
theorem FiniteIntervalClassicalBoltzmannSolution.lowerSemicontinuous_iSup_essSup_position_spatialDensityIncrement_on_interval
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (eta : ℝ → ℝ) (heta : ContinuousOn eta (paperSolutionTimeInterval T))
    (h : Boltzmann.Position d) :
    LowerSemicontinuous (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} =>
      ⨆ v : Boltzmann.Velocity d, essSup (fun x : Boltzmann.Position d =>
        maxwellianWeight (eta s.1) (x, v) *
          ENNReal.ofReal |spatialDensityIncrement (f s.1) h x v|) volume) := by
  apply lowerSemicontinuous_iSup
  intro v
  let G (s : {s : ℝ // s ∈ paperSolutionTimeInterval T}) (x : Boltzmann.Position d) : ℝ≥0∞ :=
    maxwellianWeight (eta s.1) (freeTransport s.1 (x, v)) *
      ENNReal.ofReal |spatialDensityIncrement (f s.1) h (freeTransport s.1 (x, v)).1 v|
  have hG := Boltzmann.Estimates.lowerSemicontinuous_parameterized_essSup
    (volume : Measure (Boltzmann.Position d)) G
    (fun x => (continuous_weighted_spatialIncrement_characteristic solution eta heta h x v).lowerSemicontinuous)
  have heq (s : {s : ℝ // s ∈ paperSolutionTimeInterval T}) :
      essSup (G s) volume = essSup (fun x : Boltzmann.Position d =>
        maxwellianWeight (eta s.1) (x, v) *
          ENNReal.ofReal |spatialDensityIncrement (f s.1) h x v|) volume := by
    have hmap := (Homeomorph.addRight (s.1 • v)).isClosedEmbedding.measurableEmbedding.essSup_map_measure
      (μ := (volume : Measure (Boltzmann.Position d)))
      (g := fun x : Boltzmann.Position d => maxwellianWeight (eta s.1) (x, v) *
        ENNReal.ofReal |spatialDensityIncrement (f s.1) h x v|)
    change essSup (fun x : Boltzmann.Position d => maxwellianWeight (eta s.1) (x, v) *
        ENNReal.ofReal |spatialDensityIncrement (f s.1) h x v|)
        (Measure.map (fun x => x + s.1 • v) volume) =
      essSup (fun x : Boltzmann.Position d => maxwellianWeight (eta s.1) (x + s.1 • v, v) *
        ENNReal.ofReal |spatialDensityIncrement (f s.1) h (x + s.1 • v) v|) volume at hmap
    rw [(measurePreserving_add_right volume (s.1 • v)).map_eq] at hmap
    exact hmap.symm
  simpa only [heq] using hG

/-- The real-valued conversion of the same actual all-velocity quantity
is measurable on the exact closed time carrier. Finiteness is not inferred
merely from this measurability statement. -/
theorem FiniteIntervalClassicalBoltzmannSolution.measurable_iSup_essSup_position_spatialDensityIncrement_toReal_on_interval
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (eta : ℝ → ℝ) (heta : ContinuousOn eta (paperSolutionTimeInterval T))
    (h : Boltzmann.Position d) :
    Measurable (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} =>
      (⨆ v : Boltzmann.Velocity d, essSup (fun x : Boltzmann.Position d =>
        maxwellianWeight (eta s.1) (x, v) *
          ENNReal.ofReal |spatialDensityIncrement (f s.1) h x v|) volume).toReal) :=
  ENNReal.measurable_toReal.comp
    (solution.lowerSemicontinuous_iSup_essSup_position_spatialDensityIncrement_on_interval
      eta heta h).measurable

/-- A finite Gaussian amplitude at each fixed velocity and AE position
gives the true preliminary bound for the original spatial increment.
No finite ordinary norm or desired translation modulus is supplied. -/
theorem iSup_essSup_position_spatialDensityIncrement_finite_real_bounds_of_forall_velocity_ae_bound
    {b : ℝ} {g : NonnegativePhaseDensity d} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (source : ∀ v : Boltzmann.Velocity d, ∀ᵐ x : Boltzmann.Position d ∂volume,
      maxwellianWeight b (x, v) * g (x, v) ≤ C)
    (h : Boltzmann.Position d) :
    let D := ⨆ v : Boltzmann.Velocity d, essSup (fun x : Boltzmann.Position d =>
      maxwellianWeight b (x, v) * ENNReal.ofReal |spatialDensityIncrement g h x v|) volume
    D ≤ 2 * C ∧ D ≠ ⊤ ∧ 0 ≤ D.toReal ∧ D.toReal ≤ 2 * C.toReal := by
  dsimp only
  have hCtwo : (2 : ℝ≥0∞) * C ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hC
  have hbound : (⨆ v : Boltzmann.Velocity d, essSup (fun x : Boltzmann.Position d =>
      maxwellianWeight b (x, v) * ENNReal.ofReal |spatialDensityIncrement g h x v|) volume) ≤ 2 * C := by
    apply iSup_le
    intro v
    refine essSup_le_of_ae_le _ ?_
    have hshift := (measurePreserving_add_right
      (volume : Measure (Boltzmann.Position d)) h).quasiMeasurePreserving.ae (source v)
    filter_upwards [source v, hshift] with x hxbase hxshift
    have hweight : maxwellianWeight b (x, v) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)
    have hxshift' : maxwellianWeight b (x, v) * g (x + h, v) ≤ C := hxshift
    have hfiniteBase : g (x, v) ≠ ⊤ := by
      intro htop
      exact (ne_top_of_le_ne_top hC hxbase)
        (ENNReal.mul_eq_top.mpr (Or.inl ⟨hweight, htop⟩))
    have hfiniteShift : g (x + h, v) ≠ ⊤ := by
      intro htop
      exact (ne_top_of_le_ne_top hC hxshift')
        (ENNReal.mul_eq_top.mpr (Or.inl ⟨hweight, htop⟩))
    have hincrement : ENNReal.ofReal |spatialDensityIncrement g h x v| ≤
        g (x + h, v) + g (x, v) := by
      have habs : |(g (x + h, v)).toReal - (g (x, v)).toReal| ≤
          (g (x + h, v)).toReal + (g (x, v)).toReal := by
        simpa only [sub_zero, zero_sub, abs_neg, ENNReal.abs_toReal] using
          abs_sub_le (g (x + h, v)).toReal 0 (g (x, v)).toReal
      calc
        _ ≤ ENNReal.ofReal ((g (x + h, v)).toReal + (g (x, v)).toReal) :=
          ENNReal.ofReal_le_ofReal habs
        _ = _ := by
          rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal hfiniteShift, ENNReal.ofReal_toReal hfiniteBase]
    calc
      _ ≤ maxwellianWeight b (x, v) * (g (x + h, v) + g (x, v)) := mul_le_mul' le_rfl hincrement
      _ = maxwellianWeight b (x, v) * g (x + h, v) +
          maxwellianWeight b (x, v) * g (x, v) := mul_add _ _ _
      _ ≤ C + C := add_le_add hxshift' hxbase
      _ = _ := by ring
  refine ⟨hbound, ne_top_of_le_ne_top hCtwo hbound, ENNReal.toReal_nonneg, ?_⟩
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] using ENNReal.toReal_mono hCtwo hbound

/-- The original characteristic equation and a genuine uniform Gaussian
preliminary bound imply actual half-singular time integrability of the
all-velocity spatial-essential increment. No desired Volterra inequality
or propagated modulus is assumed. -/
theorem FiniteIntervalClassicalBoltzmannSolution.intervalIntegrable_halfSingularKernel_iSup_essSup_position_spatialDensityIncrement_of_forall_velocity_ae_bound
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (eta : ℝ → ℝ) (heta : ContinuousOn eta (paperSolutionTimeInterval T))
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (source : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Boltzmann.Velocity d,
      ∀ᵐ x : Boltzmann.Position d ∂volume,
        maxwellianWeight (eta s) (x, v) * f s (x, v) ≤ C)
    (h : Boltzmann.Position d) {t : ℝ} (ht : t ∈ paperSolutionTimeInterval T) :
    IntervalIntegrable (fun s : ℝ => (t - s) ^ (-1 / 2 : ℝ) *
      (⨆ v : Boltzmann.Velocity d, essSup (fun x : Boltzmann.Position d =>
        maxwellianWeight (eta s) (x, v) *
          ENNReal.ofReal |spatialDensityIncrement (f s) h x v|) volume).toReal) volume 0 t := by
  have hm := solution.measurable_iSup_essSup_position_spatialDensityIncrement_toReal_on_interval
    eta heta h
  have hrestricted : AEStronglyMeasurable (fun s : ℝ =>
      (⨆ v : Boltzmann.Velocity d, essSup (fun x : Boltzmann.Position d =>
        maxwellianWeight (eta s) (x, v) *
          ENNReal.ofReal |spatialDensityIncrement (f s) h x v|) volume).toReal)
      (volume.restrict (Icc 0 T)) :=
    (aemeasurable_restrict_of_measurable_subtype measurableSet_Icc hm).aestronglyMeasurable
  apply intervalIntegrable_halfSingularKernel_mul_of_bounded
    hrestricted (M := 2 * C.toReal) _ ht
  intro s hs
  exact (iSup_essSup_position_spatialDensityIncrement_finite_real_bounds_of_forall_velocity_ae_bound
    hC (source s hs) h).2.2

end

end Boltzmann.Kinetic
