module

public import Boltzmann.Estimates.BolNormTimeSpatialRegularity
public import Boltzmann.Estimates.WeightedLatticeLocalization
public import Boltzmann.Kinetic.CollisionSpatialIncrement

/-!
# Time regularity of the literal ordinary spatial-increment Bol norm

Source: complete printed pages 188--189 of locked arXiv:2408.07818v3,
the time-integrated localization (A.7)--(A.10) and ensuing norm comparison.

The density is specified, not selected again. Its actual real spatial slices
are continuous at EVERY velocity, and its actual real characteristics are
continuous on the literal closed time interval. The absolute spatial
increment therefore has both required continuities: its shifted
characteristic is the original characteristic based at `(w.x + h, w.v)`.
No equation for the increment, velocity continuity, spatial differentiability,
joint density measurability or finite norm is needed for this argument.

The existing closed-cell theorem applies to this literal increment density.
It retains every velocity and the boundary of the original Euclidean unit
ball, with no AE substitution. The actual lattice sum and each auxiliary
exponentially weighted sum inherit lower semicontinuity and measurability,
even if their values are infinite. Real `toReal` measurability alone is not
a finiteness assertion; static increment-norm finiteness is separate.
No gradient Bol-norm bound or propagation estimate is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ} {T : ℝ} {eta : ℝ → ℝ} {q : TimeDependentDensity d}

/-- The original closed-cell/all-velocity supremum of the actual absolute
spatial increment is lower semicontinuous on the closed time carrier. -/
theorem lowerSemicontinuous_bolLocalSup_spatialDensityIncrement_on_interval
    (heta : ContinuousOn eta (paperSolutionTimeInterval T))
    (hspatial : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Velocity d,
      Continuous (fun x : Position d ↦ (q s (x, v)).toReal))
    (hchar : ∀ w : PhasePoint d,
      ContinuousOn (fun s : ℝ ↦ (q s (freeTransport s w)).toReal)
        (paperSolutionTimeInterval T))
    (h : Position d) (k : Fin d → ℤ) :
    LowerSemicontinuous (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} ↦
      bolLocalSup (eta s.1) (fun z : PhasePoint d ↦
        ENNReal.ofReal |spatialDensityIncrement (q s.1) h z.1 z.2|) k) := by
  apply lowerSemicontinuous_bolLocalSup_of_spatial_of_characteristic
    (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} ↦ s.1)
    continuous_subtype_val (fun s ↦ eta s.1)
    (fun s z ↦ ENNReal.ofReal |spatialDensityIncrement (q s.1) h z.1 z.2|)
  · intro s v
    have hdelta : Continuous (fun x : Position d ↦
        |spatialDensityIncrement (q s.1) h x v|) :=
      (((hspatial s.1 s.2 v).comp (continuous_id.add_const h)).sub
        (hspatial s.1 s.2 v)).abs
    exact ((ENNReal.continuous_const_mul
      (a := ENNReal.ofReal (Real.exp (eta s.1 * ‖v‖ ^ 2))) ENNReal.ofReal_ne_top).comp
        (ENNReal.continuous_ofReal.comp hdelta)).lowerSemicontinuous
  · intro w
    have hshift : Continuous (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} ↦
        (q s.1 ((freeTransport s.1 w).1 + h, w.2)).toReal) := by
      have hc := (hchar (w.1 + h, w.2)).domRestrict
      simpa only [Set.domRestrict_def, freeTransport, add_assoc, add_left_comm, add_comm] using hc
    have hdelta : Continuous (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} ↦
        |spatialDensityIncrement (q s.1) h (freeTransport s.1 w).1 w.2|) :=
      (hshift.sub (hchar w).domRestrict).abs
    have hweight : Continuous (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} ↦
        Real.exp (eta s.1 * ‖w.2‖ ^ 2)) :=
      (heta.domRestrict.mul_const _).rexp
    have hc := ENNReal.continuous_ofReal.comp (hweight.mul hdelta)
    apply (hc.congr _).lowerSemicontinuous
    intro s
    simp only [Function.comp_apply, Pi.mul_apply]
    rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
    rfl

/-- The literal ordinary increment Bol norm is lower semicontinuous without
any assumed norm finiteness or evolution equation. -/
theorem lowerSemicontinuous_bolNorm_spatialDensityIncrement_on_interval
    (heta : ContinuousOn eta (paperSolutionTimeInterval T))
    (hspatial : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Velocity d,
      Continuous (fun x : Position d ↦ (q s (x, v)).toReal))
    (hchar : ∀ w : PhasePoint d,
      ContinuousOn (fun s : ℝ ↦ (q s (freeTransport s w)).toReal)
        (paperSolutionTimeInterval T))
    (h : Position d) :
    LowerSemicontinuous (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} ↦
      bolNorm (eta s.1) (fun z : PhasePoint d ↦
        ENNReal.ofReal |spatialDensityIncrement (q s.1) h z.1 z.2|)) :=
  lowerSemicontinuous_tsum fun k ↦
    lowerSemicontinuous_bolLocalSup_spatialDensityIncrement_on_interval heta hspatial hchar h k

/-- Every fixed auxiliary lattice weight preserves time lower semicontinuity
of the actual increment sum. Its scale is arbitrary; no summability or
positive-scale premise is needed for this extended-value conclusion. -/
theorem lowerSemicontinuous_weightedBol_spatialDensityIncrement_on_interval
    (heta : ContinuousOn eta (paperSolutionTimeInterval T))
    (hspatial : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Velocity d,
      Continuous (fun x : Position d ↦ (q s (x, v)).toReal))
    (hchar : ∀ w : PhasePoint d,
      ContinuousOn (fun s : ℝ ↦ (q s (freeTransport s w)).toReal)
        (paperSolutionTimeInterval T))
    (h : Position d) (lambda : ℝ) :
    LowerSemicontinuous (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} ↦
      ∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k) *
        bolLocalSup (eta s.1) (fun z : PhasePoint d ↦
          ENNReal.ofReal |spatialDensityIncrement (q s.1) h z.1 z.2|) k) := by
  apply lowerSemicontinuous_tsum
  intro k
  exact (ENNReal.continuous_const_mul
    (a := ENNReal.ofReal (latticeExponentialWeight lambda k)) ENNReal.ofReal_ne_top).comp_lowerSemicontinuous
      (lowerSemicontinuous_bolLocalSup_spatialDensityIncrement_on_interval heta hspatial hchar h k)
      (fun _ _ hle ↦ mul_le_mul' le_rfl hle)

/-- Both actual extended norms and their real `toReal` functions are
measurable on the exact closed-time subtype. This does not assert that an
infinite norm has a meaningful finite real bound. -/
theorem measurable_spatialDensityIncrement_bolNorms_on_interval
    (heta : ContinuousOn eta (paperSolutionTimeInterval T))
    (hspatial : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Velocity d,
      Continuous (fun x : Position d ↦ (q s (x, v)).toReal))
    (hchar : ∀ w : PhasePoint d,
      ContinuousOn (fun s : ℝ ↦ (q s (freeTransport s w)).toReal)
        (paperSolutionTimeInterval T))
    (h : Position d) :
    (Measurable (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} ↦
      bolNorm (eta s.1) (fun z : PhasePoint d ↦
        ENNReal.ofReal |spatialDensityIncrement (q s.1) h z.1 z.2|))) ∧
    (Measurable (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} ↦
      (bolNorm (eta s.1) (fun z : PhasePoint d ↦
        ENNReal.ofReal |spatialDensityIncrement (q s.1) h z.1 z.2|)).toReal)) ∧
    ∀ lambda : ℝ,
      (Measurable (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} ↦
        ∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k) *
          bolLocalSup (eta s.1) (fun z : PhasePoint d ↦
            ENNReal.ofReal |spatialDensityIncrement (q s.1) h z.1 z.2|) k)) ∧
      Measurable (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} ↦
        (∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k) *
          bolLocalSup (eta s.1) (fun z : PhasePoint d ↦
            ENNReal.ofReal |spatialDensityIncrement (q s.1) h z.1 z.2|) k).toReal) := by
  have hnorm := (lowerSemicontinuous_bolNorm_spatialDensityIncrement_on_interval
    heta hspatial hchar h).measurable
  refine ⟨hnorm, ENNReal.measurable_toReal.comp hnorm, ?_⟩
  intro lambda
  have hweighted := (lowerSemicontinuous_weightedBol_spatialDensityIncrement_on_interval
    heta hspatial hchar h lambda).measurable
  exact ⟨hweighted, ENNReal.measurable_toReal.comp hweighted⟩

end

end Boltzmann.Estimates
