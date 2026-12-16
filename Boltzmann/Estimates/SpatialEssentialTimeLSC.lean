module

public import Boltzmann.Kinetic.BolLocalizationGeometry
public import Boltzmann.Kinetic.BolNorm
public import Boltzmann.Kinetic.FreeTransport
public import Boltzmann.Kinetic.IntervalClassicalSolution
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Spatial-essential cell lower semicontinuity in time

Source: the literal spatial cells in (1.15) and Appendix A, complete
printed pages 188--189 of locked arXiv:2408.07818v3. The ordinary supremum
over every velocity remains outside the spatial essential supremum.

Sequential closed-sublevel arguments use only countably many exceptional
sets. The closed radius-sqrt(d) ball agrees spatial-almost-everywhere with its open
ball in positive dimension. In dimension zero the whole one-point
space is the auxiliary open carrier. An open moving cell, followed along true
characteristics, has a lower semicontinuous zero extension in time.
Consequently no spatial or velocity regularity is needed for this
spatial-essential quantity. For actual finite-interval solutions the
required characteristic continuity follows from the equation and the
finite real-representation inverse on the exact closed-time carrier.

No ordinary-norm equality, finite lattice norm, or evolution bound is
asserted. In particular an essential spatial supremum is not replaced by
an ordinary spatial supremum or a phase-space essential supremum.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic MeasureTheory Set Metric Filter
open scoped ENNReal Topology

noncomputable section

/-- Essential supremum preserves parameter lower semicontinuity on a
sequential parameter space. Only countable AE intersections are used;
there is no joint measurability or finite-measure premise. -/
theorem lowerSemicontinuous_parameterized_essSup
    {ι Ω : Type*} [TopologicalSpace ι] [SequentialSpace ι] [MeasurableSpace Ω]
    (μ : Measure Ω) (G : ι → Ω → ℝ≥0∞)
    (hG : ∀ z, LowerSemicontinuous (fun t => G t z)) :
    LowerSemicontinuous (fun t => essSup (G t) μ) := by
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro C
  apply isSeqClosed_iff_isClosed.mp
  intro u t hu ht
  refine essSup_le_of_ae_le C ?_
  have hbound (n : ℕ) : ∀ᵐ z ∂μ, G (u n) z ≤ C :=
    (ENNReal.ae_le_essSup (μ := μ) (G (u n))).mono (fun _ hz => hz.trans (hu n))
  filter_upwards [ae_all_iff.mpr hbound] with z hz
  exact ((hG z).isClosed_preimage C).mem_of_tendsto ht (Eventually.of_forall hz)

private theorem lowerSemicontinuous_indicator_of_isOpen
    {ι : Type*} [TopologicalSpace ι] {s : Set ι} (hs : IsOpen s)
    {g : ι → ℝ≥0∞} (hg : LowerSemicontinuous g) :
    LowerSemicontinuous (s.indicator g) := by
  classical
  intro t C hC
  by_cases ht : t ∈ s
  · have hvalue : C < g t := by simpa only [indicator_of_mem ht] using hC
    filter_upwards [hs.mem_nhds ht, hg t C hvalue] with u hu hval
    simpa only [indicator_of_mem hu] using hval
  · simp only [indicator_of_notMem ht, not_lt_zero] at hC

private theorem restrict_spatial_closedBall_eq_open (d : ℕ)
    (a : Boltzmann.Position d) :
    (volume : Measure (Boltzmann.Position d)).restrict {x | ‖x - a‖ ≤ Real.sqrt (d : ℝ)} =
      volume.restrict {x | ‖x - a‖ < bolLocalizationOpenRadius d} := by
  by_cases hd : d = 0
  · subst d
    congr 1
    ext x
    have same : x = a := Subsingleton.elim _ _
    simp [same, bolLocalizationOpenRadius]
  · have positive : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
    have nonzero : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr positive).ne'
    simp only [bolLocalizationOpenRadius, ite_eq_right hd]
    have hnull : volume {x : Boltzmann.Position d | ‖x - a‖ = Real.sqrt (d : ℝ)} = 0 := by
      simpa only [sphere, dist_eq_norm] using
        Measure.addHaar_sphere_of_ne_zero (volume : Measure (Boltzmann.Position d)) a nonzero
    have hne : ∀ᵐ x : Boltzmann.Position d ∂volume, ‖x - a‖ ≠ Real.sqrt (d : ℝ) := by
      simpa only [ae_iff, not_not] using hnull
    apply Measure.restrict_congr_set
    filter_upwards [hne] with x hx
    exact propext ⟨fun h => lt_of_le_of_ne h hx, fun h => h.le⟩

private theorem essSup_moving_spatial_indicator_eq {d : ℕ}
    (g : Boltzmann.Position d → ℝ≥0∞) (a b : Boltzmann.Position d) :
    essSup (fun x : Boltzmann.Position d =>
      if ‖x + b - a‖ < bolLocalizationOpenRadius d then g (x + b) else 0) volume =
      essSup g (volume.restrict {x : Boltzmann.Position d | ‖x - a‖ ≤ Real.sqrt (d : ℝ)}) := by
  classical
  let s := {x : Boltzmann.Position d | ‖x - a‖ < bolLocalizationOpenRadius d}
  have hs : MeasurableSet s :=
    (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const).measurableSet
  have hmap := (Homeomorph.addRight b).isClosedEmbedding.measurableEmbedding.essSup_map_measure
    (μ := (volume : Measure (Boltzmann.Position d))) (g := s.indicator g)
  change essSup (s.indicator g) (Measure.map (fun x => x + b) volume) =
    essSup (fun x => s.indicator g (x + b)) volume at hmap
  rw [(measurePreserving_add_right volume b).map_eq] at hmap
  rw [restrict_spatial_closedBall_eq_open]
  rw [← ENNReal.essSup_indicator_eq_essSup_restrict hs.nullMeasurableSet, hmap]
  rfl

/-- The exact all-velocity, spatial-essential cell quantity is lower
semicontinuous from characteristic lower semicontinuity alone. -/
theorem lowerSemicontinuous_iSup_essSup_position_of_characteristic
    {d : ℕ} {ι : Type*} [TopologicalSpace ι] [SequentialSpace ι]
    (τ : ι → ℝ) (hτ : Continuous τ) (beta : ι → ℝ)
    (f : ι → NonnegativePhaseDensity d)
    (hchar : ∀ w : Boltzmann.PhasePoint d,
      LowerSemicontinuous (fun t => bolIntegrand (beta t) (f t) (freeTransport (τ t) w)))
    (k : Fin d → ℤ) :
    LowerSemicontinuous (fun t => ⨆ v : Boltzmann.Velocity d,
      essSup (fun x : Boltzmann.Position d => bolIntegrand (beta t) (f t) (x, v))
        (volume.restrict {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})) := by
  classical
  apply lowerSemicontinuous_iSup
  intro v
  let G (t : ι) (x : Boltzmann.Position d) : ℝ≥0∞ :=
    if ‖x + τ t • v - latticePosition k‖ < bolLocalizationOpenRadius d then
      bolIntegrand (beta t) (f t) (freeTransport (τ t) (x, v)) else 0
  have hG (x : Boltzmann.Position d) : LowerSemicontinuous (fun t => G t x) := by
    have hopen : IsOpen {t : ι | ‖x + τ t • v - latticePosition k‖ < bolLocalizationOpenRadius d} := by
      apply isOpen_lt _ continuous_const
      fun_prop
    exact lowerSemicontinuous_indicator_of_isOpen hopen (hchar (x, v))
  have h := lowerSemicontinuous_parameterized_essSup
    (volume : Measure (Boltzmann.Position d)) G hG
  have heq (t : ι) : essSup (G t) volume =
      essSup (fun x : Boltzmann.Position d => bolIntegrand (beta t) (f t) (x, v))
        (volume.restrict {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)}) := by
    exact essSup_moving_spatial_indicator_eq
      (fun x => bolIntegrand (beta t) (f t) (x, v)) (latticePosition k) (τ t • v)
  simpa only [heq] using h

end

end Boltzmann.Estimates

namespace Boltzmann.Kinetic

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ} {T : ℝ} {initial : NonnegativePhaseDensity d}
  {f : TimeDependentDensity d}

private theorem spatialEssential_weighted_characteristic_continuous
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (beta : ℝ → ℝ) (hbeta : ContinuousOn beta (paperSolutionTimeInterval T))
    (w : Boltzmann.PhasePoint d) :
    Continuous (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} =>
      bolIntegrand (beta s.1) (f s.1) (freeTransport s.1 w)) := by
  have hreal := (solution.equation.characteristic_continuousOn w).domRestrict
  have hc : Continuous (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} =>
      ENNReal.ofReal (Real.exp (beta s.1 * ‖w.2‖ ^ 2) *
        (f s.1 (freeTransport s.1 w)).toReal)) :=
    ENNReal.continuous_ofReal.comp
      (((hbeta.domRestrict.mul_const _).rexp).mul hreal)
  apply hc.congr
  intro s
  rw [ENNReal.ofReal_mul (Real.exp_nonneg _), solution.ofReal_toReal s.1 s.2]
  rfl

/-- Actual characteristic continuity supplies spatial-essential local
time lower semicontinuity, with no evolved spatial regularity premise. -/
theorem FiniteIntervalClassicalBoltzmannSolution.lowerSemicontinuous_iSup_essSup_position_on_interval
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (beta : ℝ → ℝ) (hbeta : ContinuousOn beta (paperSolutionTimeInterval T))
    (k : Fin d → ℤ) :
    LowerSemicontinuous (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} =>
      ⨆ v : Boltzmann.Velocity d,
        essSup (fun x : Boltzmann.Position d => bolIntegrand (beta s.1) (f s.1) (x, v))
          (volume.restrict {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})) :=
  Boltzmann.Estimates.lowerSemicontinuous_iSup_essSup_position_of_characteristic
    (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} => s.1)
    continuous_subtype_val (fun s => beta s.1) (fun s => f s.1)
    (fun w => (spatialEssential_weighted_characteristic_continuous
      solution beta hbeta w).lowerSemicontinuous) k

/-- The actual lattice sum of the spatial-essential local quantities is
lower semicontinuous, including infinite values and closed-time endpoints. -/
theorem FiniteIntervalClassicalBoltzmannSolution.lowerSemicontinuous_tsum_iSup_essSup_position_on_interval
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (beta : ℝ → ℝ) (hbeta : ContinuousOn beta (paperSolutionTimeInterval T)) :
    LowerSemicontinuous (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} =>
      ∑' k : Fin d → ℤ, ⨆ v : Boltzmann.Velocity d,
        essSup (fun x : Boltzmann.Position d => bolIntegrand (beta s.1) (f s.1) (x, v))
          (volume.restrict {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})) :=
  lowerSemicontinuous_tsum fun k =>
    solution.lowerSemicontinuous_iSup_essSup_position_on_interval beta hbeta k

end

end Boltzmann.Kinetic
