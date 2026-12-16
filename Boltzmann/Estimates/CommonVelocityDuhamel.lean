module

public import Boltzmann.Estimates.DuhamelCharacteristicContinuity
public import Mathlib.Topology.Bases

/-!
# One velocity event for every admitted Duhamel time and position

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the literal formula (A.6). The candidate is fixed throughout.
Only the velocity events for a countable dense sequence of admitted
times are intersected. At each resulting velocity and every spatial
characteristic base, both sides are continuous in target time: the
candidate by the stated characteristic continuity, and its actual
collision primitive by pointwise Gaussian decay and joint measurability.

The initial term becomes constant along the characteristic, so no
initial time or spatial regularity is needed. Closed equality extends
from dense admitted times to all of the literal closed interval. Exact
inverse free transport then returns to every physical position.

The output is ONE velocity-AE event supporting ALL admitted times and
ALL positions, not an every-velocity equation. The time interval may be
a singleton, and dimension zero is included. No candidate equation,
collision time continuity, or time-integrability hypothesis is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory Set

noncomputable section

/-- For the SAME candidate, each-target spatial Duhamel equality and
genuine characteristic time continuity give a common velocity event for
every admitted target and every spatial point. The actual collision
primitive continuity is derived from pointwise Gaussian bounds, not assumed. -/
theorem ae_velocity_forall_time_forall_position_duhamel_of_characteristic_continuous
    {d : ℕ} {T A b : ℝ} {initial : NonnegativePhaseDensity d}
    {f : TimeDependentDensity d}
    (finite : IntervalCollisionIntegralsFinite T f)
    (hf : Measurable (fun p : {s : ℝ // s ∈ paperSolutionTimeInterval T} ×
      Boltzmann.PhasePoint d ↦ f p.1.1 p.2))
    (hb : 0 < b) (hT : 0 ≤ T)
    (source : ∀ s ∈ paperSolutionTimeInterval T, ∀ z : Boltzmann.PhasePoint d,
      f s z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)))
    (hchar : ∀ w : Boltzmann.PhasePoint d,
      Continuous (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} ↦
        (f s.1 (freeTransport s.1 w)).toReal))
    (heach : ∀ t ∈ paperSolutionTimeInterval T,
      ∀ᵐ v : Boltzmann.Velocity d ∂volume, ∀ x : Boltzmann.Position d,
        (f t (x, v)).toReal = (transportDensity t initial (x, v)).toReal +
          ∫ s in (0 : ℝ)..t, intervalDuhamelIntegrand T f finite t (x, v) s) :
    ∀ᵐ v : Boltzmann.Velocity d ∂volume,
      ∀ t ∈ paperSolutionTimeInterval T, ∀ x : Boltzmann.Position d,
        (f t (x, v)).toReal = (transportDensity t initial (x, v)).toReal +
          ∫ s in (0 : ℝ)..t, intervalDuhamelIntegrand T f finite t (x, v) s := by
  let I := {s : ℝ // s ∈ paperSolutionTimeInterval T}
  letI : Nonempty I := ⟨⟨0, le_rfl, hT⟩⟩
  let q : ℕ → I := TopologicalSpace.denseSeq I
  have hq : DenseRange q := TopologicalSpace.denseRange_denseSeq I
  have hcountable : ∀ᵐ v : Boltzmann.Velocity d ∂volume,
      ∀ n : ℕ, ∀ x : Boltzmann.Position d,
        (f (q n).1 (x, v)).toReal =
          (transportDensity (q n).1 initial (x, v)).toReal +
            ∫ s in (0 : ℝ)..(q n).1,
              intervalDuhamelIntegrand T f finite (q n).1 (x, v) s :=
    ae_all_iff.mpr fun n ↦ heach (q n).1 (q n).2
  filter_upwards [hcountable] with v hv
  have hall (y : Boltzmann.Position d) (t : I) :
      (f t.1 (freeTransport t.1 (y, v))).toReal = (initial (y, v)).toReal +
        ∫ s in (0 : ℝ)..t.1,
          intervalDuhamelIntegrand T f finite t.1 (freeTransport t.1 (y, v)) s := by
    have hintegral : Continuous (fun s : I ↦
        ∫ a in (0 : ℝ)..s.1,
          intervalDuhamelIntegrand T f finite s.1 (freeTransport s.1 (y, v)) a) :=
      (continuous_intervalDuhamelIntegral_on_characteristic_of_pointwise_gaussian
        finite hf hb source (y, v)).comp continuous_subtype_val
    have hclosed : IsClosed {s : I |
        (f s.1 (freeTransport s.1 (y, v))).toReal = (initial (y, v)).toReal +
          ∫ a in (0 : ℝ)..s.1,
            intervalDuhamelIntegrand T f finite s.1 (freeTransport s.1 (y, v)) a} :=
      isClosed_eq (hchar (y, v)) (continuous_const.add hintegral)
    have hsubset : range q ⊆ {s : I |
        (f s.1 (freeTransport s.1 (y, v))).toReal = (initial (y, v)).toReal +
          ∫ a in (0 : ℝ)..s.1,
            intervalDuhamelIntegrand T f finite s.1 (freeTransport s.1 (y, v)) a} := by
      rintro _ ⟨n, rfl⟩
      have h := hv n (freeTransport (q n).1 (y, v)).1
      change (f (q n).1 (freeTransport (q n).1 (y, v))).toReal =
        (transportDensity (q n).1 initial (freeTransport (q n).1 (y, v))).toReal +
          ∫ s in (0 : ℝ)..(q n).1,
            intervalDuhamelIntegrand T f finite (q n).1 (freeTransport (q n).1 (y, v)) s at h
      simpa only [Set.mem_ofPred_eq, transportDensity, ← freeTransport_add, neg_add_cancel,
        freeTransport_zero] using h
    exact closure_minimal hsubset hclosed (hq t)
  intro t ht x
  have h := hall (x + (-t) • v) (⟨t, ht⟩ : I)
  have hcancel : freeTransport t (x + (-t) • v, v) = (x, v) := by
    simp only [freeTransport, neg_smul, add_assoc, neg_add_cancel, add_zero]
  rw [hcancel] at h
  exact h

end

end Boltzmann.Kinetic
