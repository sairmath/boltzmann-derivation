module

public import Boltzmann.Molecule.Governing

/-!
# Actual event-time layers for a positive observation band

Assign an event at time `t` to the first positive closed grid interval
containing it, clamped to the final physical layer. At a grid boundary
this is one explicit admissible choice, not a uniqueness assertion. The
final layer uses the actual terminal time, exactly the existing prescribed
window. The construction preserves `tau` and the given positive layer count;
it neither silently substitutes a single layer nor repairs the zero-layer
first-band interface. Atomless particle lines can span the whole observation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open scoped NNReal

namespace Boltzmann.Molecule

/-- The displayed nonempty physical layer range is exactly `[1,ell]`. -/
def alexanderObservationBounds (ell : ℕ) (positive : 1 ≤ ell) : LayerBounds :=
  ⟨1, ell, positive⟩

/-- First positive incoming grid layer, clamped to the actual final layer.
The clamp implements the longer final window without changing event times. -/
def alexanderObservationLayerIndex (ell : ℕ) (tau t : ℝ≥0) : ℕ :=
  min ell (max 1 (Nat.ceil (t / tau)))

/-- Physical time order gives non-strict physical layer order. -/
theorem alexanderObservationLayerIndex_mono (ell : ℕ) (tau : ℝ≥0) :
    Monotone (alexanderObservationLayerIndex ell tau) := by
  intro t u order
  apply min_le_min_left
  apply max_le_max_left
  exact Nat.ceil_mono (div_le_div_of_nonneg_right order zero_le)

/-- A positive observation band never assigns an event to layer zero. -/
theorem alexanderObservationLayerIndex_positive (ell : ℕ) (positive : 1 ≤ ell) (tau t : ℝ≥0) :
    1 ≤ alexanderObservationLayerIndex ell tau t :=
  le_min positive (le_max_left _ _)

/-- No assigned event layer lies beyond the displayed final layer. -/
theorem alexanderObservationLayerIndex_le (ell : ℕ) (tau t : ℝ≥0) :
    alexanderObservationLayerIndex ell tau t ≤ ell := min_le_left _ _

/-- The preceding grid endpoint is never later than the actual event.
Time zero is assigned to the first layer and retained explicitly. -/
theorem alexanderObservationLayerIndex_lower (ell : ℕ) {tau : ℝ≥0}
    (positive : 0 < tau) (t : ℝ≥0) :
    (((alexanderObservationLayerIndex ell tau t - 1 : ℕ) : ℝ≥0) * tau) ≤ t := by
  by_cases small : alexanderObservationLayerIndex ell tau t ≤ 1
  · have zero : alexanderObservationLayerIndex ell tau t - 1 = 0 := by omega
    simp only [zero, Nat.cast_zero, zero_mul, zero_le]
  · have bound : alexanderObservationLayerIndex ell tau t ≤ Nat.ceil (t / tau) := by
      have bound := min_le_right ell (max 1 (Nat.ceil (t / tau)))
      change alexanderObservationLayerIndex ell tau t ≤ _ at bound
      rcases le_max_iff.mp bound with impossible | enough
      · exact (small impossible).elim
      · exact enough
    have predecessor : alexanderObservationLayerIndex ell tau t - 1 < Nat.ceil (t / tau) := by
      omega
    have before : ((alexanderObservationLayerIndex ell tau t - 1 : ℕ) : ℝ≥0) < t / tau :=
      Nat.lt_ceil.mp predecessor
    exact ((lt_div_iff₀ positive).mp before).le

/-- A non-final assigned layer contains the event below its usual upper
grid endpoint; only the final layer may extend to the actual terminal. -/
theorem alexanderObservationLayerIndex_upper_of_lt (ell : ℕ) {tau : ℝ≥0}
    (positive : 0 < tau) (t : ℝ≥0)
    (earlier : alexanderObservationLayerIndex ell tau t < ell) :
    t ≤ (alexanderObservationLayerIndex ell tau t : ℝ≥0) * tau := by
  have raw : alexanderObservationLayerIndex ell tau t = max 1 (Nat.ceil (t / tau)) := by
    exact min_eq_right (le_of_not_gt (fun opposite => by
      have same : alexanderObservationLayerIndex ell tau t = ell := min_eq_left opposite.le
      exact (ne_of_lt earlier) same))
  apply (div_le_iff₀ positive).mp
  have castBound : (Nat.ceil (t / tau) : ℝ≥0) ≤
      (alexanderObservationLayerIndex ell tau t : ℝ≥0) := by
    exact_mod_cast (show Nat.ceil (t / tau) ≤ alexanderObservationLayerIndex ell tau t by
      rw [raw]
      exact le_max_right _ _)
  exact (Nat.le_ceil (t / tau)).trans castBound

/-- The same actual event receives a literal finite physical layer. -/
def alexanderObservationLayer (ell : ℕ) (positive : 1 ≤ ell) (tau t : ℝ≥0) :
    AtomLayer (alexanderObservationBounds ell positive) :=
  ⟨alexanderObservationLayerIndex ell tau t,
    Finset.mem_Icc.mpr ⟨alexanderObservationLayerIndex_positive ell positive tau t,
      alexanderObservationLayerIndex_le ell tau t⟩⟩

end Boltzmann.Molecule
