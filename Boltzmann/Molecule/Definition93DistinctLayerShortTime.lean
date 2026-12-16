module

public import Boltzmann.Molecule.Definition75ChronologicalTimeSector
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# A fixed short-time window from two distinct original layers

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79, specifically the final paragraph of its proof.

The original numerical layer labels determine which endpoint of the FIRST
atom's original layer interval is relevant. Two real times in distinct
layers, separated by at most delta, force the first time into one fixed
interval beside that endpoint. Its native real volume is exactly ofReal
delta (hence length delta for delta nonnegative), not twice delta.

The pointwise statement even permits closed original layer windows; its
actual-domain consumer uses the existing strict domain (7.5), retaining
real subtraction in the lower endpoint and every original atom label.
No chronological schedule, parent-order replacement, contact law, source
identity, assumed covering interval, or endpoint-AE transport is required.
This supplies only the time-window fact, not the two-atom integral (9.26)
or the full bound of Proposition 9.3.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.DistinctLayerShortTime

open Classical MeasureTheory

noncomputable section

variable {M : RawIncidence}

/-- A window fixed by the original two layer labels and delta, independent
of the particular times. The chosen boundary belongs to the first atom. -/
def shortTimeWindow (layers : LayerData M) (tau : PositiveLayerWidth)
    (first second : M.Atom) (delta : ℝ) : Set ℝ :=
  if (layers.atomLayer first).1 < (layers.atomLayer second).1 then
    Set.Icc (definition75AtomLayerUpperTime layers tau first - delta)
      (definition75AtomLayerUpperTime layers tau first)
  else
    Set.Icc (definition75AtomLayerLowerTime layers tau first)
      (definition75AtomLayerLowerTime layers tau first + delta)

private theorem upper_le_lower_of_layer_lt
    (layers : LayerData M) (tau : PositiveLayerWidth) (first second : M.Atom)
    (ordered : (layers.atomLayer first).1 < (layers.atomLayer second).1) :
    definition75AtomLayerUpperTime layers tau first ≤
      definition75AtomLayerLowerTime layers tau second := by
  have separatedNat : (layers.atomLayer first).1 + 1 ≤ (layers.atomLayer second).1 :=
    Nat.succ_le_iff.mpr ordered
  have separatedReal : ((layers.atomLayer first).1 : ℝ) + 1 ≤
      ((layers.atomLayer second).1 : ℝ) := by exact_mod_cast separatedNat
  have separated : ((layers.atomLayer first).1 : ℝ) ≤
      ((layers.atomLayer second).1 : ℝ) - 1 := by linarith
  exact mul_le_mul_of_nonneg_right separated (NNReal.coe_nonneg tau.1)

/-- Actual layer separation and a short time gap force the first time
into the fixed one-sided window. No prior time ordering is assumed. -/
theorem mem_shortTimeWindow_of_layer_times
    (layers : LayerData M) (tau : PositiveLayerWidth) (first second : M.Atom)
    (different : layers.atomLayer first ≠ layers.atomLayer second)
    {timeFirst timeSecond delta : ℝ}
    (firstWindow : timeFirst ∈ Set.Icc
      (definition75AtomLayerLowerTime layers tau first)
      (definition75AtomLayerUpperTime layers tau first))
    (secondWindow : timeSecond ∈ Set.Icc
      (definition75AtomLayerLowerTime layers tau second)
      (definition75AtomLayerUpperTime layers tau second))
    (close : |timeFirst - timeSecond| ≤ delta) :
    timeFirst ∈ shortTimeWindow layers tau first second delta := by
  have lowerGap := (abs_le.mp close).1
  have upperGap := (abs_le.mp close).2
  by_cases ordered : (layers.atomLayer first).1 < (layers.atomLayer second).1
  · rw [shortTimeWindow, ite_eq_left ordered]
    have separated := upper_le_lower_of_layer_lt layers tau first second ordered
    exact ⟨by linarith [secondWindow.1], firstWindow.2⟩
  · have differentNat : (layers.atomLayer first).1 ≠ (layers.atomLayer second).1 := by
      intro equal
      exact different (Subtype.ext equal)
    have reversed : (layers.atomLayer second).1 < (layers.atomLayer first).1 := by omega
    rw [shortTimeWindow, ite_eq_right ordered]
    have separated := upper_le_lower_of_layer_lt layers tau second first reversed
    exact ⟨firstWindow.1, by linarith [secondWindow.2]⟩

/-- Direct pointwise consumer of the EXISTING original real-time domain D.
Its strict layer constraints imply the closed windows used above; no AE
identification of strict and closed intervals is invoked. -/
theorem time_mem_shortTimeWindow_of_mem_domain
    (layers : LayerData M) (tau : PositiveLayerWidth) (first second : M.Atom)
    (different : layers.atomLayer first ≠ layers.atomLayer second)
    {times : Definition73RealAtomTimes M} {delta : ℝ}
    (domain : times ∈ definition73RealAssociatedTimeDomain layers tau)
    (close : |times first - times second| ≤ delta) :
    times first ∈ shortTimeWindow layers tau first second delta := by
  have windows := (mem_definition73RealAssociatedTimeDomain_iff.mp domain).1
  exact mem_shortTimeWindow_of_layer_times layers tau first second different
    ⟨(windows first).1.le, (windows first).2.le⟩
    ⟨(windows second).1.le, (windows second).2.le⟩ close

/-- Exact measurable native real-time volume, including delta zero. The
formula is totalized for negative delta by the empty closed interval. -/
theorem shortTimeWindow_measurable_volume
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (first second : M.Atom) (delta : ℝ) :
    MeasurableSet (shortTimeWindow layers tau first second delta) ∧
      volume (shortTimeWindow layers tau first second delta) = ENNReal.ofReal delta := by
  unfold shortTimeWindow
  split_ifs
  all_goals
    refine ⟨measurableSet_Icc, ?_⟩
    rw [Real.volume_Icc]
    congr 1
    ring

end

end Boltzmann.Molecule.DistinctLayerShortTime
