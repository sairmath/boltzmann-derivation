module

public import Boltzmann.Molecule.Definition93DistinctLayerShortTime

/-!
# Reflected local windows from the unchanged original real-time domain

Locked arXiv:2408.07818v3, Proposition 9.3(1),
complete printed pages 78--79, especially the final distinct-layer
paragraph. The two-fixed-top C route uses local time minus the original
first clock. The original full time tuple remains in D throughout.

Reflection exchanges the two endpoints of the first original layer
interval and preserves its exact native volume tau. Likewise, the one
fixed shortTimeWindow supplied by distinct original layers reflects to
one interval of exact volume ofReal delta, not twice that volume. The
volume statement is independent of a time witness and includes delta
zero and the empty-interval totalization for negative delta.

Original layer zero and real subtraction in its lower endpoint are
retained. No negated tuple is asserted to belong to D, no original causal
order is changed, and no source, AE, contact or full gain is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalTwoTopReflectedWindows

open MeasureTheory

noncomputable section

private theorem reflected_Icc (lower upper : ℝ) :
    {time : ℝ | -time ∈ Set.Icc lower upper} = Set.Icc (-upper) (-lower) := by
  ext time
  change (lower ≤ -time ∧ -time ≤ upper) ↔ (-upper ≤ time ∧ time ≤ -lower)
  constructor
  · intro bounds
    exact ⟨by linarith [bounds.2], by linarith [bounds.1]⟩
  · intro bounds
    exact ⟨by linarith [bounds.2], by linarith [bounds.1]⟩

/-- The reflected local first clock lies in the reflected ORIGINAL layer
interval, whose native real volume is exactly the original layer width. -/
theorem reflected_layer_window_of_mem_domain
    {M : RawIncidence} (layers : LayerData M) (tau : PositiveLayerWidth)
    (first : M.Atom) {times : Definition73RealAtomTimes M}
    (domain : times ∈ definition73RealAssociatedTimeDomain layers tau) :
    let window := Set.Icc (-definition75AtomLayerUpperTime layers tau first)
      (-definition75AtomLayerLowerTime layers tau first);
    -times first ∈ window ∧ MeasurableSet window ∧
      volume window = ENNReal.ofReal (tau.1 : ℝ) := by
  have original := (mem_definition73RealAssociatedTimeDomain_iff.mp domain).1 first
  have originalWindow : times first ∈ Set.Icc
      (definition75AtomLayerLowerTime layers tau first)
      (definition75AtomLayerUpperTime layers tau first) :=
    ⟨original.1.le, original.2.le⟩
  refine ⟨⟨neg_le_neg originalWindow.2, neg_le_neg originalWindow.1⟩,
    measurableSet_Icc, ?_⟩
  rw [Real.volume_Icc]
  congr 1
  dsimp only [definition75AtomLayerLowerTime, definition75AtomLayerUpperTime]
  ring

/-- Every original-domain short-gap witness puts the reflected first
clock in the reflection of the SAME fixed one-sided short window. -/
theorem neg_time_mem_reflected_shortTimeWindow_of_mem_domain
    {M : RawIncidence} (layers : LayerData M) (tau : PositiveLayerWidth)
    (first second : M.Atom)
    (different : layers.atomLayer first ≠ layers.atomLayer second)
    {times : Definition73RealAtomTimes M} {delta : ℝ}
    (domain : times ∈ definition73RealAssociatedTimeDomain layers tau)
    (close : |times first - times second| ≤ delta) :
    -times first ∈ {time : ℝ |
      -time ∈ DistinctLayerShortTime.shortTimeWindow layers tau first second delta} := by
  change -(-times first) ∈
    DistinctLayerShortTime.shortTimeWindow layers tau first second delta
  simpa only [neg_neg] using
    DistinctLayerShortTime.time_mem_shortTimeWindow_of_mem_domain
      layers tau first second different domain close

/-- Reflection preserves the exact single-window volume for every real
delta, including zero and negative delta, without a time-support premise. -/
theorem reflected_shortTimeWindow_measurable_volume
    {M : RawIncidence} (layers : LayerData M) (tau : PositiveLayerWidth)
    (first second : M.Atom) (delta : ℝ) :
    MeasurableSet {time : ℝ |
      -time ∈ DistinctLayerShortTime.shortTimeWindow layers tau first second delta} ∧
      volume {time : ℝ |
        -time ∈ DistinctLayerShortTime.shortTimeWindow layers tau first second delta} =
          ENNReal.ofReal delta := by
  unfold DistinctLayerShortTime.shortTimeWindow
  split_ifs
  all_goals
    simp only [reflected_Icc]
    refine ⟨measurableSet_Icc, ?_⟩
    rw [Real.volume_Icc]
    congr 1
    ring

end

end Boltzmann.Molecule.OriginalTwoTopReflectedWindows
