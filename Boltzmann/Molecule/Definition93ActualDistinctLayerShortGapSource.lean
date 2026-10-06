module

public import Boltzmann.Molecule.Definition93DistinctLayerShortTime
public import Boltzmann.Molecule.Definition92ActualOneFixedTimeWindowBound

/-!
# Original distinct-layer short gaps bound the same retained source

Locked arXiv:2408.07818v3,
Proposition 9.3(1), the final paragraph on printed page 79, following the
complete proof on printed pages 78--79.

The ORIGINAL incidence N and its two original atoms remain separate from
the local one-atom source incidence M. On nonzero-Q support an original
time-domain witness identifies its first clock with the literal local
clock and has a short gap to its second clock. The proved original-layer
theorem determines one fixed one-sided interval; no covering interval is
assumed. Its midpoint and radius delta/2 retain the exact width delta.

The same measurable real Q, original local fixed tuple, epsilon factor,
incoming speed support and unnormalized sphere measure enter the existing
time-window source theorem. This derives the normalized absolute bound,
UNSCALED source integrability and signed bound without a fixed-speed or
L1 premise. Neither a measurable choice of original times nor an equality
between the original two-atom and local one-atom carriers is used.

Constructing that original-domain witness from the actual reconstructed
second clock remains separate, as does the native mixed-fixed cutting
measure identity (9.26). No contact-law, physical-indicator, essential-
supremum or full Proposition 9.3 conclusion is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualDistinctLayerShortGapSource

open Classical MeasureTheory
open RetainedFixedBottomDisintegration
open scoped ENNReal

noncomputable section

/-- An original-domain short-gap witness in two distinct original layers
removes the supplied-window premise from the actual same-Q source bound.
The exact time width is delta, not twice delta. -/
theorem retainedFixedBottom_bound_of_original_distinct_layer_short_gap
    {M N : RawIncidence} {d : ℕ} (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0)
    (layers : LayerData N) (tau : PositiveLayerWidth) (first second : N.Atom)
    (different : layers.atomLayer first ≠ layers.atomLayer second)
    {epsilon : ℝ} (he : 0 < epsilon) (fixed : FixedBottomPhase d M)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B delta R₁ R₂ : ℝ)
    (hB : 0 ≤ B) (hdelta : 0 ≤ delta) (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      ‖(state.1 ((presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0)).2‖ ≤ R₁ ∧
      ‖(state.1 ((presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)).2‖ ≤ R₂ ∧
      ∃ times : Definition73RealAtomTimes N,
        times ∈ definition73RealAssociatedTimeDomain layers tau ∧
        times first = state.2 (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) ∧
        |times first - times second| ≤ delta) :
    let K : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal (R₁ + R₂) *
      ENNReal.ofReal delta * HardSphere.collisionSphereMeasure d Set.univ *
      volume (Metric.closedBall (0 : Velocity d) R₂)
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
        (∫⁻ state, ENNReal.ofReal |Q state|
          ∂retainedFixedBottomKernel schedule presentations epsilon fixed) ≤ K ∧
    Integrable Q (retainedFixedBottomKernel schedule presentations epsilon fixed) ∧
    |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed| ≤
      B * (R₁ + R₂) * delta *
        (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (volume (Metric.closedBall (0 : Velocity d) R₂)).toReal := by
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let presentation := presentations atom
  let tstar : ℝ :=
    if (layers.atomLayer first).1 < (layers.atomLayer second).1 then
      definition75AtomLayerUpperTime layers tau first - delta / 2
    else
      definition75AtomLayerLowerTime layers tau first + delta / 2
  have centered_window : Set.Icc (tstar - delta / 2) (tstar + delta / 2) =
      DistinctLayerShortTime.shortTimeWindow layers tau first second delta := by
    dsimp only [tstar, DistinctLayerShortTime.shortTimeWindow]
    split_ifs
    · exact congrArg₂ (fun a b : ℝ => Set.Icc a b) (by ring) (by ring)
    · exact congrArg₂ (fun a b : ℝ => Set.Icc a b) (by ring) (by ring)
  have projected (state : Definition73AllEdgeRealAssociatedVariables d M)
      (nonzero : Q state ≠ 0) :
      state.2 atom ∈ Set.Icc (tstar - delta / 2) (tstar + delta / 2) ∧
        (state.1 (presentation.bottomEdgeAtSlot 0)).2 ∈ Metric.closedBall 0 R₁ ∧
        (state.1 (presentation.bottomEdgeAtSlot 1)).2 ∈ Metric.closedBall 0 R₂ := by
    obtain ⟨speed₁, speed₂, times, domain, clock, close⟩ := support state nonzero
    have window := DistinctLayerShortTime.time_mem_shortTimeWindow_of_mem_domain
      layers tau first second different domain close
    rw [clock] at window
    refine ⟨?_, ?_, ?_⟩
    · rw [centered_window]
      exact window
    · simpa only [Metric.mem_closedBall, dist_zero_right] using speed₁
    · simpa only [Metric.mem_closedBall, dist_zero_right] using speed₂
  have low := ActualOneFixedTimeWindowBound.retainedFixedBottom_bound_of_original_time_support
    hd schedule hpath presentations one bottom_shape fixed_shape he fixed Q hQ
    B tstar (delta / 2) R₁ R₂ hB (div_nonneg hdelta (by norm_num)) hR₁ hR₂
    bound projected
  have window_volume :
      volume (Set.Icc (tstar - delta / 2) (tstar + delta / 2)) =
        ENNReal.ofReal delta := by
    rw [centered_window]
    exact (DistinctLayerShortTime.shortTimeWindow_measurable_volume
      layers tau first second delta).2
  have twice_radius : 2 * (delta / 2) = delta := by ring
  refine ⟨?_, low.2.1, ?_⟩
  · simpa only [window_volume] using low.1
  · simpa only [twice_radius] using low.2.2

end

end Boltzmann.Molecule.ActualDistinctLayerShortGapSource
