module

public import Boltzmann.Estimates.ActualOneFixedTopExternalPositionGain

/-!
# Actual fixed-top top-position-pair source bound


Locked Proposition9.2(1), the position-pair alternative of (9.14), and
its signed-time proof on printed75--78. The original retained edge is
TOP0 and the literal supported pair is TOP0/TOP1, for BOTH C and O.

For EACH supplied fixed tuple, the actual retained-fixed-top source
reads the original TOP0 phase back exactly almost everywhere. Choose
the external center to be that fixed TOP0 position. A measurable
top1-to-center cutoff then agrees with the SAME original measurable
real Q on this source, using the literal original top-pair support.
The existing actual external-position theorem supplies the native
full-tube K, source L1 and signed estimate. Source-AE congruence returns
all three conclusions for Q without redoing angular integration.

Original clock [a,b], both top speed bounds on nonzero Q, native sphere
and phase volumes, and associated epsilon normalization remain.
C retains its genuine reflected clock and O its original clock through
the existing provider. No center/readback/source law, fixed-position,
fixed-speed, finite-source or input-L1 premise is supplied. This is not
a duplicate own-norm result, a pair union, an ambient-AE restriction,
unrestricted Delta or full Proposition9.2/Section6 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOneFixedTopTopPositionPairBound

open Classical MeasureTheory
open RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

/-- The literal original top pair reduces on each actual source to a
fixed-center external tube without changing Q or the native coefficient. -/
theorem retainedFixedTop_bound_of_original_top_position_pair_support
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (one : M.atomCount = 1)
    (top_shape : ∀ edge : M.Edge, M.IsTopEnd edge ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0)
    {epsilon : ℝ} (he : 0 < epsilon) (fixed : FixedTopPhase d M)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B a b R rho r : ℝ)
    (hB : 0 ≤ B) (hR : 0 ≤ R) (hrho : 0 ≤ rho)
    (hr : 0 < r) (hrOne : r ≤ 1) (hscale : |epsilon| + rho ≤ 2 * r)
    (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)) ∈ Set.Icc a b ∧
      ‖(state.1 ((presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0)).2‖ ≤ R ∧
      ‖(state.1 ((presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 1)).2‖ ≤ R ∧
      ‖(state.1 ((presentations (schedule.atomAt
          (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0)).1 -
        (state.1 ((presentations (schedule.atomAt
          (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 1)).1‖ ≤ rho) :
    let h := |epsilon| + rho
    let C : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal (2 * R)
    let V : ℝ≥0∞ := C * HardSphere.collisionSphereMeasure d Set.univ *
      volume (Metric.closedBall (0 : Velocity d) R)
    let A : ℝ≥0∞ := C * HardSphere.collisionSphereMeasure d Set.univ *
      (Estimates.euclideanBallVolumeConstant d * (2 : ℝ≥0∞) ^ (d - 1))
    let K : ℝ≥0∞ := V * ENNReal.ofReal (2 * r) +
      ENNReal.ofReal (1 + |Real.log r| / Real.log 2) *
        (A * ENNReal.ofReal (4 * h)) +
      A * ENNReal.ofReal h * volume (Set.Icc a b)
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
        (∫⁻ state, ENNReal.ofReal |Q state|
          ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) ≤ K ∧
      Integrable Q (retainedFixedTopKernel schedule hpath presentations epsilon fixed) ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed| ≤
        K.toReal := by
  let atom := schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)
  let presentation := presentations atom
  let first : FixedTopEdge M :=
    ⟨⟨presentation.topEdgeAtSlot 0, (top_shape _).mpr (Or.inl rfl)⟩,
      (fixed_shape _).mpr rfl⟩
  let center := (fixed first).1
  let target : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    {state | ‖(state.1 (presentation.topEdgeAtSlot 1)).1 - center‖ ≤ rho}
  let cutoff := target.indicator Q
  have measurable_target : MeasurableSet target := by
    apply measurableSet_le _ measurable_const
    fun_prop
  have measurable_cutoff : Measurable cutoff := hQ.indicator measurable_target
  have source_equal :
      cutoff =ᵐ[retainedFixedTopKernel schedule hpath presentations epsilon fixed] Q := by
    filter_upwards [retainedFixedTopKernel_ae_readback
      schedule hpath presentations epsilon fixed] with state same
    by_cases zero : Q state = 0
    · simp [cutoff, Set.indicator_apply, zero]
    · have first_read : state.1 (presentation.topEdgeAtSlot 0) = fixed first :=
        congrArg (fun values : FixedTopPhase d M => values first) same
      have proximity :
          ‖(state.1 (presentation.topEdgeAtSlot 0)).1 -
            (state.1 (presentation.topEdgeAtSlot 1)).1‖ ≤ rho :=
        (support state zero).2.2.2
      rw [first_read] at proximity
      have member : state ∈ target :=
        (norm_sub_rev _ _).le.trans proximity
      exact Set.indicator_of_mem member Q
  have cutoff_bound (state : Definition73AllEdgeRealAssociatedVariables d M) :
      |cutoff state| ≤ B := by
    by_cases member : state ∈ target
    · simpa only [cutoff, Set.indicator_of_mem member] using bound state
    · simpa only [cutoff, Set.indicator_of_notMem member, abs_zero] using hB
  have cutoff_support (state : Definition73AllEdgeRealAssociatedVariables d M)
      (nonzero : cutoff state ≠ 0) :
      state.2 atom ∈ Set.Icc a b ∧
      (state.1 (presentation.topEdgeAtSlot 0)).2 ∈ Metric.closedBall 0 R ∧
      (state.1 (presentation.topEdgeAtSlot 1)).2 ∈ Metric.closedBall 0 R ∧
      ‖(state.1 (presentation.topEdgeAtSlot 1)).1 - center‖ ≤ rho := by
    have member : state ∈ target := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside Q)
    have original : Q state ≠ 0 := by
      simpa only [cutoff, Set.indicator_of_mem member] using nonzero
    refine ⟨(support state original).1, ?_, ?_, member⟩
    · simpa only [Metric.mem_closedBall, dist_zero_right] using
        (support state original).2.1
    · simpa only [Metric.mem_closedBall, dist_zero_right] using
        (support state original).2.2.1
  have low :=
    ActualOneFixedTopExternalPositionGain.retainedFixedTop_bound_of_original_top_position_support
      hd schedule hpath presentations one top_shape fixed_shape he fixed cutoff measurable_cutoff
      B a b R rho r center hB hR hrho hr hrOne hscale cutoff_bound cutoff_support
  have norm_eq :
      (∫⁻ state, ENNReal.ofReal |cutoff state|
        ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) =
      ∫⁻ state, ENNReal.ofReal |Q state|
        ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed := by
    apply lintegral_congr_ae
    filter_upwards [source_equal] with state same
    rw [same]
  have integral_eq :
      (∫ state, cutoff state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) =
        ∫ state, Q state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed :=
    integral_congr_ae source_equal
  refine ⟨?_, low.2.1.congr source_equal, ?_⟩
  · simpa only [norm_eq] using low.1
  · simpa only [integral_eq] using low.2.2

end

end Boltzmann.Molecule.ActualOneFixedTopTopPositionPairBound
