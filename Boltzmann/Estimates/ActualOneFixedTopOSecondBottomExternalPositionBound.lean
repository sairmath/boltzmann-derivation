module

public import Boltzmann.Estimates.ActualOneFixedTopExternalPositionGain
public import Boltzmann.Molecule.Definition73FixedTopContactSupport

/-!
# Original O second-bottom external-position bound at an actual fixed top


Locked arXiv:2408.07818v3, equations (9.1), (9.5), and the third
alternative of (9.14), printed pages 75--78. The fixed edge is original
TOP0; the supported original BOTTOM1 position is near an arbitrary
external center. BOTTOM1 is legal for O, unlike BOTTOM0 on the fixed
serial line, for which no gain is asserted.

The actual retained-fixed-top kernel satisfies original contact at EACH
supplied fixed tuple. Its O serial-output equation gives literal equality
of incoming and outgoing PHASE pairs. Projecting the second position
therefore gives TOP1.position = BOTTOM1.position source-AE. This is not
inferred from equal norms of position or velocity gaps.

A measurable TOP1 external-position cutoff agrees with the SAME original
real Q on that actual source. The existing TOP1 full-tube estimate yields
the unchanged native K with h=abs(epsilon)+rho, original signed interval
[a,b], and native sphere and velocity volume. For O its clock is unchanged.
Source-AE congruence transfers the normalized nonnegative estimate,
unscaled source L1 and signed K.toReal bound. All original time and speed
support is retained; in particular no independent fixed-speed, source
identity, readback, finite-source or input-L1 premise is added.

This is only the legal O BOTTOM1 external-position bound. It asserts no
ambient-AE restriction, excluded O BOTTOM0 gain, logarithmic/own-norm
endpoint, profile/physical-operator identification or full Proposition9.2.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOneFixedTopOSecondBottomExternalPositionBound

open Classical MeasureTheory
open RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

/-- Literal O contact coordinates transfer original BOTTOM1 proximity to
the existing TOP1 full tube on each actual retained-fixed-top source. -/
theorem retainedFixedTop_bound_of_original_O_second_bottom_external_position_support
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
    (hO : M.atomKind (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)) = .O)
    {epsilon : ℝ} (he : 0 < epsilon) (fixed : FixedTopPhase d M)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B a b R rho r : ℝ) (center : Position d)
    (hB : 0 ≤ B) (hR : 0 ≤ R) (hrho : 0 ≤ rho)
    (hr : 0 < r) (hrOne : r ≤ 1) (hscale : |epsilon| + rho ≤ 2 * r)
    (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)) ∈ Set.Icc a b ∧
      (state.1 ((presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0)).2 ∈
          Metric.closedBall 0 R ∧
      (state.1 ((presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 1)).2 ∈
          Metric.closedBall 0 R ∧
      ‖(state.1 ((presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).bottomEdgeAtSlot 1)).1 - center‖ ≤ rho) :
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
  have kindO : M.atomKind atom = .O := hO
  let target : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    {state | ‖(state.1 (presentation.topEdgeAtSlot 1)).1 - center‖ ≤ rho}
  let cutoff := target.indicator Q
  have measurable_target : MeasurableSet target := by
    apply measurableSet_le _ measurable_const
    fun_prop
  have measurable_cutoff : Measurable cutoff := hQ.indicator measurable_target
  have source_equal :
      cutoff =ᵐ[retainedFixedTopKernel schedule hpath presentations epsilon fixed] Q := by
    filter_upwards [FixedTopContactSupport.retainedFixedTopKernel_ae_contact
      schedule hpath presentations he fixed] with state regular
    have output : (presentations atom).outgoingPhasePair state.1 =
        (presentations atom).incomingPhasePair state.1 := by
      simpa only [kindO, definition73SerialOutput] using (regular atom).2.2
    have second_position :
        (state.1 (presentation.topEdgeAtSlot 1)).1 =
          (state.1 (presentation.bottomEdgeAtSlot 1)).1 :=
      congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.1) output
    by_cases zero : Q state = 0
    · simp [cutoff, Set.indicator_apply, zero]
    · have member : state ∈ target := by
        change ‖(state.1 (presentation.topEdgeAtSlot 1)).1 - center‖ ≤ rho
        rw [second_position]
        exact (support state zero).2.2.2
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
    exact ⟨(support state original).1, (support state original).2.1,
      (support state original).2.2.1, member⟩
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

end Boltzmann.Molecule.ActualOneFixedTopOSecondBottomExternalPositionBound
