module

public import Boltzmann.Molecule.ActualOneFixedTopCrossVelocityBound
public import Boltzmann.Molecule.ActualFixedTopVelocityPairSupport

/-!
# Actual fixed-top second cross-velocity source bound


Locked Proposition9.2(1)/(9.14)/(9.21), complete printed75--78.
The original C top1/bottom0 gap equals top0/bottom1 on the genuine
retained-fixed-top source for EVERY supplied fixed tuple. The measurable
canonical-gap cutoff agrees source-AE with the SAME original Q; the
proved first-cross cylinder estimate supplies normalized domination,
unscaled source L1 and its signed bound with unchanged native constants.

Both original top speed cutoffs remain only on nonzero-Q support. The
original signed clock, native measures, normalization, fixed top0 and
C-only restriction remain. No extra contact, readback, source-law, L1,
finite-mass or ambient-AE trace premise is introduced. No O serial gain,
unrestricted Delta or full Proposition9.2/Section6 closure is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOneFixedTopSecondCrossVelocityBound

open Classical MeasureTheory
open RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

/-- The second C cross pair reduces on the actual source to the first
cross pair, preserving its original two-speed cylinder majorant. -/
theorem retainedFixedTop_bound_of_original_second_cross_velocity_support
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (top_shape : ∀ edge : M.Edge, M.IsTopEnd edge ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0)
    (hC : M.atomKind (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)) = .C)
    {epsilon : ℝ} (he : 0 < epsilon) (fixed : FixedTopPhase d M)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B a b R delta : ℝ) (hB : 0 ≤ B) (hR : 0 ≤ R) (hdelta : 0 ≤ delta)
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
          (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 1)).2 -
        (state.1 ((presentations (schedule.atomAt
          (⟨0, by omega⟩ : Fin M.atomCount))).bottomEdgeAtSlot 0)).2‖ ≤ delta) :
    let K : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal (2 * R) *
      volume (Set.Icc a b) * HardSphere.collisionSphereMeasure d Set.univ *
      (ENNReal.ofReal (2 * R) * ENNReal.ofReal (2 * delta) ^ (d - 1))
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
        (∫⁻ state, ENNReal.ofReal |Q state|
          ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) ≤ K ∧
    Integrable Q (retainedFixedTopKernel schedule hpath presentations epsilon fixed) ∧
    |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed| ≤
      B * (2 * R) * (volume (Set.Icc a b)).toReal *
        (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (2 * R) * (2 * delta) ^ (d - 1) := by
  let atom := schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)
  let presentation := presentations atom
  let target : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    {state | ‖(state.1 (presentation.topEdgeAtSlot 0)).2 -
      (state.1 (presentation.bottomEdgeAtSlot 1)).2‖ ≤ delta}
  let cutoff := target.indicator Q
  have measurable_target : MeasurableSet target := by
    apply measurableSet_le _ measurable_const
    fun_prop
  have measurable_cutoff : Measurable cutoff := hQ.indicator measurable_target
  have source_equal :
      cutoff =ᵐ[retainedFixedTopKernel schedule hpath presentations epsilon fixed] Q := by
    filter_upwards [ActualFixedTopVelocityPairSupport.retainedFixedTopKernel_ae_C_velocity_pairs
      schedule hpath presentations he fixed atom hC] with state same
    by_cases zero : Q state = 0
    · simp [cutoff, Set.indicator_apply, zero]
    · have member : state ∈ target :=
        (same.1).symm.trans_le ((support state zero).2.2.2)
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
      ‖(state.1 (presentation.topEdgeAtSlot 0)).2 -
        (state.1 (presentation.bottomEdgeAtSlot 1)).2‖ ≤ delta := by
    have member : state ∈ target := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside Q)
    have original : Q state ≠ 0 := by
      simpa only [cutoff, Set.indicator_of_mem member] using nonzero
    exact ⟨(support state original).1, (support state original).2.1, (support state original).2.2.1, member⟩
  have low := ActualOneFixedTopCrossVelocityBound.retainedFixedTop_bound_of_original_cross_velocity_support
    hd schedule hpath presentations one top_shape fixed_shape hC he fixed cutoff measurable_cutoff
    B a b R delta hB hR hdelta cutoff_bound cutoff_support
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

end Boltzmann.Molecule.ActualOneFixedTopSecondCrossVelocityBound
