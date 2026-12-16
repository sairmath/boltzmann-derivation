module

public import Boltzmann.Molecule.ActualOneFixedTopSerialPositionPairBound
public import Boltzmann.Molecule.ActualFixedTopPositionPairSupport

/-!
# Actual fixed-top second serial-position source bound


Locked Proposition9.2(1), the position-pair alternative of (9.14), and
its signed-time proof on printed75--78. The original retained edge is
TOP0. The literal supported C pair is TOP1/BOTTOM1, whose POSITION gap
equals TOP0/BOTTOM0 on the actual retained-fixed-top source at EACH
supplied fixed tuple. This is the proved contact-position identity,
not a velocity-norm identity or an ambient-AE restriction.

A measurable first-serial position cutoff agrees with the SAME original
measurable real Q on this source. The existing actual first-serial
normal-tube estimate supplies its full native K without enlargement of
rho by epsilon. Source-AE congruence transfers the normalized ENNReal
bound, unscaled source L1 and signed K.toReal estimate to the original Q.

Both top speed bounds remain only on nonzero-Q support. The original
signed clock interval, fixed labels, measures and associated epsilon
normalization are unchanged. No source/readback law, pair equality,
fixed-speed, finite-source or input-L1 premise is added. No excluded O
serial gain, own-norm bound, pair union, unrestricted Delta or full
Proposition9.2/Section6 conclusion is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOneFixedTopSecondSerialPositionPairBound

open Classical MeasureTheory
open RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

/-- The actual source's C position identity transfers second-serial
support to the first-serial normal tube with its exact unchanged K. -/
theorem retainedFixedTop_bound_of_original_C_second_serial_position_pair_support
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
    (B a b R rho r : ℝ) (hB : 0 ≤ B) (hR : 0 ≤ R) (hrho : 0 ≤ rho)
    (hr : 0 < r) (hrOne : r ≤ 1)
    (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)) ∈ Set.Icc a b ∧
      ‖(state.1 ((presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0)).2‖ ≤ R ∧
      ‖(state.1 ((presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 1)).2‖ ≤ R ∧
      ‖(state.1 ((presentations (schedule.atomAt
          (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 1)).1 -
        (state.1 ((presentations (schedule.atomAt
          (⟨0, by omega⟩ : Fin M.atomCount))).bottomEdgeAtSlot 1)).1‖ ≤ rho) :
    let C : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal (2 * R)
    let V : ℝ≥0∞ := C * HardSphere.collisionSphereMeasure d Set.univ *
      volume (Metric.closedBall (0 : Velocity d) R)
    let A : ℝ≥0∞ := C * HardSphere.collisionSphereMeasure d Set.univ *
      ((2 : ℝ≥0∞) * ENNReal.ofReal (2 * R) ^ (d - 1))
    let K : ℝ≥0∞ := V * ENNReal.ofReal (2 * r) +
      ENNReal.ofReal (1 + |Real.log r| / Real.log 2) *
        (A * ENNReal.ofReal (4 * rho)) +
      A * ENNReal.ofReal rho * volume (Set.Icc a b)
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
        (∫⁻ state, ENNReal.ofReal |Q state|
          ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) ≤ K ∧
    Integrable Q (retainedFixedTopKernel schedule hpath presentations epsilon fixed) ∧
    |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed| ≤
      K.toReal := by
  let atom := schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)
  let presentation := presentations atom
  let target : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    {state | ‖(state.1 (presentation.topEdgeAtSlot 0)).1 -
      (state.1 (presentation.bottomEdgeAtSlot 0)).1‖ ≤ rho}
  let cutoff := target.indicator Q
  have measurable_target : MeasurableSet target := by
    apply measurableSet_le _ measurable_const
    fun_prop
  have measurable_cutoff : Measurable cutoff := hQ.indicator measurable_target
  have source_equal :
      cutoff =ᵐ[retainedFixedTopKernel schedule hpath presentations epsilon fixed] Q := by
    filter_upwards [ActualFixedTopPositionPairSupport.retainedFixedTopKernel_ae_C_position_pairs
      schedule hpath presentations he fixed atom hC] with state same
    by_cases zero : Q state = 0
    · simp [cutoff, Set.indicator_apply, zero]
    · have member : state ∈ target :=
        same.1.symm.trans_le ((support state zero).2.2.2)
      exact Set.indicator_of_mem member Q
  have cutoff_bound (state : Definition73AllEdgeRealAssociatedVariables d M) :
      |cutoff state| ≤ B := by
    by_cases member : state ∈ target
    · simpa only [cutoff, Set.indicator_of_mem member] using bound state
    · simpa only [cutoff, Set.indicator_of_notMem member, abs_zero] using hB
  have cutoff_support (state : Definition73AllEdgeRealAssociatedVariables d M)
      (nonzero : cutoff state ≠ 0) :
      state.2 atom ∈ Set.Icc a b ∧
      ‖(state.1 (presentation.topEdgeAtSlot 0)).2‖ ≤ R ∧
      ‖(state.1 (presentation.topEdgeAtSlot 1)).2‖ ≤ R ∧
      ‖(state.1 (presentation.topEdgeAtSlot 0)).1 -
        (state.1 (presentation.bottomEdgeAtSlot 0)).1‖ ≤ rho := by
    have member : state ∈ target := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside Q)
    have original : Q state ≠ 0 := by
      simpa only [cutoff, Set.indicator_of_mem member] using nonzero
    exact ⟨(support state original).1, (support state original).2.1,
      (support state original).2.2.1, member⟩
  have low :=
    ActualOneFixedTopSerialPositionPairBound.retainedFixedTop_bound_of_original_C_serial_position_pair_support
      hd schedule hpath presentations one top_shape fixed_shape hC he fixed cutoff measurable_cutoff
      B a b R rho r hB hR hrho hr hrOne cutoff_bound cutoff_support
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

end Boltzmann.Molecule.ActualOneFixedTopSecondSerialPositionPairBound
