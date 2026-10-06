module

public import Boltzmann.Molecule.ActualOneFixedTopRelativeVelocityBound
public import Boltzmann.Molecule.ActualFixedTopVelocityPairSupport

/-!
# Remaining relative-velocity bounds on the actual fixed-top source


Locked Proposition 9.2(1), the velocity alternative of (9.14) and (9.21),
complete printed pages 75--78. At each actual fixed-top tuple, the original
bottom0/bottom1 relative norm equals the top0/top1 norm for BOTH C and O.
For O, each legal cross-pair norm also equals that top relative norm.
These source-AE identities are derived from the actual original contact
equations by C1500, not supplied or obtained from an ambient-AE restriction.

A measurable top-relative cutoff equals the SAME original signed Q on
the actual source. The existing top-relative bound derives its native
normalized majorant, unscaled source L1 and signed bound, which transfer
back to Q. The original signed clock interval, labels, fixed tuple,
normalization and native measures are unchanged. The O disjunction needs
no sum or extra factor: either legal cross gap implies the same cutoff.

There is no absolute-speed premise, fixed-speed restriction, assumed L1,
finite-source mass or source-law identity. The excluded O serial pairs
are not estimated. No logarithmic/own-norm consumer, arbitrary pair
union, unrestricted Delta or full Proposition 9.2/Section 6 closure is
asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOneFixedTopRemainingVelocityBound

open Classical MeasureTheory RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

/-- The original bottom-pair gap gives the native relative-velocity bound
on every retained-fixed-top source, for BOTH C and O. -/
theorem retainedFixedTop_bound_of_original_bottom_velocity_support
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
    {epsilon : ℝ} (he : 0 < epsilon) (fixed : FixedTopPhase d M)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B a b delta : ℝ) (hB : 0 ≤ B) (hdelta : 0 ≤ delta)
    (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)) ∈ Set.Icc a b ∧
      ‖(state.1 ((presentations (schedule.atomAt
          (⟨0, by omega⟩ : Fin M.atomCount))).bottomEdgeAtSlot 0)).2 -
        (state.1 ((presentations (schedule.atomAt
          (⟨0, by omega⟩ : Fin M.atomCount))).bottomEdgeAtSlot 1)).2‖ ≤ delta) :
    let K : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal delta *
      volume (Set.Icc a b) * HardSphere.collisionSphereMeasure d Set.univ *
      volume (Metric.closedBall (0 : Velocity d) delta)
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
        (∫⁻ state, ENNReal.ofReal |Q state|
          ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) ≤ K ∧
    Integrable Q (retainedFixedTopKernel schedule hpath presentations epsilon fixed) ∧
    |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed| ≤
      B * delta * (volume (Set.Icc a b)).toReal *
        (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (volume (Metric.closedBall (0 : Velocity d) delta)).toReal := by
  let atom := schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)
  let presentation := presentations atom
  let target : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    {state | ‖(state.1 (presentation.topEdgeAtSlot 0)).2 -
      (state.1 (presentation.topEdgeAtSlot 1)).2‖ ≤ delta}
  let cutoff := target.indicator Q
  have measurable_target : MeasurableSet target := by
    apply measurableSet_le _ measurable_const
    fun_prop
  have measurable_cutoff : Measurable cutoff := hQ.indicator measurable_target
  have source_pair :
      ∀ᵐ state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed,
        ‖(state.1 (presentation.bottomEdgeAtSlot 0)).2 -
            (state.1 (presentation.bottomEdgeAtSlot 1)).2‖ =
          ‖(state.1 (presentation.topEdgeAtSlot 0)).2 -
            (state.1 (presentation.topEdgeAtSlot 1)).2‖ := by
    cases kind : M.atomKind atom with
    | C =>
      filter_upwards [ActualFixedTopVelocityPairSupport.retainedFixedTopKernel_ae_C_velocity_pairs
        schedule hpath presentations he fixed atom kind] with state same
      exact same.2.2
    | O =>
      filter_upwards [ActualFixedTopVelocityPairSupport.retainedFixedTopKernel_ae_O_nonserial_velocity_pairs
        schedule hpath presentations he fixed atom kind] with state same
      exact same.2.2
  have source_equal :
      cutoff =ᵐ[retainedFixedTopKernel schedule hpath presentations epsilon fixed] Q := by
    filter_upwards [source_pair] with state same
    by_cases zero : Q state = 0
    · simp [cutoff, Set.indicator_apply, zero]
    · have member : state ∈ target := same.symm.trans_le ((support state zero).2)
      exact Set.indicator_of_mem member Q
  have cutoff_bound (state : Definition73AllEdgeRealAssociatedVariables d M) :
      |cutoff state| ≤ B := by
    by_cases member : state ∈ target
    · simpa only [cutoff, Set.indicator_of_mem member] using bound state
    · simpa only [cutoff, Set.indicator_of_notMem member, abs_zero] using hB
  have cutoff_support (state : Definition73AllEdgeRealAssociatedVariables d M)
      (nonzero : cutoff state ≠ 0) :
      state.2 atom ∈ Set.Icc a b ∧
      ‖(state.1 (presentation.topEdgeAtSlot 0)).2 -
        (state.1 (presentation.topEdgeAtSlot 1)).2‖ ≤ delta := by
    have member : state ∈ target := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside Q)
    have original : Q state ≠ 0 := by
      simpa only [cutoff, Set.indicator_of_mem member] using nonzero
    exact ⟨(support state original).1, member⟩
  have low := ActualOneFixedTopRelativeVelocityBound.retainedFixedTop_bound_of_original_top_velocity_support
    hd schedule hpath presentations one top_shape fixed_shape he fixed cutoff measurable_cutoff
    B a b delta hB hdelta cutoff_bound cutoff_support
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

/-- Either literal legal O cross gap gives the SAME native relative-velocity
bound, with no disjointness or witness choice and no extra factor. -/
theorem retainedFixedTop_bound_of_original_O_cross_velocity_support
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
    (hO : M.atomKind (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)) = .O)
    {epsilon : ℝ} (he : 0 < epsilon) (fixed : FixedTopPhase d M)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B a b delta : ℝ) (hB : 0 ≤ B) (hdelta : 0 ≤ delta)
    (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)) ∈ Set.Icc a b ∧
      (‖(state.1 ((presentations (schedule.atomAt
          (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0)).2 -
        (state.1 ((presentations (schedule.atomAt
          (⟨0, by omega⟩ : Fin M.atomCount))).bottomEdgeAtSlot 1)).2‖ ≤ delta ∨
       ‖(state.1 ((presentations (schedule.atomAt
          (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 1)).2 -
        (state.1 ((presentations (schedule.atomAt
          (⟨0, by omega⟩ : Fin M.atomCount))).bottomEdgeAtSlot 0)).2‖ ≤ delta)) :
    let K : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal delta *
      volume (Set.Icc a b) * HardSphere.collisionSphereMeasure d Set.univ *
      volume (Metric.closedBall (0 : Velocity d) delta)
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
        (∫⁻ state, ENNReal.ofReal |Q state|
          ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) ≤ K ∧
    Integrable Q (retainedFixedTopKernel schedule hpath presentations epsilon fixed) ∧
    |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed| ≤
      B * delta * (volume (Set.Icc a b)).toReal *
        (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (volume (Metric.closedBall (0 : Velocity d) delta)).toReal := by
  let atom := schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)
  let presentation := presentations atom
  let target : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    {state | ‖(state.1 (presentation.topEdgeAtSlot 0)).2 -
      (state.1 (presentation.topEdgeAtSlot 1)).2‖ ≤ delta}
  let cutoff := target.indicator Q
  have measurable_target : MeasurableSet target := by
    apply measurableSet_le _ measurable_const
    fun_prop
  have measurable_cutoff : Measurable cutoff := hQ.indicator measurable_target
  have source_equal :
      cutoff =ᵐ[retainedFixedTopKernel schedule hpath presentations epsilon fixed] Q := by
    filter_upwards [ActualFixedTopVelocityPairSupport.retainedFixedTopKernel_ae_O_nonserial_velocity_pairs
      schedule hpath presentations he fixed atom hO] with state same
    by_cases zero : Q state = 0
    · simp [cutoff, Set.indicator_apply, zero]
    · have member : state ∈ target := by
        rcases (support state zero).2 with first | second
        · exact same.1.symm.trans_le first
        · exact same.2.1.symm.trans_le second
      exact Set.indicator_of_mem member Q
  have cutoff_bound (state : Definition73AllEdgeRealAssociatedVariables d M) :
      |cutoff state| ≤ B := by
    by_cases member : state ∈ target
    · simpa only [cutoff, Set.indicator_of_mem member] using bound state
    · simpa only [cutoff, Set.indicator_of_notMem member, abs_zero] using hB
  have cutoff_support (state : Definition73AllEdgeRealAssociatedVariables d M)
      (nonzero : cutoff state ≠ 0) :
      state.2 atom ∈ Set.Icc a b ∧
      ‖(state.1 (presentation.topEdgeAtSlot 0)).2 -
        (state.1 (presentation.topEdgeAtSlot 1)).2‖ ≤ delta := by
    have member : state ∈ target := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside Q)
    have original : Q state ≠ 0 := by
      simpa only [cutoff, Set.indicator_of_mem member] using nonzero
    exact ⟨(support state original).1, member⟩
  have low := ActualOneFixedTopRelativeVelocityBound.retainedFixedTop_bound_of_original_top_velocity_support
    hd schedule hpath presentations one top_shape fixed_shape he fixed cutoff measurable_cutoff
    B a b delta hB hdelta cutoff_bound cutoff_support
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

end Boltzmann.Molecule.ActualOneFixedTopRemainingVelocityBound
