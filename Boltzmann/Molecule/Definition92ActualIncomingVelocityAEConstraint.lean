module

public import Boltzmann.Molecule.Definition92ActualIncomingVelocityBound

/-!
# Actual source-AE incoming proximity gives the same finite-radius source bound

Locked arXiv:2408.07818v3,
Proposition 9.3(1), the small-speed use of the incoming case of (9.21),
complete printed pages 78--79 and the one-fixed-bottom formula (9.5).

The velocity gap is required only almost everywhere for the ACTUAL retained
source on nonzero original-Q support. The explicit velocity-gap set is
measurable. Its cutoff preserves Q almost everywhere for that same source,
while supplying the pointwise gap needed by the proved finite-radius bound.
Original Q, fixed tuple, epsilon normalization, signed time interval and
native sphere/translated-ball factors are restored in all three conclusions:
normalized norm bound, genuine unscaled integrability and signed bound.
No ambient-AE assertion is restricted to a singular source, and no gained
velocity bound, time witness, physical indicator or cutting law is proved
by this transport lemma. The source-AE premise must be derived separately.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualIncomingVelocityAEConstraint

open Classical MeasureTheory
open RetainedFixedBottomDisintegration
open scoped ENNReal

noncomputable section

/-- Actual-source almost-everywhere velocity support suffices for the exact
finite-radius incoming estimate of the SAME original real test. -/
theorem retainedFixedBottom_bound_of_original_incoming_velocity_ae
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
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
    {epsilon : ℝ} (he : 0 < epsilon) (fixed : FixedBottomPhase d M)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B a b delta : ℝ) (hB : 0 ≤ B) (hdelta : 0 ≤ delta)
    (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) ∈ Set.Icc a b)
    (gap_ae : ∀ᵐ state ∂retainedFixedBottomKernel schedule presentations epsilon fixed,
      Q state ≠ 0 →
        ‖(state.1 ((presentations (schedule.atomAt
            (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0)).2 -
          (state.1 ((presentations (schedule.atomAt
            (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)).2‖ ≤ delta) :
    let K : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal delta *
      volume (Set.Icc a b) * HardSphere.collisionSphereMeasure d Set.univ *
      volume (Metric.closedBall (0 : Velocity d) delta)
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
        (∫⁻ state, ENNReal.ofReal |Q state|
          ∂retainedFixedBottomKernel schedule presentations epsilon fixed) ≤ K ∧
    Integrable Q (retainedFixedBottomKernel schedule presentations epsilon fixed) ∧
    |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed| ≤
      B * delta * (volume (Set.Icc a b)).toReal *
        (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (volume (Metric.closedBall (0 : Velocity d) delta)).toReal := by
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let presentation := presentations atom
  let closeSet : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    {state | ‖(state.1 (presentation.bottomEdgeAtSlot 0)).2 -
      (state.1 (presentation.bottomEdgeAtSlot 1)).2‖ ≤ delta}
  let cutoff := closeSet.indicator Q
  have measurable_closeSet : MeasurableSet closeSet := by
    apply measurableSet_le _ measurable_const
    fun_prop
  have hcutoff : Measurable cutoff := hQ.indicator measurable_closeSet
  have same_source :
      cutoff =ᵐ[retainedFixedBottomKernel schedule presentations epsilon fixed] Q := by
    filter_upwards [gap_ae] with state close
    by_cases zero : Q state = 0
    · simp [cutoff, Set.indicator_apply, zero]
    · exact Set.indicator_of_mem (show state ∈ closeSet from close zero) Q
  have cutoff_nonzero (state : Definition73AllEdgeRealAssociatedVariables d M)
      (nonzero : cutoff state ≠ 0) : Q state ≠ 0 ∧ state ∈ closeSet := by
    have member : state ∈ closeSet := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside Q)
    exact ⟨by simpa only [cutoff, Set.indicator_of_mem member] using nonzero, member⟩
  have cutoff_bound (state : Definition73AllEdgeRealAssociatedVariables d M) :
      |cutoff state| ≤ B := by
    by_cases member : state ∈ closeSet
    · simpa only [cutoff, Set.indicator_of_mem member] using bound state
    · simpa only [cutoff, Set.indicator_of_notMem member, abs_zero] using hB
  have cutoff_support (state : Definition73AllEdgeRealAssociatedVariables d M)
      (nonzero : cutoff state ≠ 0) :
      state.2 atom ∈ Set.Icc a b ∧
      ‖(state.1 (presentation.bottomEdgeAtSlot 0)).2 -
        (state.1 (presentation.bottomEdgeAtSlot 1)).2‖ ≤ delta := by
    obtain ⟨original, close⟩ := cutoff_nonzero state nonzero
    exact ⟨support state original, close⟩
  have low := ActualIncomingVelocityBound.retainedFixedBottom_bound_of_original_incoming_velocity_support
    hd schedule hpath presentations one bottom_shape fixed_shape he fixed cutoff hcutoff
    B a b delta hB hdelta cutoff_bound cutoff_support
  have norm_eq :
      (∫⁻ state, ENNReal.ofReal |cutoff state|
        ∂retainedFixedBottomKernel schedule presentations epsilon fixed) =
      ∫⁻ state, ENNReal.ofReal |Q state|
        ∂retainedFixedBottomKernel schedule presentations epsilon fixed := by
    apply lintegral_congr_ae
    filter_upwards [same_source] with state same
    rw [same]
  have integral_eq :
      (∫ state, cutoff state ∂retainedFixedBottomKernel schedule presentations epsilon fixed) =
        ∫ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed :=
    integral_congr_ae same_source
  refine ⟨?_, low.2.1.congr same_source, ?_⟩
  · simpa only [norm_eq] using low.1
  · simpa only [integral_eq] using low.2.2

end

end Boltzmann.Molecule.ActualIncomingVelocityAEConstraint
