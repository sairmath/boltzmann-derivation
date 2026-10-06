module

public import Boltzmann.Molecule.Definition92ActualFirstSerialVelocityBound

/-!
# Actual-source-AE first-serial proximity retains the finite-radius bound

Locked arXiv:2408.07818v3,
Proposition 9.3(1), the C first-output small-speed branch following (9.29),
using the first-serial estimate of Proposition 9.2, printed pages 75--79.

Only the literal bottom-zero/top-zero velocity constraint is required AE
for the ACTUAL retained fixed-bottom source on nonzero-Q support. The clock
interval and second incoming velocity ball remain pointwise original-Q
support. A measurable velocity cutoff has that support pointwise and is
the SAME Q almost everywhere under the SAME original source and fixed tuple.

The existing first-serial theorem gives its exact normalized norm bound,
genuine unscaled L1 and signed bound. All three transfer to Q by actual-
source AE equality. The real velocity radius can have either sign, as in
the original theorem; no extra fixed-speed or finite-mass premise occurs.
No ambient-AE restriction, derived-gap claim, original second-clock witness,
mixed-fixed cutting identity or full Proposition 9.3 is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFirstSerialVelocityAEConstraint

open Classical MeasureTheory
open RetainedFixedBottomDisintegration
open scoped ENNReal

noncomputable section

/-- The finite first-serial bound for the same original Q, with only the
velocity-gap constraint weakened to an actual-source AE implication. -/
theorem retainedFixedBottom_bound_of_original_first_serial_velocity_ae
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
    (hC : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .C)
    {epsilon : ℝ} (he : 0 < epsilon) (fixed : FixedBottomPhase d M)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B a b delta R : ℝ) (hB : 0 ≤ B) (hdelta : 0 ≤ delta)
    (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) ∈ Set.Icc a b ∧
      (state.1 ((presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)).2 ∈
          Metric.closedBall 0 R)
    (gap_ae : ∀ᵐ state ∂retainedFixedBottomKernel schedule presentations epsilon fixed,
      Q state ≠ 0 →
        ‖(state.1 ((presentations (schedule.atomAt
            (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0)).2 -
          (state.1 ((presentations (schedule.atomAt
            (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0)).2‖ ≤ delta) :
    let K : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal delta *
      volume (Set.Icc a b) * HardSphere.collisionSphereMeasure d Set.univ *
      volume (Metric.closedBall (0 : Velocity d) R)
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
        (∫⁻ state, ENNReal.ofReal |Q state|
          ∂retainedFixedBottomKernel schedule presentations epsilon fixed) ≤ K ∧
    Integrable Q (retainedFixedBottomKernel schedule presentations epsilon fixed) ∧
    |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed| ≤
      B * delta * (volume (Set.Icc a b)).toReal *
        (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (volume (Metric.closedBall (0 : Velocity d) R)).toReal := by
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let presentation := presentations atom
  let target : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    {state | ‖(state.1 (presentation.bottomEdgeAtSlot 0)).2 -
      (state.1 (presentation.topEdgeAtSlot 0)).2‖ ≤ delta}
  have target_measurable : MeasurableSet target := by
    have bottom_measurable : Measurable (fun state :
        Definition73AllEdgeRealAssociatedVariables d M =>
        (state.1 (presentation.bottomEdgeAtSlot 0)).2) :=
      ((measurable_pi_apply (presentation.bottomEdgeAtSlot 0)).comp measurable_fst).snd
    have top_measurable : Measurable (fun state :
        Definition73AllEdgeRealAssociatedVariables d M =>
        (state.1 (presentation.topEdgeAtSlot 0)).2) :=
      ((measurable_pi_apply (presentation.topEdgeAtSlot 0)).comp measurable_fst).snd
    exact measurableSet_le (bottom_measurable.sub top_measurable).norm measurable_const
  let cutoff : Definition73AllEdgeRealAssociatedVariables d M → ℝ := target.indicator Q
  have cutoff_measurable : Measurable cutoff := hQ.indicator target_measurable
  have cutoff_bound (state : Definition73AllEdgeRealAssociatedVariables d M) :
      |cutoff state| ≤ B := by
    by_cases member : state ∈ target
    · simpa only [cutoff, Set.indicator_of_mem member] using bound state
    · simpa only [cutoff, Set.indicator_of_notMem member, abs_zero] using hB
  have cutoff_nonzero (state : Definition73AllEdgeRealAssociatedVariables d M)
      (nonzero : cutoff state ≠ 0) : Q state ≠ 0 ∧ state ∈ target := by
    have member : state ∈ target := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside Q)
    exact ⟨by simpa only [cutoff, Set.indicator_of_mem member] using nonzero, member⟩
  have actual_ae : cutoff =ᵐ[retainedFixedBottomKernel schedule presentations epsilon fixed] Q := by
    filter_upwards [gap_ae] with state gap
    by_cases zero : Q state = 0
    · simp only [cutoff, Set.indicator_apply, zero, ite_self]
    · exact Set.indicator_of_mem (show state ∈ target from gap zero) Q
  have estimate :=
    ActualFirstSerialVelocityBound.retainedFixedBottom_bound_of_original_first_serial_velocity_support
      hd schedule hpath presentations one bottom_shape fixed_shape hC he fixed
      cutoff cutoff_measurable B a b delta R hB hdelta cutoff_bound (by
        intro state nonzero
        obtain ⟨original_nonzero, member⟩ := cutoff_nonzero state nonzero
        obtain ⟨time, speed_second⟩ := support state original_nonzero
        exact ⟨time, speed_second, member⟩)
  obtain ⟨norm_bound, actual_integrable, signed_bound⟩ := estimate
  have norm_eq :
      (∫⁻ state, ENNReal.ofReal |cutoff state|
        ∂retainedFixedBottomKernel schedule presentations epsilon fixed) =
      ∫⁻ state, ENNReal.ofReal |Q state|
        ∂retainedFixedBottomKernel schedule presentations epsilon fixed :=
    lintegral_congr_ae (actual_ae.fun_comp fun value : ℝ => ENNReal.ofReal |value|)
  have integral_eq :
      (∫ state, cutoff state ∂retainedFixedBottomKernel schedule presentations epsilon fixed) =
      ∫ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed :=
    integral_congr_ae actual_ae
  rw [norm_eq] at norm_bound
  rw [integral_eq] at signed_bound
  exact ⟨norm_bound, actual_integrable.congr actual_ae, signed_bound⟩

end

end Boltzmann.Molecule.ActualFirstSerialVelocityAEConstraint
