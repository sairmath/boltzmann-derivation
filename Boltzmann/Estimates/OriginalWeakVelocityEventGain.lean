module

public import Boltzmann.Estimates.ActualWeakVelocityUnionGain
public import Boltzmann.Molecule.OriginalWeakVelocityEvent

/-!
# Actual gain for the original pointwise weak-velocity event


Locked Proposition9.2(1), (9.14)--(9.15)/(9.21), printed77--78.
The event quantifies over distinct ORIGINAL incident edges. Its close
pair may depend on the state. A genuine presentation supplies only the
proved inclusion in the six-pair union; no equality of these sets and
no additional distinctness of the four displayed slots is assumed.

Apply the actual union estimate to the SAME weak-event indicator of Q.
The union indicator then leaves this test unchanged pointwise. Its
measurability, bound and original D/phase-box support are derived from
the supplied original Q, rather than supplied as new analytic premises.
The threshold, arbitrary fixed tuple, signed source normalization and
maximum of the three real logarithmic exponents remain those of C1453.
No component geometry, algorithmic choice, uniform close pair, ambient
essential-norm trace, profile convergence or full-paper claim is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalWeakVelocityEventGain

open MeasureTheory RetainedFixedBottomDisintegration

noncomputable section

/-- The literal original weak event has actual retained-source L1 and the
coefficient-one logarithmic gain. No event equality or selected-pair premise
is needed; all original support and fixed-bottom data are unchanged. -/
theorem integrable_and_abs_normalizedIntegral_le_weak_velocity_event_log
    {M : RawIncidence} {d : ℕ} (hd : 2 ≤ d)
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
    (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ Real.exp (-ActualWeakVelocityUnionGain.thresholdCoefficient d tau))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (fixed : FixedBottomPhase d M) (Cx Cv : ℝ) (centers : M.Edge → Position d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B : ℝ) (hB : 0 ≤ B) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv)) :
    let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
    let source := retainedFixedBottomKernel schedule presentations epsilon fixed
    Integrable ((OriginalWeakVelocityEvent.event atom (epsilon ^ upsilon)).indicator Q) source ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, (OriginalWeakVelocityEvent.event atom (epsilon ^ upsilon)).indicator Q state
          ∂source| ≤
        epsilon ^ upsilon * B * |Real.log epsilon| ^
          (max 1 (max ((d : ℝ) * Cv + 1) (2 * Cv + 1)) + 1) := by
  classical
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let p := presentations atom
  let source := retainedFixedBottomKernel schedule presentations epsilon fixed
  let weak : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    OriginalWeakVelocityEvent.event atom (epsilon ^ upsilon)
  let selected : Definition73AllEdgeRealAssociatedVariables d M → ℝ := weak.indicator Q
  have measurableSelected : Measurable selected :=
    hQ.indicator (OriginalWeakVelocityEvent.measurableSet_event atom (epsilon ^ upsilon))
  have selectedBound (state) : |selected state| ≤ B := by
    by_cases member : state ∈ weak
    · simpa only [selected, Set.indicator_of_mem member] using bound state
    · simpa only [selected, Set.indicator_of_notMem member, abs_zero] using hB
  have selectedSupport (state) (nonzero : selected state ≠ 0) :
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) := by
    apply support state
    intro zero
    apply nonzero
    by_cases member : state ∈ weak
    · simp only [selected, Set.indicator_of_mem member, zero]
    · exact Set.indicator_of_notMem member Q
  have covered (state) (member : state ∈ weak) :
      state ∈ ActualWeakVelocityUnionGain.event p (epsilon ^ upsilon) := by
    apply Set.mem_iUnion.mpr
    rcases OriginalWeakVelocityEvent.mem_event_implies_six_pairs p
        (epsilon ^ upsilon) state member with close | close | close | close | close | close
    · exact ⟨(0 : Fin 6), close⟩
    · exact ⟨(1 : Fin 6), close⟩
    · exact ⟨(2 : Fin 6), close⟩
    · exact ⟨(3 : Fin 6), close⟩
    · exact ⟨(4 : Fin 6), close⟩
    · exact ⟨(5 : Fin 6), close⟩
  have unchanged :
      (ActualWeakVelocityUnionGain.event p (epsilon ^ upsilon)).indicator selected = selected := by
    funext state
    by_cases member : state ∈ weak
    · exact Set.indicator_of_mem (covered state member) selected
    · have zero : selected state = 0 := Set.indicator_of_notMem member Q
      by_cases unionMember : state ∈ ActualWeakVelocityUnionGain.event p (epsilon ^ upsilon)
      · rw [Set.indicator_of_mem unionMember]
      · rw [Set.indicator_of_notMem unionMember, zero]
  have estimate :=
    ActualWeakVelocityUnionGain.integrable_and_abs_normalizedIntegral_le_velocity_union_log
      hd schedule hpath presentations one bottom_shape fixed_shape hC layers tau he hsmall
      upsilon hupsilon fixed Cx Cv centers selected measurableSelected B hB
      selectedBound selectedSupport
  change Integrable
      ((ActualWeakVelocityUnionGain.event p (epsilon ^ upsilon)).indicator selected) source ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, (ActualWeakVelocityUnionGain.event p (epsilon ^ upsilon)).indicator selected state
          ∂source| ≤
        epsilon ^ upsilon * B * |Real.log epsilon| ^
          (max 1 (max ((d : ℝ) * Cv + 1) (2 * Cv + 1)) + 1) at estimate
  rw [unchanged] at estimate
  exact estimate

end

end Boltzmann.Molecule.OriginalWeakVelocityEventGain
