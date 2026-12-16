module

public import Boltzmann.Estimates.ActualPerpendicularPositionTubeBound
public import Boltzmann.Molecule.Definition92ActualAngularPositionPairIdentities
public import Boltzmann.Molecule.Definition91ActualAngularSourceSupport

/-!
# The two original C cross-position pairs share one actual-source bound

Locked arXiv:2408.07818v3, original (9.1)/(9.5)
and the position-pair case of Proposition 9.2, printed pages 75--78.

The supported event is the literal C pair {1,4} OR {2,3}, in the original
ordered bottom/top slots. Their position norms agree on the SAME actual
angular input. The first original bottom is its supplied fixed phase on
that input, so either event implies one measurable cutoff: top slot one
within rho of that fixed position. No equality on arbitrary raw states
is assumed.

The proved actual-source AE bridge preserves the SAME Q at EVERY supplied
original fixed tuple. The existing perpendicular-position source theorem
applies once to the cutoff and its lower norm, genuine raw L1 and signed
bound transfer back. There is no test splitting or doubled coefficient.

The coefficient is exactly the existing perpendicular K with
h=abs epsilon+rho and Aperp=ofReal(2R)*2^(2*d-3), in dimension at least two.
Both original speed bounds are used only on nonzero Q. The signed time
interval, actual epsilon factor, original phases, zero radii and sphere
mass remain unchanged. No source-law, L1 or ambient-AE premise is added.
O cross pairs, other fixed orientations, unrestricted Delta and complete
Proposition 9.2 remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualCCrossPositionPairBound

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration
open scoped ENNReal InnerProductSpace ProbabilityTheory

noncomputable section

/-- Either literal original C cross-position pair gives the SAME
perpendicular source norm, L1 and signed bound, with no factor two. -/
theorem retainedFixedBottom_bound_of_original_C_cross_position_pair_support
    {M : RawIncidence} {d : ℕ} (hd2 : 2 ≤ d)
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
    (B a b R rho r : ℝ)
    (hB : 0 ≤ B) (hR : 0 ≤ R) (hrho : 0 ≤ rho)
    (hr : 0 < r) (hrOne : r ≤ 1) (hscale : |epsilon| + rho ≤ 2 * r)
    (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) ∈ Set.Icc a b ∧
      (state.1 ((presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0)).2 ∈
          Metric.closedBall 0 R ∧
      (state.1 ((presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)).2 ∈
          Metric.closedBall 0 R ∧
      (‖(state.1 ((presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0)).1 -
        (state.1 ((presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 1)).1‖ ≤ rho ∨
       ‖(state.1 ((presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)).1 -
        (state.1 ((presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0)).1‖ ≤ rho)) :
    let h := |epsilon| + rho
    let C : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal (2 * R)
    let V : ℝ≥0∞ := C * HardSphere.collisionSphereMeasure d Set.univ *
      volume (Metric.closedBall (0 : Velocity d) R)
    let A : ℝ≥0∞ := C * HardSphere.collisionSphereMeasure d Set.univ *
      (ENNReal.ofReal (2 * R) * (2 : ℝ≥0∞) ^ (2 * d - 3))
    let K : ℝ≥0∞ := V * ENNReal.ofReal (2 * r) +
      ENNReal.ofReal (1 + |Real.log r| / Real.log 2) *
        (A * ENNReal.ofReal (4 * h)) +
      A * ENNReal.ofReal h * volume (Set.Icc a b)
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
        (∫⁻ state, ENNReal.ofReal |Q state|
          ∂retainedFixedBottomKernel schedule presentations epsilon fixed) ≤ K ∧
    Integrable Q (retainedFixedBottomKernel schedule presentations epsilon fixed) ∧
    |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed| ≤
      K.toReal := by
  have hd : 0 < d := by omega
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let presentation := presentations atom
  have kind : M.atomKind atom = .C := hC
  let first : FixedBottomEdge M :=
    ⟨⟨presentation.bottomEdgeAtSlot 0,
      (bottom_shape _).mpr (Or.inl rfl)⟩, (fixed_shape _).mpr rfl⟩
  have secondNotFixed : presentation.bottomEdgeAtSlot 1 ∉ M.fixedEndEdges := by
    intro member
    have slots : (1 : Fin 2) = 0 :=
      presentation.bottomEdgeAtSlot_injective hpath ((fixed_shape _).mp member)
    norm_num at slots
  let secondEdge : ComplementBottomEdge M :=
    ⟨⟨presentation.bottomEdgeAtSlot 1,
      (bottom_shape _).mpr (Or.inr rfl)⟩, secondNotFixed⟩
  let z₁ := fixed first
  let bottom := fun second : PhasePoint d =>
    (bottomSplit d M).symm (fixed, fun _ : ComplementBottomEdge M => second)
  let seed := fun second : PhasePoint d => definition73BottomSeed (bottom second)
  let input (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (v₂ : Velocity d) : Definition73AllEdgeRealAssociatedVariables d M :=
    presentation.updateAllEdgePhaseTimeState
      (seed (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂))
      (definition73SerialOutput (M.atomKind atom) epsilon
        (time, (z₁,
          (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂))), time)
  have first_seed (second : PhasePoint d) :
      (seed second).1 first.1.1 = z₁ := by
    change (definition73BottomSeed (bottom second)).1 first.1.1 = fixed first
    rw [definition73BottomSeed_bottom]
    exact congrArg (fun pair : FixedBottomPhase d M × ComplementBottomPhase d M =>
      pair.1 first) ((bottomSplit d M).apply_symm_apply
        (fixed, fun _ : ComplementBottomEdge M => second))
  have second_seed (second : PhasePoint d) :
      (seed second).1 secondEdge.1.1 = second := by
    change (definition73BottomSeed (bottom second)).1 secondEdge.1.1 = second
    rw [definition73BottomSeed_bottom]
    exact congrArg (fun pair : FixedBottomPhase d M × ComplementBottomPhase d M =>
      pair.2 secondEdge) ((bottomSplit d M).apply_symm_apply
        (fixed, fun _ : ComplementBottomEdge M => second))
  have first_read (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      (input time omega v₂).1 first.1.1 = z₁ := by
    change presentation.updateOutgoingAllEdgePhase _ _ first.1.1 = _
    rw [presentation.updateOutgoingAllEdgePhase_apply_bottomEnd
      hpath _ _ first.1.1 first.1.2]
    exact first_seed _
  have second_read (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      (input time omega v₂).1 secondEdge.1.1 =
        (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂) := by
    change presentation.updateOutgoingAllEdgePhase _ _ secondEdge.1.1 = _
    rw [presentation.updateOutgoingAllEdgePhase_apply_bottomEnd
      hpath _ _ secondEdge.1.1 secondEdge.1.2]
    exact second_seed _
  have first_top_read (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (v₂ : Velocity d) :
      (input time omega v₂).1 (presentation.topEdgeAtSlot 0) =
        (definition73SerialOutput .C epsilon
          (time, (z₁,
            (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)))).1 := by
    change presentation.updateOutgoingAllEdgePhase _ _ (presentation.topEdgeAtSlot 0) = _
    rw [presentation.updateOutgoingAllEdgePhase_apply_topEdgeAtSlot hpath,
      definition73PhasePairAtSlot_zero, kind]
  have second_top_read (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (v₂ : Velocity d) :
      (input time omega v₂).1 (presentation.topEdgeAtSlot 1) =
        (definition73SerialOutput .C epsilon
          (time, (z₁,
            (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)))).2 := by
    change presentation.updateOutgoingAllEdgePhase _ _ (presentation.topEdgeAtSlot 1) = _
    rw [presentation.updateOutgoingAllEdgePhase_apply_topEdgeAtSlot hpath,
      definition73PhasePairAtSlot_one, kind]
  have cross_norm (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      ‖((input time omega v₂).1 secondEdge.1.1).1 -
        ((input time omega v₂).1 (presentation.topEdgeAtSlot 0)).1‖ =
      ‖((input time omega v₂).1 first.1.1).1 -
        ((input time omega v₂).1 (presentation.topEdgeAtSlot 1)).1‖ := by
    rw [second_read, first_read, first_top_read, second_top_read]
    exact (ActualAngularPositionPairIdentities.serialOutput_C_angular_remaining_position_pairs
      he z₁ time omega v₂).2
  let target : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    {state | ‖(state.1 (presentation.topEdgeAtSlot 1)).1 - z₁.1‖ ≤ rho}
  have target_measurable : MeasurableSet target := by
    have top_measurable : Measurable (fun state :
        Definition73AllEdgeRealAssociatedVariables d M =>
        (state.1 (presentation.topEdgeAtSlot 1)).1) :=
      ((measurable_pi_apply (presentation.topEdgeAtSlot 1)).comp measurable_fst).fst
    exact measurableSet_le (top_measurable.sub measurable_const).norm measurable_const
  let cutoff : Definition73AllEdgeRealAssociatedVariables d M → ℝ :=
    target.indicator Q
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
  have angular_agreement (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (v₂ : Velocity d) : cutoff (input time omega v₂) = Q (input time omega v₂) := by
    by_cases zero : Q (input time omega v₂) = 0
    · simp only [cutoff, Set.indicator_apply, zero, ite_self]
    · have original_pair := (support (input time omega v₂) zero).2.2.2
      change
        ‖((input time omega v₂).1 first.1.1).1 -
          ((input time omega v₂).1 (presentation.topEdgeAtSlot 1)).1‖ ≤ rho ∨
        ‖((input time omega v₂).1 secondEdge.1.1).1 -
          ((input time omega v₂).1 (presentation.topEdgeAtSlot 0)).1‖ ≤ rho
        at original_pair
      have original_close :
          ‖((input time omega v₂).1 first.1.1).1 -
            ((input time omega v₂).1 (presentation.topEdgeAtSlot 1)).1‖ ≤ rho := by
        rcases original_pair with first_pair | second_pair
        · exact first_pair
        · rw [← cross_norm time omega v₂]
          exact second_pair
      rw [first_read] at original_close
      have member : input time omega v₂ ∈ target := by
        change ‖((input time omega v₂).1 (presentation.topEdgeAtSlot 1)).1 - z₁.1‖ ≤ rho
        rw [norm_sub_rev]
        exact original_close
      exact Set.indicator_of_mem member Q
  have actual_ae : cutoff =ᵐ[retainedFixedBottomKernel schedule presentations epsilon fixed] Q :=
    ActualAngularSourceSupport.ae_eq_retainedFixedBottomKernel_of_angular
      hd schedule hpath presentations one bottom_shape fixed_shape he fixed
      cutoff Q cutoff_measurable hQ (by
        change ∀ (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d),
          cutoff (input time omega v₂) = Q (input time omega v₂)
        exact angular_agreement)
  have estimate :=
    ActualPerpendicularPositionTubeBound.retainedFixedBottom_bound_of_original_perpendicular_position_support
      hd2 schedule hpath presentations one bottom_shape fixed_shape hC he fixed
      cutoff cutoff_measurable B a b R rho r z₁.1 hB hR hrho hr hrOne hscale
      cutoff_bound (by
        intro state nonzero
        obtain ⟨original_nonzero, member⟩ := cutoff_nonzero state nonzero
        have original := support state original_nonzero
        exact ⟨original.1, original.2.1, original.2.2.1, member⟩)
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

end Boltzmann.Molecule.ActualCCrossPositionPairBound
