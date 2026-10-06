module

public import Boltzmann.Molecule.Definition92ActualIncomingVelocityBound
public import Boltzmann.Molecule.Definition92ActualVelocityPairReadbacks
public import Boltzmann.Molecule.Definition91ActualAngularSourceSupport

/-!
# Both legal O cross pairs retain the incoming-pair source bound

Locked arXiv:2408.07818v3, Proposition 9.2(1),
the O pairs {1,4} and {2,3} in (9.14), with the original angular formula
(9.5) and the velocity reductions (9.21), printed pages 75--78.

On the actual O angular input, each legal cross-pair velocity gap equals
the incoming relative norm. A test supported on EITHER original cross
gap is therefore unchanged by the measurable incoming-gap cutoff under
the actual retained fixed-bottom source. The incoming-pair estimate then
gives the SAME original Q's normalized norm, genuine unscaled L1 and
signed bound, without splitting the disjunction or doubling its constant.

Every original fixed tuple, real-time interval and epsilon factor is
preserved. There is no absolute-speed, source-law or L1 premise and no
restriction of ambient-AE information to a singular source. The forbidden
O serial pairs {1,3} and {2,4}, other fixed orientations, unrestricted
Delta and the full Proposition 9.2 are not asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOCrossVelocityBound

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration
open scoped ENNReal InnerProductSpace ProbabilityTheory

noncomputable section

/-- Either original legal O cross-pair support gives the single exact
incoming-pair source bound. The conclusion concerns the same Q and fixed
tuple, with no absolute-velocity or integrability hypothesis. -/
theorem retainedFixedBottom_bound_of_original_O_cross_velocity_support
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
    (hO : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .O)
    {epsilon : ℝ} (he : 0 < epsilon) (fixed : FixedBottomPhase d M)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B a b delta : ℝ) (hB : 0 ≤ B) (hdelta : 0 ≤ delta)
    (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) ∈ Set.Icc a b ∧
      (‖(state.1 ((presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0)).2 -
        (state.1 ((presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 1)).2‖ ≤ delta ∨
       ‖(state.1 ((presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)).2 -
        (state.1 ((presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0)).2‖ ≤ delta)) :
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
  have kind : M.atomKind atom = .O := hO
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
  have top_read_one (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      (input time omega v₂).1 (presentation.topEdgeAtSlot 1) =
        (definition73SerialOutput .O epsilon
          (time, (z₁,
            (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)))).2 := by
    change presentation.updateOutgoingAllEdgePhase _ _ (presentation.topEdgeAtSlot 1) = _
    rw [presentation.updateOutgoingAllEdgePhase_apply_topEdgeAtSlot hpath,
      definition73PhasePairAtSlot_one, kind]
  have top_read_zero (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      (input time omega v₂).1 (presentation.topEdgeAtSlot 0) =
        (definition73SerialOutput .O epsilon
          (time, (z₁,
            (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)))).1 := by
    change presentation.updateOutgoingAllEdgePhase _ _ (presentation.topEdgeAtSlot 0) = _
    rw [presentation.updateOutgoingAllEdgePhase_apply_topEdgeAtSlot hpath,
      definition73PhasePairAtSlot_zero, kind]
  let target : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    {state | ‖(state.1 (presentation.bottomEdgeAtSlot 0)).2 -
      (state.1 (presentation.bottomEdgeAtSlot 1)).2‖ ≤ delta}
  have target_measurable : MeasurableSet target := by
    have first_measurable : Measurable (fun state :
        Definition73AllEdgeRealAssociatedVariables d M =>
        (state.1 (presentation.bottomEdgeAtSlot 0)).2) :=
      ((measurable_pi_apply (presentation.bottomEdgeAtSlot 0)).comp measurable_fst).snd
    have second_measurable : Measurable (fun state :
        Definition73AllEdgeRealAssociatedVariables d M =>
        (state.1 (presentation.bottomEdgeAtSlot 1)).2) :=
      ((measurable_pi_apply (presentation.bottomEdgeAtSlot 1)).comp measurable_fst).snd
    exact measurableSet_le (first_measurable.sub second_measurable).norm measurable_const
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
    · have pair_identity :=
        ActualVelocityPairReadbacks.serialOutput_O_angular_nonserial_velocity_pairs
          epsilon z₁ time omega v₂
      have incoming_close : ‖z₁.2 - v₂‖ ≤ delta := by
        rcases (support (input time omega v₂) zero).2 with first_cross | second_cross
        · change ‖((input time omega v₂).1 first.1.1).2 -
            ((input time omega v₂).1 (presentation.topEdgeAtSlot 1)).2‖ ≤ delta at first_cross
          rw [first_read, top_read_one] at first_cross
          exact pair_identity.2.2.1.symm.trans_le first_cross
        · change ‖((input time omega v₂).1 secondEdge.1.1).2 -
            ((input time omega v₂).1 (presentation.topEdgeAtSlot 0)).2‖ ≤ delta at second_cross
          rw [second_read, top_read_zero] at second_cross
          exact pair_identity.2.2.2.1.symm.trans_le second_cross
      have member : input time omega v₂ ∈ target := by
        change ‖((input time omega v₂).1 first.1.1).2 -
          ((input time omega v₂).1 secondEdge.1.1).2‖ ≤ delta
        rw [first_read, second_read]
        exact incoming_close
      exact Set.indicator_of_mem member Q
  have actual_ae : cutoff =ᵐ[retainedFixedBottomKernel schedule presentations epsilon fixed] Q :=
    ActualAngularSourceSupport.ae_eq_retainedFixedBottomKernel_of_angular
      hd schedule hpath presentations one bottom_shape fixed_shape he fixed
      cutoff Q cutoff_measurable hQ (by
        change ∀ (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d),
          cutoff (input time omega v₂) = Q (input time omega v₂)
        exact angular_agreement)
  have estimate :=
    ActualIncomingVelocityBound.retainedFixedBottom_bound_of_original_incoming_velocity_support
      hd schedule hpath presentations one bottom_shape fixed_shape he fixed
      cutoff cutoff_measurable B a b delta hB hdelta cutoff_bound (by
        intro state nonzero
        obtain ⟨original_nonzero, member⟩ := cutoff_nonzero state nonzero
        exact ⟨(support state original_nonzero).1, member⟩)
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

end Boltzmann.Molecule.ActualOCrossVelocityBound
