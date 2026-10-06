module

public import Boltzmann.Molecule.Definition91ActualAngularSourceSupport
public import Boltzmann.Molecule.Definition93OriginalLayerSmallAxisVelocityGain

/-!
# Original small-axis support gives actual-source velocity proximity

Locked arXiv:2408.07818v3,
Proposition 9.3(1), printed pages 78--79, the small-axis and small-relative-
speed branch using the literal alternative (9.22) and contact equation (9.29).

The original incidence N and its two clocks stay separate from the actual
one-atom source incidence M. On nonzero-Q support an original-domain time
witness identifies its first clock with the local clock and supplies the
second contact. The small axis, correctly scaled small relative speed and
literal (9.22) alternative give a velocity bound on every actual angular
input, using the proved first-contact and endpoint-proximity derivation.

Only the explicit measurable set where Q vanishes or that velocity bound
holds is transferred to the actual retained source, at EVERY supplied
fixed tuple. No measurable choice of original times, measurability of an
angular range, ambient-AE restriction, speed-box bound or L1 premise is used.
Canonical indices are literal original bottom0/bottom1/top0/top1 readers;
the fixed first phase and the forbidden O first output are excluded.

The original second-clock witness remains explicit. Reconstructing it and
proving the native two-atom mixed-fixed cutting identity (9.26) are separate;
this theorem asserts neither a source estimate nor full Proposition 9.3.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSmallAxisVelocitySupport

open Classical MeasureTheory
open RetainedFixedBottomDisintegration

noncomputable section

/-- Original-domain small-axis support derives, rather than assumes, the
literal selected-phase velocity bound for the same retained source and Q.
The original second clock is an existential witness, not a chosen map. -/
theorem ae_velocity_proximity_of_original_small_axis_alternative
    {M N : RawIncidence} {d : ℕ} (hd : 0 < d)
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
    (layers : LayerData N) (tau : PositiveLayerWidth) (first second : N.Atom)
    (i : Fin 4) (hi : i ≠ 0)
    (hlegal : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .O → i ≠ 2)
    {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (upsilon : ℝ) (hupsilon : 0 ≤ upsilon)
    (fixed : FixedBottomPhase d M) (z₇ : PhasePoint d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (support :
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      let presentation := presentations atom
      let edge : Fin 4 → M.Edge :=
        Fin.append presentation.bottomEdgeAtSlot presentation.topEdgeAtSlot
      ∀ state, Q state ≠ 0 →
        let z₁ := state.1 (presentation.bottomEdgeAtSlot 0)
        let phase := state.1 (edge i)
        ∃ times : Definition73RealAtomTimes N,
          times ∈ definition73RealAssociatedTimeDomain layers tau ∧
          times first = state.2 atom ∧
          ‖z₁.1 - z₇.1 + times first • (z₁.2 - z₇.2)‖ <
            epsilon ^ (1 - upsilon) / 2 ∧
          (2 * max 1 (max 1 (layers.bounds.ellHi : ℝ) * (tau.1 : ℝ))) *
            ‖z₁.2 - z₇.2‖ < epsilon ^ (1 - upsilon) ∧
          (epsilon ^ (1 - upsilon) ≤ max ‖z₁.1 - z₇.1‖ ‖z₁.2 - z₇.2‖ ∨
            epsilon ^ upsilon ≤ |times first - times second|) ∧
          ‖phase.1 - z₇.1 + times second • (phase.2 - z₇.2)‖ ≤ epsilon) :
    let presentation := presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))
    let edge : Fin 4 → M.Edge :=
      Fin.append presentation.bottomEdgeAtSlot presentation.topEdgeAtSlot
    ∀ᵐ state ∂retainedFixedBottomKernel schedule presentations epsilon fixed,
      Q state ≠ 0 →
        ‖(state.1 (edge i)).2 - (state.1 (presentation.bottomEdgeAtSlot 0)).2‖ ≤
          (3 + max 1 (layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)) *
            epsilon ^ (1 - 2 * upsilon) := by
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let presentation := presentations atom
  let edge : Fin 4 → M.Edge :=
    Fin.append presentation.bottomEdgeAtSlot presentation.topEdgeAtSlot
  let delta := (3 + max 1 (layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)) *
    epsilon ^ (1 - 2 * upsilon)
  let firstEdge : FixedBottomEdge M :=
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
  let z₁ := fixed firstEdge
  let seed := fun z₂ : PhasePoint d =>
    definition73BottomSeed ((bottomSplit d M).symm
      (fixed, fun _ : ComplementBottomEdge M => z₂))
  let secondPhase (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      PhasePoint d :=
    (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)
  let input (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :=
    presentation.updateAllEdgePhaseTimeState (seed (secondPhase time omega v₂))
      (definition73SerialOutput (M.atomKind atom) epsilon
        (time, (z₁, secondPhase time omega v₂)), time)
  have first_seed (z₂ : PhasePoint d) : (seed z₂).1 firstEdge.1.1 = z₁ := by
    change (definition73BottomSeed ((bottomSplit d M).symm
      (fixed, fun _ : ComplementBottomEdge M => z₂))).1 firstEdge.1.1 = fixed firstEdge
    rw [definition73BottomSeed_bottom]
    exact congrArg (fun pair : FixedBottomPhase d M × ComplementBottomPhase d M =>
      pair.1 firstEdge) ((bottomSplit d M).apply_symm_apply
        (fixed, fun _ : ComplementBottomEdge M => z₂))
  have second_seed (z₂ : PhasePoint d) : (seed z₂).1 secondEdge.1.1 = z₂ := by
    change (definition73BottomSeed ((bottomSplit d M).symm
      (fixed, fun _ : ComplementBottomEdge M => z₂))).1 secondEdge.1.1 = z₂
    rw [definition73BottomSeed_bottom]
    exact congrArg (fun pair : FixedBottomPhase d M × ComplementBottomPhase d M =>
      pair.2 secondEdge) ((bottomSplit d M).apply_symm_apply
        (fixed, fun _ : ComplementBottomEdge M => z₂))
  have first_read (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      (input time omega v₂).1 firstEdge.1.1 = z₁ := by
    change presentation.updateOutgoingAllEdgePhase _ _ firstEdge.1.1 = _
    rw [presentation.updateOutgoingAllEdgePhase_apply_bottomEnd
      hpath _ _ firstEdge.1.1 firstEdge.1.2]
    exact first_seed _
  have second_read (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      (input time omega v₂).1 secondEdge.1.1 = secondPhase time omega v₂ := by
    change presentation.updateOutgoingAllEdgePhase _ _ secondEdge.1.1 = _
    rw [presentation.updateOutgoingAllEdgePhase_apply_bottomEnd
      hpath _ _ secondEdge.1.1 secondEdge.1.2]
    exact second_seed _
  have top_read_zero (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      (input time omega v₂).1 (presentation.topEdgeAtSlot 0) =
        (definition73SerialOutput (M.atomKind atom) epsilon
          (time, (z₁, secondPhase time omega v₂))).1 := by
    change presentation.updateOutgoingAllEdgePhase _ _ (presentation.topEdgeAtSlot 0) = _
    rw [presentation.updateOutgoingAllEdgePhase_apply_topEdgeAtSlot hpath,
      definition73PhasePairAtSlot_zero]
  have top_read_one (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      (input time omega v₂).1 (presentation.topEdgeAtSlot 1) =
        (definition73SerialOutput (M.atomKind atom) epsilon
          (time, (z₁, secondPhase time omega v₂))).2 := by
    change presentation.updateOutgoingAllEdgePhase _ _ (presentation.topEdgeAtSlot 1) = _
    rw [presentation.updateOutgoingAllEdgePhase_apply_topEdgeAtSlot hpath,
      definition73PhasePairAtSlot_one]
  have time_read (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      (input time omega v₂).2 atom = time :=
    presentation.updateAllEdgePhaseTimeState_time_self _ _
  have selected_member (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      let phase := (input time omega v₂).1 (edge i)
      let q := definition73SerialOutput (M.atomKind atom) epsilon
        (time, (z₁, secondPhase time omega v₂))
      phase = secondPhase time omega v₂ ∨
        (M.atomKind atom = .C ∧ phase = q.1) ∨ phase = q.2 := by
    fin_cases i
    · exact False.elim (hi rfl)
    · exact Or.inl (second_read time omega v₂)
    · have kindC : M.atomKind atom = .C := by
        cases kind : M.atomKind atom with
        | C => rfl
        | O => exact False.elim (hlegal kind rfl)
      exact Or.inr (Or.inl ⟨kindC, top_read_zero time omega v₂⟩)
    · exact Or.inr (Or.inr (top_read_one time omega v₂))
  let target : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    {state | Q state = 0 ∨
      ‖(state.1 (edge i)).2 - (state.1 (presentation.bottomEdgeAtSlot 0)).2‖ ≤ delta}
  have target_measurable : MeasurableSet target := by
    have selected_measurable : Measurable (fun state :
        Definition73AllEdgeRealAssociatedVariables d M => (state.1 (edge i)).2) :=
      ((measurable_pi_apply (edge i)).comp measurable_fst).snd
    have first_measurable : Measurable (fun state :
        Definition73AllEdgeRealAssociatedVariables d M =>
        (state.1 (presentation.bottomEdgeAtSlot 0)).2) :=
      ((measurable_pi_apply (presentation.bottomEdgeAtSlot 0)).comp measurable_fst).snd
    have zero_measurable : MeasurableSet
        {state : Definition73AllEdgeRealAssociatedVariables d M | Q state = 0} :=
      measurableSet_eq_fun hQ measurable_const
    exact zero_measurable.union
      (measurableSet_le (selected_measurable.sub first_measurable).norm measurable_const)
  have angular_mem (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      input time omega v₂ ∈ target := by
    by_cases zero : Q (input time omega v₂) = 0
    · exact Or.inl zero
    · obtain ⟨times, domain, clock, small_axis, small_speed, alternative, contact₂⟩ :=
        support (input time omega v₂) zero
      have clock_eq : times first = time := clock.trans (time_read time omega v₂)
      change ‖((input time omega v₂).1 firstEdge.1.1).1 - z₇.1 +
        times first • (((input time omega v₂).1 firstEdge.1.1).2 - z₇.2)‖ <
          epsilon ^ (1 - upsilon) / 2 at small_axis
      rw [first_read] at small_axis
      change (2 * max 1 (max 1 (layers.bounds.ellHi : ℝ) * (tau.1 : ℝ))) *
        ‖((input time omega v₂).1 firstEdge.1.1).2 - z₇.2‖ <
          epsilon ^ (1 - upsilon) at small_speed
      rw [first_read] at small_speed
      change epsilon ^ (1 - upsilon) ≤
          max ‖((input time omega v₂).1 firstEdge.1.1).1 - z₇.1‖
            ‖((input time omega v₂).1 firstEdge.1.1).2 - z₇.2‖ ∨
        epsilon ^ upsilon ≤ |times first - times second| at alternative
      rw [first_read] at alternative
      have member :
          let z₂ : PhasePoint d :=
            (z₁.1 + times first • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)
          let q := definition73SerialOutput (M.atomKind atom) epsilon (times first, (z₁, z₂))
          (input time omega v₂).1 (edge i) = z₂ ∨
            (M.atomKind atom = .C ∧ (input time omega v₂).1 (edge i) = q.1) ∨
            (input time omega v₂).1 (edge i) = q.2 := by
        simpa only [clock_eq] using selected_member time omega v₂
      have proximity :=
        (OriginalLayerSmallAxisVelocityGain.angular_relative_velocity_le_of_small_axis_scaled_speed_alternative
          layers tau first second times domain (M.atomKind atom) he heOne z₁ z₇ omega v₂
          ((input time omega v₂).1 (edge i)) upsilon hupsilon member contact₂
          small_axis small_speed alternative).2
      apply Or.inr
      change ‖((input time omega v₂).1 (edge i)).2 -
        ((input time omega v₂).1 firstEdge.1.1).2‖ ≤ delta
      rw [first_read]
      exact proximity
  have actual_ae := ActualAngularSourceSupport.ae_mem_retainedFixedBottomKernel_of_angular
    hd schedule hpath presentations one bottom_shape fixed_shape he fixed
    target target_measurable (by
      change ∀ (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d),
        input time omega v₂ ∈ target
      exact angular_mem)
  filter_upwards [actual_ae] with state member
  intro nonzero
  exact member.resolve_left nonzero

end

end Boltzmann.Molecule.ActualSmallAxisVelocitySupport
