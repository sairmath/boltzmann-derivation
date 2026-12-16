module

public import Boltzmann.Molecule.Definition92ActualFullIncomingVelocityGain
public import Boltzmann.Molecule.Definition92ActualFullAngularSourceSupport
public import Boltzmann.Molecule.Definition92ActualVelocityPairReadbacks

/-!
# Original full-source gain for either legal O cross-velocity pair

Locked arXiv:2408.07818v3, the original full
angular formula (9.6), Proposition 9.2(2), and the O pair reductions in
the proof on printed pages 75--78. The SAME original full molecule and
star/time test Q remain throughout; no original end is retagged as fixed.

On every literal O angular input, either legal cross gap {1,4} or {2,3}
is exactly the incoming relative-velocity norm. One measurable incoming
cutoff therefore equals Q under the actual full source, by the proved
angular-to-source AE theorem. The original incoming-pair bound is applied
once to that cutoff. Both alternatives retain its exact coefficient,
normalized norm bound, unscaled source L1 and signed bound; there is no
sum over alternatives or factor two.

Original first-position and first-speed support remain genuine outer
volumes, and all signed times remain. There is no independent source law,
integrability premise, ambient-AE restriction or speed bound on the second
incoming phase. The forbidden O serial pairs, other pairs, unrestricted
Delta and complete Proposition 9.2 are not asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFullOCrossVelocityGain

open Classical MeasureTheory
open ActualFullOneAtomSource
open scoped ENNReal InnerProductSpace

noncomputable section

/-- Either original legal O cross-velocity event has the SAME full-source
incoming-pair bound, including the first-phase volumes and single inverse
epsilon factor. The original real test is not replaced in the conclusion. -/
theorem fullRegularAssociated_bound_of_original_O_cross_velocity_support
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed) (hfull : M.IsFull)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (hO : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .O)
    {epsilon : ℝ} (he : 0 < epsilon)
    (Q : Definition73RealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B a b S R delta : ℝ) (x₀ : Position d)
    (hB : 0 ≤ B) (hdelta : 0 ≤ delta)
    (bound : ∀ input, |Q input| ≤ B)
    (support : ∀ input, Q input ≠ 0 →
      input.2 (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) ∈ Set.Icc a b ∧
      (input.1 ((definition73FullStarEdgeEquiv hfull).symm
        ((presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot
          0))).1 ∈ Metric.closedBall x₀ S ∧
      (input.1 ((definition73FullStarEdgeEquiv hfull).symm
        ((presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot
          0))).2 ∈ Metric.closedBall 0 R ∧
      (‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm
          ((presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot
            0))).2 -
        (input.1 ((definition73FullStarEdgeEquiv hfull).symm
          ((presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot
            1))).2‖ ≤ delta ∨
       ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm
          ((presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot
            1))).2 -
        (input.1 ((definition73FullStarEdgeEquiv hfull).symm
          ((presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot
            0))).2‖ ≤ delta)) :
    let K : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal delta *
      volume (Set.Icc a b) * HardSphere.collisionSphereMeasure d Set.univ *
      volume (Metric.closedBall (0 : Velocity d) delta) *
      volume (Metric.closedBall x₀ S) *
      volume (Metric.closedBall (0 : Velocity d) R)
    schedule.definition73FullRegularAssociatedLIntegral hfull hpath presentations epsilon
        (fun input => ENNReal.ofReal |Q input|) ≤
      ENNReal.ofReal ((epsilon ^ (d - 1))⁻¹) * K ∧
    Integrable Q
      (schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon) ∧
    |schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon Q| ≤
      (epsilon ^ (d - 1))⁻¹ * B * delta *
        (volume (Set.Icc a b)).toReal *
        (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (volume (Metric.closedBall (0 : Velocity d) delta)).toReal *
        (volume (Metric.closedBall x₀ S)).toReal *
        (volume (Metric.closedBall (0 : Velocity d) R)).toReal := by
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let presentation := presentations atom
  have kind : M.atomKind atom = .O := hO
  let chart := bottomPairChart d hpath presentation bottom_shape
  let E := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) hfull
  let first : M.BottomEnd :=
    ⟨presentation.bottomEdgeAtSlot 0, (bottom_shape _).mpr (Or.inl rfl)⟩
  let second : M.BottomEnd :=
    ⟨presentation.bottomEdgeAtSlot 1, (bottom_shape _).mpr (Or.inr rfl)⟩
  let firstStar := (definition73FullStarEdgeEquiv hfull).symm first.1
  let secondStar := (definition73FullStarEdgeEquiv hfull).symm second.1
  let topFirstStar := (definition73FullStarEdgeEquiv hfull).symm (presentation.topEdgeAtSlot 0)
  let topSecondStar := (definition73FullStarEdgeEquiv hfull).symm (presentation.topEdgeAtSlot 1)
  let seed : PhasePoint d × PhasePoint d → Definition73AllEdgeRealAssociatedVariables d M :=
    fun phases => definition73BottomSeed (chart.symm phases)
  let input (x₁ : Position d) (v₁ : Velocity d) (time : ℝ)
      (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      Definition73RealAssociatedVariables d M :=
    E.symm (presentation.updateAllEdgePhaseTimeState
      (seed ((x₁, v₁),
        (x₁ + time • (v₁ - v₂) - epsilon • (omega : Velocity d), v₂)))
      (definition73SerialOutput (M.atomKind atom) epsilon
        (time, ((x₁, v₁),
          (x₁ + time • (v₁ - v₂) - epsilon • (omega : Velocity d), v₂))), time))
  have first_seed (phases : PhasePoint d × PhasePoint d) :
      (seed phases).1 first.1 = phases.1 := by
    change (definition73BottomSeed (chart.symm phases)).1 first.1 = _
    rw [definition73BottomSeed_bottom]
    have readers := chart.apply_symm_apply phases
    rw [bottomPairChart_apply] at readers
    exact congrArg Prod.fst readers
  have second_seed (phases : PhasePoint d × PhasePoint d) :
      (seed phases).1 second.1 = phases.2 := by
    change (definition73BottomSeed (chart.symm phases)).1 second.1 = _
    rw [definition73BottomSeed_bottom]
    have readers := chart.apply_symm_apply phases
    rw [bottomPairChart_apply] at readers
    exact congrArg Prod.snd readers
  have first_read (x₁ : Position d) (v₁ : Velocity d) (time : ℝ)
      (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      (input x₁ v₁ time omega v₂).1 firstStar = (x₁, v₁) := by
    change presentation.updateOutgoingAllEdgePhase _ _ first.1 = _
    rw [presentation.updateOutgoingAllEdgePhase_apply_bottomEnd hpath _ _ first.1 first.2]
    exact first_seed _
  have second_read (x₁ : Position d) (v₁ : Velocity d) (time : ℝ)
      (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      (input x₁ v₁ time omega v₂).1 secondStar =
        (x₁ + time • (v₁ - v₂) - epsilon • (omega : Velocity d), v₂) := by
    change presentation.updateOutgoingAllEdgePhase _ _ second.1 = _
    rw [presentation.updateOutgoingAllEdgePhase_apply_bottomEnd hpath _ _ second.1 second.2]
    exact second_seed _
  have top_read_one (x₁ : Position d) (v₁ : Velocity d) (time : ℝ)
      (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      (input x₁ v₁ time omega v₂).1 topSecondStar =
        (definition73SerialOutput .O epsilon
          (time, ((x₁, v₁),
            (x₁ + time • (v₁ - v₂) - epsilon • (omega : Velocity d), v₂)))).2 := by
    change presentation.updateOutgoingAllEdgePhase _ _ (presentation.topEdgeAtSlot 1) = _
    rw [presentation.updateOutgoingAllEdgePhase_apply_topEdgeAtSlot hpath,
      definition73PhasePairAtSlot_one, kind]
  have top_read_zero (x₁ : Position d) (v₁ : Velocity d) (time : ℝ)
      (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      (input x₁ v₁ time omega v₂).1 topFirstStar =
        (definition73SerialOutput .O epsilon
          (time, ((x₁, v₁),
            (x₁ + time • (v₁ - v₂) - epsilon • (omega : Velocity d), v₂)))).1 := by
    change presentation.updateOutgoingAllEdgePhase _ _ (presentation.topEdgeAtSlot 0) = _
    rw [presentation.updateOutgoingAllEdgePhase_apply_topEdgeAtSlot hpath,
      definition73PhasePairAtSlot_zero, kind]
  let target : Set (Definition73RealAssociatedVariables d M) :=
    {state | ‖(state.1 firstStar).2 - (state.1 secondStar).2‖ ≤ delta}
  have target_measurable : MeasurableSet target := by
    have first_measurable : Measurable (fun state : Definition73RealAssociatedVariables d M =>
        (state.1 firstStar).2) :=
      ((measurable_pi_apply firstStar).comp measurable_fst).snd
    have second_measurable : Measurable (fun state : Definition73RealAssociatedVariables d M =>
        (state.1 secondStar).2) :=
      ((measurable_pi_apply secondStar).comp measurable_fst).snd
    exact measurableSet_le (first_measurable.sub second_measurable).norm measurable_const
  let cutoff : Definition73RealAssociatedVariables d M → ℝ := target.indicator Q
  have cutoff_measurable : Measurable cutoff := hQ.indicator target_measurable
  have cutoff_bound (state : Definition73RealAssociatedVariables d M) : |cutoff state| ≤ B := by
    by_cases member : state ∈ target
    · simpa only [cutoff, Set.indicator_of_mem member] using bound state
    · simpa only [cutoff, Set.indicator_of_notMem member, abs_zero] using hB
  have cutoff_nonzero (state : Definition73RealAssociatedVariables d M)
      (nonzero : cutoff state ≠ 0) : Q state ≠ 0 ∧ state ∈ target := by
    have member : state ∈ target := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside Q)
    exact ⟨by simpa only [cutoff, Set.indicator_of_mem member] using nonzero, member⟩
  have angular_agreement (x₁ : Position d) (v₁ : Velocity d) (time : ℝ)
      (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      cutoff (input x₁ v₁ time omega v₂) = Q (input x₁ v₁ time omega v₂) := by
    by_cases zero : Q (input x₁ v₁ time omega v₂) = 0
    · simp only [cutoff, Set.indicator_apply, zero, ite_self]
    · have pair_identity :=
        ActualVelocityPairReadbacks.serialOutput_O_angular_nonserial_velocity_pairs
          epsilon (x₁, v₁) time omega v₂
      have incoming_close : ‖v₁ - v₂‖ ≤ delta := by
        rcases (support (input x₁ v₁ time omega v₂) zero).2.2.2 with first_cross | second_cross
        · change ‖((input x₁ v₁ time omega v₂).1 firstStar).2 -
            ((input x₁ v₁ time omega v₂).1 topSecondStar).2‖ ≤ delta at first_cross
          rw [first_read, top_read_one] at first_cross
          exact pair_identity.2.2.1.symm.trans_le first_cross
        · change ‖((input x₁ v₁ time omega v₂).1 secondStar).2 -
            ((input x₁ v₁ time omega v₂).1 topFirstStar).2‖ ≤ delta at second_cross
          rw [second_read, top_read_zero] at second_cross
          exact pair_identity.2.2.2.1.symm.trans_le second_cross
      have member : input x₁ v₁ time omega v₂ ∈ target := by
        change ‖((input x₁ v₁ time omega v₂).1 firstStar).2 -
          ((input x₁ v₁ time omega v₂).1 secondStar).2‖ ≤ delta
        rw [first_read, second_read]
        exact incoming_close
      exact Set.indicator_of_mem member Q
  have actual_ae : cutoff =ᵐ[
      schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon] Q :=
    ActualFullAngularSourceSupport.ae_eq_fullRegularAssociatedMeasure_of_angular
      hd schedule hpath hfull presentations one bottom_shape he
      cutoff Q cutoff_measurable hQ (by
        change ∀ (x₁ : Position d) (v₁ : Velocity d) (time : ℝ)
          (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d),
          cutoff (input x₁ v₁ time omega v₂) = Q (input x₁ v₁ time omega v₂)
        exact angular_agreement)
  have estimate :=
    ActualFullIncomingVelocityGain.fullRegularAssociated_bound_of_original_incoming_velocity_support
      hd schedule hpath hfull presentations one bottom_shape he
      cutoff cutoff_measurable B a b S R delta x₀ hB hdelta cutoff_bound (by
        intro state nonzero
        obtain ⟨original_nonzero, member⟩ := cutoff_nonzero state nonzero
        obtain ⟨time, position, velocity, _⟩ := support state original_nonzero
        exact ⟨time, position, velocity, member⟩)
  obtain ⟨norm_bound, actual_integrable, signed_bound⟩ := estimate
  have norm_eq :
      schedule.definition73FullRegularAssociatedLIntegral hfull hpath presentations epsilon
          (fun state => ENNReal.ofReal |cutoff state|) =
        schedule.definition73FullRegularAssociatedLIntegral hfull hpath presentations epsilon
          (fun state => ENNReal.ofReal |Q state|) :=
    congrArg (fun value : ℝ≥0∞ =>
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) * value)
      (lintegral_congr_ae (actual_ae.fun_comp fun value : ℝ => ENNReal.ofReal |value|))
  have signed_eq :
      schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon cutoff =
        schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon Q :=
    congrArg (fun value : ℝ => definition73AssociatedEpsilonFactor d M epsilon * value)
      (integral_congr_ae actual_ae)
  rw [norm_eq] at norm_bound
  rw [signed_eq] at signed_bound
  exact ⟨norm_bound, actual_integrable.congr actual_ae, signed_bound⟩

end

end Boltzmann.Molecule.ActualFullOCrossVelocityGain
