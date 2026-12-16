module

public import Boltzmann.Molecule.Definition92ActualFullIncomingVelocityGain
public import Boltzmann.Molecule.Definition92ActualFullAngularSourceSupport
public import Boltzmann.Molecule.Definition92ActualVelocityPairReadbacks

/-!
# Original full-source outgoing relative-velocity gain

Locked source: arXiv:2408.07818v3, the original angular formula (9.6)
and the outgoing pair {3,4} in Proposition 9.2(2), printed pages 75--78.
On the literal full-source angular input, the C output preserves the
incoming relative-velocity norm by the proved reflection identity; the
O output preserves the complete two incoming phases.

A single measurable incoming-gap cutoff of the SAME original star/time
Q therefore equals Q almost everywhere for the actual full regular
source. The already proved incoming estimate applies to that cutoff and
transfers its normalized norm, genuine unscaled L1, and signed bound back
to Q. The original first-position, first-speed and time support remain;
no bound on the second absolute speed is introduced.

The exact coefficient is unchanged, with one inverse epsilon power.
No end is retagged, no all-state scattering equation or ambient-AE
restriction is used, and no source law or L1 premise is assumed. This is
the full-source outgoing pair only, not unrestricted Delta or full P9.2.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFullOutgoingVelocityGain

open Classical MeasureTheory
open ActualFullOneAtomSource
open scoped ENNReal InnerProductSpace

noncomputable section

/-- Literal outgoing relative-velocity support has exactly the incoming
full-source coefficient, for both C and O, on the SAME original test. -/
theorem fullRegularAssociated_bound_of_original_outgoing_velocity_support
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
      ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm
          ((presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot
            0))).2 -
        (input.1 ((definition73FullStarEdgeEquiv hfull).symm
          ((presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot
            1))).2‖ ≤ delta) :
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
    rw [presentation.updateOutgoingAllEdgePhase_apply_bottomEnd
      hpath _ _ first.1 first.2]
    exact first_seed _
  have second_read (x₁ : Position d) (v₁ : Velocity d) (time : ℝ)
      (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      (input x₁ v₁ time omega v₂).1 secondStar =
        (x₁ + time • (v₁ - v₂) - epsilon • (omega : Velocity d), v₂) := by
    change presentation.updateOutgoingAllEdgePhase _ _ second.1 = _
    rw [presentation.updateOutgoingAllEdgePhase_apply_bottomEnd
      hpath _ _ second.1 second.2]
    exact second_seed _
  have top_read_zero (x₁ : Position d) (v₁ : Velocity d) (time : ℝ)
      (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      (input x₁ v₁ time omega v₂).1 topFirstStar =
        (definition73SerialOutput (M.atomKind atom) epsilon
          (time, ((x₁, v₁),
            (x₁ + time • (v₁ - v₂) - epsilon • (omega : Velocity d), v₂)))).1 := by
    change presentation.updateOutgoingAllEdgePhase _ _ (presentation.topEdgeAtSlot 0) = _
    rw [presentation.updateOutgoingAllEdgePhase_apply_topEdgeAtSlot hpath,
      definition73PhasePairAtSlot_zero]
  have top_read_one (x₁ : Position d) (v₁ : Velocity d) (time : ℝ)
      (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      (input x₁ v₁ time omega v₂).1 topSecondStar =
        (definition73SerialOutput (M.atomKind atom) epsilon
          (time, ((x₁, v₁),
            (x₁ + time • (v₁ - v₂) - epsilon • (omega : Velocity d), v₂)))).2 := by
    change presentation.updateOutgoingAllEdgePhase _ _ (presentation.topEdgeAtSlot 1) = _
    rw [presentation.updateOutgoingAllEdgePhase_apply_topEdgeAtSlot hpath,
      definition73PhasePairAtSlot_one]
  have output_relative (x₁ : Position d) (v₁ : Velocity d) (time : ℝ)
      (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      let q := definition73SerialOutput (M.atomKind atom) epsilon
        (time, ((x₁, v₁),
          (x₁ + time • (v₁ - v₂) - epsilon • (omega : Velocity d), v₂)))
      ‖q.1.2 - q.2.2‖ = ‖v₁ - v₂‖ := by
    cases kind : M.atomKind atom with
    | C =>
      exact (ActualVelocityPairReadbacks.serialOutput_C_angular_remaining_velocity_pairs
        he (x₁, v₁) time omega v₂).2.2.2.2
    | O =>
      exact (ActualVelocityPairReadbacks.serialOutput_O_angular_nonserial_velocity_pairs
        epsilon (x₁, v₁) time omega v₂).2.2.2.2
  let target : Set (Definition73RealAssociatedVariables d M) :=
    {state | ‖(state.1 firstStar).2 - (state.1 secondStar).2‖ ≤ delta}
  have target_measurable : MeasurableSet target := by
    have first_measurable : Measurable
        (fun state : Definition73RealAssociatedVariables d M => (state.1 firstStar).2) :=
      ((measurable_pi_apply firstStar).comp measurable_fst).snd
    have second_measurable : Measurable
        (fun state : Definition73RealAssociatedVariables d M => (state.1 secondStar).2) :=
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
    · have original_gap := (support (input x₁ v₁ time omega v₂) zero).2.2.2
      change ‖((input x₁ v₁ time omega v₂).1 topFirstStar).2 -
        ((input x₁ v₁ time omega v₂).1 topSecondStar).2‖ ≤ delta at original_gap
      rw [top_read_zero, top_read_one] at original_gap
      have member : input x₁ v₁ time omega v₂ ∈ target := by
        change ‖((input x₁ v₁ time omega v₂).1 firstStar).2 -
          ((input x₁ v₁ time omega v₂).1 secondStar).2‖ ≤ delta
        rw [first_read, second_read]
        exact (output_relative x₁ v₁ time omega v₂).symm.trans_le original_gap
      exact Set.indicator_of_mem member Q
  have actual_ae : cutoff =ᵐ[schedule.definition73FullRegularAssociatedMeasure
      hfull hpath presentations epsilon] Q :=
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
        obtain ⟨htime, hposition, hvelocity, _⟩ := support state original_nonzero
        exact ⟨htime, hposition, hvelocity, member⟩)
  obtain ⟨norm_bound, actual_integrable, signed_bound⟩ := estimate
  have norm_eq :
      schedule.definition73FullRegularAssociatedLIntegral hfull hpath presentations epsilon
          (fun state => ENNReal.ofReal |cutoff state|) =
        schedule.definition73FullRegularAssociatedLIntegral hfull hpath presentations epsilon
          (fun state => ENNReal.ofReal |Q state|) := by
    unfold RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
    exact congrArg (fun value : ℝ≥0∞ =>
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) * value)
      (lintegral_congr_ae (actual_ae.fun_comp fun value : ℝ => ENNReal.ofReal |value|))
  have integral_eq :
      schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon cutoff =
        schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon Q := by
    unfold RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedIntegral
    exact congrArg (fun value : ℝ => definition73AssociatedEpsilonFactor d M epsilon * value)
      (integral_congr_ae actual_ae)
  rw [norm_eq] at norm_bound
  rw [integral_eq] at signed_bound
  exact ⟨norm_bound, actual_integrable.congr actual_ae, signed_bound⟩

end

end Boltzmann.Molecule.ActualFullOutgoingVelocityGain
