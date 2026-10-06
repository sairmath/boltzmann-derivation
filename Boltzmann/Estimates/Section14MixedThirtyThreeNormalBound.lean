module

public import Boltzmann.Estimates.Prop1217ActualOutgoingMixedNativeJointKernel
public import Boltzmann.Estimates.Definition93OutgoingOMixedCBoundedEitherGain
public import Boltzmann.Estimates.Definition93OutgoingOMixedOBoundedEitherGain
public import Boltzmann.Estimates.Definition93OriginalThirtyThreeCommonThreshold
public import Boltzmann.Estimates.OutgoingMixedCrudeSourceBound

public import Boltzmann.Estimates.Prop1217ActualIncomingMixedNativeJointKernel
public import Boltzmann.Estimates.IncomingOMixedScaledUniformLogGain
public import Boltzmann.Estimates.IncomingMixedCrudeSourceBound

/-!
# The SAME actual mixed 33A source has normal and good bounds

Preserve the existing independently constructed native source and its
pointwise original-slice equality. Apply the proved ordinary time-window
bound and the good estimate to that SAME source before choosing tests.
No additional event or smallness is used for the normal bound.
Consumer: selected/unselected actual 33A factors in (14.28)/P6.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- The explicit outgoing actual-free/raw-G kernel has true every-input
L1, signed and absolute gains for both original C slots and the O slot1 case. -/
theorem section14_outgoing_mixed_thirtyThree_gain_and_normal_bound
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).topEdgeAtSlot slot = bond)
    (secondBond : (presentations G).bottomEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (branch : data.incidence.atomKind F = .C ∨
      (data.incidence.atomKind F = .O ∧ slot = 1))
    (hO : data.incidence.atomKind G = .O)
    (hd2 : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∃ K : Kernel (Definition73FixedPhaseConfiguration d data.incidence)
        (Definition73AllEdgeRealAssociatedVariables d data.incidence),
      IsSFiniteKernel K ∧
      (∀ fixed, K fixed =
        schedule.definition73RawBottomBoundaryKernel presentations epsilon ∘ₘ
          (volume : Measure (PhasePoint d)).map (fun second =>
            (OutgoingOMixedBottomChart.originalBottomTripleChart data wellFormed F G different exhaustive presentations
              bond bondForm uniqueBond secondBond noEmpty d).symm
              (((OrientedOriginalFixedPairVolume.fixedPairChart data wellFormed F G presentations 1 fixed_shape d) fixed).1, (second, ((OrientedOriginalFixedPairVolume.fixedPairChart data wellFormed F G presentations 1 fixed_shape d) fixed).2)))) ∧

      (∀ T : Definition73FixedPhaseConfiguration d data.incidence ×
          Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
        Measurable T →
        (∫⁻ state, T (definition73RestrictFixedPhase d data.incidence state.1, state)
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
          ∫⁻ originalFixed, ∫⁻ state, T (originalFixed, state) ∂K originalFixed ∂volume) ∧
      (∀ (tau : PositiveLayerWidth)
          (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ), Measurable Q →
        ∀ (B R : ℝ), 0 ≤ R → (∀ state, |Q state| ≤ B) →
          (∀ state, Q state ≠ 0 →
            (∀ edge, ‖(state.1 edge).2‖ ≤ R) ∧
              state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau) →
          let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
          let coefficient := (ENNReal.ofReal (2 * R) * ENNReal.ofReal B) *
            (collisionSphereMeasure d Set.univ * volume (Metric.closedBall (0 : Velocity d) R)) *
            ENNReal.ofReal (tau.1 : ℝ)
          ∀ fixed, Integrable Q (K fixed) ∧
            ENNReal.ofReal factor * (∫⁻ state, ENNReal.ofReal |Q state| ∂K fixed) ≤ coefficient ∧
            |factor * ∫ state, Q state ∂K fixed| ≤ coefficient.toReal) ∧
      ∀ (tau : PositiveLayerWidth),
        epsilon ≤ OriginalThirtyThreeCommonThreshold.commonThreshold
          d data.layers.bounds.ellHi (tau.1 : ℝ) →
        ∀ (upsilon : ℝ), (0 < upsilon ∧ upsilon < 1 / 3) →
          ∀ (Cstar : ℝ) (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ),
            Measurable Q → ∀ (B : ℝ), 0 ≤ B → (∀ state, |Q state| ≤ B) →
            (∀ state, Q state ≠ 0 →
              (∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
              state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau) →
            (data.layers.atomLayer F ≠ data.layers.atomLayer G ∨
              ∀ state, Q state ≠ 0 →
                (epsilon ^ (1 - upsilon) ≤
                  max ‖(state.1 ((presentations F).bottomEdgeAtSlot 0)).1 -
                      (state.1 ((presentations G).topEdgeAtSlot 1)).1‖
                    ‖(state.1 ((presentations F).bottomEdgeAtSlot 0)).2 -
                      (state.1 ((presentations G).topEdgeAtSlot 1)).2‖ ∨
                  epsilon ^ upsilon ≤ |state.2 F - state.2 G|)) →
            let output := fun fixed => definition73AssociatedEpsilonFactor d data.incidence epsilon *
              ∫ state, Q state ∂K fixed
            let bound := B * epsilon ^ upsilon *
              |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3)
            Measurable output ∧ ∀ fixed, Integrable Q (K fixed) ∧ |output fixed| ≤ bound ∧
              definition73AssociatedEpsilonFactor d data.incidence epsilon *
                (∫⁻ state, ENNReal.ofReal |Q state| ∂K fixed).toReal ≤ bound := by
  obtain ⟨K, hK, fiber, _, source⟩ := q1217_actual_outgoing_mixed_native_joint_kernel
    data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
    firstBond secondBond fixed_shape noEmpty schedule hO epsilon
  letI : IsSFiniteKernel K := hK
  refine ⟨K, hK, fiber, source, ?_, ?_⟩
  · intro tau Q measurableQ B R nonnegativeRadius bounded support factor coefficient fixed
    rw [fiber fixed]
    exact OutgoingMixedCrudeSourceBound.integrable_and_abs_normalizedIntegral_le_original_layer
      data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond firstBond
      secondBond fixed_shape noEmpty schedule hO (by omega : 0 < d) he tau
      (OrientedOriginalFixedPairVolume.fixedPairChart data wellFormed F G presentations 1 fixed_shape d fixed)
      Q measurableQ B R nonnegativeRadius bounded support
  · intro tau small upsilon hu Cstar Q hQ B hB bounded support cases output bound
    refine ⟨measurable_const.mul hQ.stronglyMeasurable.integral_kernel.measurable, ?_⟩
    intro fixed
    let boundary := OrientedOriginalFixedPairVolume.fixedPairChart
      data wellFormed F G presentations 1 fixed_shape d fixed
    have thresholds := OriginalThirtyThreeCommonThreshold.bounds_of_le_commonThreshold
      d data.layers.bounds.ellHi (tau.1 : ℝ) he small
    have estimate
        (P : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
        (hP : Measurable P) (Pbound : ∀ state, |P state| ≤ B)
        (Psupport : ∀ state, P state ≠ 0 →
          (∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
          state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
        (Pcases : data.layers.atomLayer F ≠ data.layers.atomLayer G ∨
          ∀ state, P state ≠ 0 →
            (epsilon ^ (1 - upsilon) ≤
              max ‖(state.1 ((presentations F).bottomEdgeAtSlot 0)).1 -
                  (state.1 ((presentations G).topEdgeAtSlot 1)).1‖
                ‖(state.1 ((presentations F).bottomEdgeAtSlot 0)).2 -
                  (state.1 ((presentations G).topEdgeAtSlot 1)).2‖ ∨
              epsilon ^ upsilon ≤ |state.2 F - state.2 G|)) :
        Integrable P (K fixed) ∧
          |definition73AssociatedEpsilonFactor d data.incidence epsilon *
            ∫ state, P state ∂K fixed| ≤ bound := by
      rw [fiber fixed]
      rcases branch with hC | ⟨hF, hslot⟩
      · exact OutgoingOMixedCBoundedEitherGain.integrable_and_abs_normalizedIntegral_le_bounded_either_case_C_log
          data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
          firstBond secondBond fixed_shape noEmpty schedule hC hO hd2 he tau thresholds.2.1
          upsilon hu boundary Cstar P hP B hB Pbound Psupport Pcases
      · subst slot
        have gain := OutgoingOMixedOBoundedEitherGain.integrable_and_abs_normalizedIntegral_le_original_bounded_either_O_log
          data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
          firstBond secondBond fixed_shape noEmpty schedule hF hO hd2 he tau thresholds.1
          upsilon hu boundary Cstar P hP B hB Pbound Psupport Pcases
        exact ⟨gain.1, gain.2.trans
          (OriginalThirtyThreeCommonThreshold.bounded_log_power_two_le_three
            d data.layers.bounds.ellHi (tau.1 : ℝ) he small upsilon Cstar B hB)⟩
    have signed := estimate Q hQ bounded support cases
    have absCases : data.layers.atomLayer F ≠ data.layers.atomLayer G ∨
        ∀ state, |Q state| ≠ 0 →
          (epsilon ^ (1 - upsilon) ≤
            max ‖(state.1 ((presentations F).bottomEdgeAtSlot 0)).1 -
                (state.1 ((presentations G).topEdgeAtSlot 1)).1‖
              ‖(state.1 ((presentations F).bottomEdgeAtSlot 0)).2 -
                (state.1 ((presentations G).topEdgeAtSlot 1)).2‖ ∨
            epsilon ^ upsilon ≤ |state.2 F - state.2 G|) :=
      cases.imp_right fun event state nonzero => event state (abs_ne_zero.mp nonzero)
    have absolute := estimate (fun state => |Q state|) hQ.abs
      (fun state => by simpa only [abs_abs] using bounded state)
      (fun state nonzero => support state (abs_ne_zero.mp nonzero)) absCases
    have conversion := ofReal_integral_eq_lintegral_ofReal absolute.1
      (ae_of_all _ fun _ => abs_nonneg _)
    refine ⟨signed.1, signed.2, ?_⟩
    rw [← conversion, ENNReal.toReal_ofReal (integral_nonneg (fun _ => abs_nonneg _))]
    exact (le_abs_self _).trans absolute.2

end

end Boltzmann.HardSphere

/-!
# The SAME actual mixed 33A source has normal and good bounds

Preserve the existing independently constructed native source and its
pointwise original-slice equality. Apply the proved ordinary time-window
bound and the good estimate to that SAME source before choosing tests.
No additional event or smallness is used for the normal bound.
Consumer: selected/unselected actual 33A factors in (14.28)/P6.1.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- The actual incoming mixed C/O kernel has the full original joint law
and true L1, signed and absolute gains at every original fixed tuple. -/
theorem section14_incoming_mixed_thirtyThree_gain_and_normal_bound
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot slot = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hC : data.incidence.atomKind F = .C) (hO : data.incidence.atomKind G = .O)
    (hd2 : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∃ K : Kernel (Definition73FixedPhaseConfiguration d data.incidence)
        (Definition73AllEdgeRealAssociatedVariables d data.incidence),
      IsSFiniteKernel K ∧
      (∀ fixed, K fixed = (volume : Measure (PhasePoint d)).bind
        (fun free => RegularJointBackwardAssembly.backwardRegularStateKernel schedule wellFormed.linePathWellFormed
          presentations epsilon
          ((IncomingOMixedTopChart.originalTopTripleChart data wellFormed F G different exhaustive presentations bond bondForm uniqueBond secondBond noEmpty d).symm (((IncomingOMixedFixedPairVolume.fixedPairChart data wellFormed F G presentations fixed_shape d) fixed).1, (free, ((IncomingOMixedFixedPairVolume.fixedPairChart data wellFormed F G presentations fixed_shape d) fixed).2))))) ∧

      (∀ T : Definition73FixedPhaseConfiguration d data.incidence ×
          Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
        Measurable T →
        (∫⁻ state, T (definition73RestrictFixedPhase d data.incidence state.1, state)
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
          ∫⁻ originalFixed, ∫⁻ state, T (originalFixed, state) ∂K originalFixed ∂volume) ∧
      (∀ (tau : PositiveLayerWidth)
          (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ), Measurable Q →
        ∀ (B R : ℝ), 0 ≤ R → (∀ state, |Q state| ≤ B) →
          (∀ state, Q state ≠ 0 →
            (∀ edge, ‖(state.1 edge).2‖ ≤ R) ∧
              state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau) →
          let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
          let coefficient := (ENNReal.ofReal (2 * R) * ENNReal.ofReal B) *
            (collisionSphereMeasure d Set.univ * volume (Metric.closedBall (0 : Velocity d) R)) *
            ENNReal.ofReal (tau.1 : ℝ)
          ∀ fixed, Integrable Q (K fixed) ∧
            ENNReal.ofReal factor * (∫⁻ state, ENNReal.ofReal |Q state| ∂K fixed) ≤ coefficient ∧
            |factor * ∫ state, Q state ∂K fixed| ≤ coefficient.toReal) ∧
      ∀ (tau : PositiveLayerWidth),
        epsilon ≤ OriginalThirtyThreeCommonThreshold.commonThreshold
          d data.layers.bounds.ellHi (tau.1 : ℝ) →
        ∀ (upsilon : ℝ), (0 < upsilon ∧ upsilon < 1 / 3) →
          ∀ (Cstar : ℝ) (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ),
            Measurable Q → ∀ (B : ℝ), 0 ≤ B → (∀ state, |Q state| ≤ B) →
            (∀ state, Q state ≠ 0 →
              (∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
              state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau) →
            (data.layers.atomLayer F ≠ data.layers.atomLayer G ∨
              ∀ state, Q state ≠ 0 →
                (epsilon ^ (1 - upsilon) ≤
                  max ‖(state.1 ((presentations F).topEdgeAtSlot 0)).1 -
                      (state.1 ((presentations G).bottomEdgeAtSlot 1)).1‖
                    ‖(state.1 ((presentations F).topEdgeAtSlot 0)).2 -
                      (state.1 ((presentations G).bottomEdgeAtSlot 1)).2‖ ∨
                  epsilon ^ upsilon ≤ |state.2 F - state.2 G|)) →
            let output := fun fixed => definition73AssociatedEpsilonFactor d data.incidence epsilon *
              ∫ state, Q state ∂K fixed
            let bound := B * epsilon ^ upsilon *
              |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3)
            Measurable output ∧ ∀ fixed, Integrable Q (K fixed) ∧ |output fixed| ≤ bound ∧
              definition73AssociatedEpsilonFactor d data.incidence epsilon *
                (∫⁻ state, ENNReal.ofReal |Q state| ∂K fixed).toReal ≤ bound := by
  obtain ⟨K, hK, fiber, source⟩ := q1217_actual_incoming_mixed_native_joint_kernel
    data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
    secondBond fixed_shape noEmpty schedule hO (by omega : 0 < d) he
  letI : IsSFiniteKernel K := hK
  refine ⟨K, hK, fiber, source, ?_, ?_⟩
  · intro tau Q measurableQ B R nonnegativeRadius bounded support factor coefficient fixed
    rw [fiber fixed]
    have topSupport (state) (nonzero : Q state ≠ 0) :
        state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
          ‖(state.1 ((presentations F).topEdgeAtSlot 0)).2‖ ≤ R ∧
          ‖(state.1 ((presentations F).topEdgeAtSlot 1)).2‖ ≤ R :=
      ⟨(support state nonzero).2, (support state nonzero).1 _, (support state nonzero).1 _⟩
    have result := IncomingMixedCrudeSourceBound.integrable_and_abs_normalizedIntegral_le_original_layer
      data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond firstBond
      secondBond fixed_shape noEmpty schedule hC hO (by omega : 0 < d) he tau fixed
      Q measurableQ B R nonnegativeRadius bounded topSupport
    exact ⟨result.1, result.2.2⟩
  · intro tau small upsilon hu Cstar Q hQ B hB bounded support cases output bound
    refine ⟨measurable_const.mul hQ.stronglyMeasurable.integral_kernel.measurable, ?_⟩
    intro fixed
    have smallC := (OriginalThirtyThreeCommonThreshold.bounds_of_le_commonThreshold
      d data.layers.bounds.ellHi (tau.1 : ℝ) he small).2.1
    have signed : Integrable Q (K fixed) ∧ |output fixed| ≤ bound := by
      change Integrable Q (K fixed) ∧
        |definition73AssociatedEpsilonFactor d data.incidence epsilon * ∫ state, Q state ∂K fixed| ≤ bound
      rw [fiber fixed]
      exact IncomingOMixedScaledUniformLogGain.integrable_and_abs_normalizedIntegral_le_scaled_original_cases_log
        data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
        firstBond secondBond fixed_shape noEmpty schedule hC hO hd2 he tau smallC upsilon hu
        fixed Cstar Q hQ B hB bounded support cases
    have absSupport := fun state (nonzero : |Q state| ≠ 0) =>
      support state (abs_ne_zero.mp nonzero)
    have absCases : data.layers.atomLayer F ≠ data.layers.atomLayer G ∨
        ∀ state, |Q state| ≠ 0 →
          (epsilon ^ (1 - upsilon) ≤
            max ‖(state.1 ((presentations F).topEdgeAtSlot 0)).1 -
                (state.1 ((presentations G).bottomEdgeAtSlot 1)).1‖
              ‖(state.1 ((presentations F).topEdgeAtSlot 0)).2 -
                (state.1 ((presentations G).bottomEdgeAtSlot 1)).2‖ ∨
            epsilon ^ upsilon ≤ |state.2 F - state.2 G|) :=
      cases.imp_right fun event state nonzero => event state (abs_ne_zero.mp nonzero)
    have absolute : Integrable (fun state => |Q state|) (K fixed) ∧
        |definition73AssociatedEpsilonFactor d data.incidence epsilon *
          ∫ state, |Q state| ∂K fixed| ≤ bound := by
      rw [fiber fixed]
      exact IncomingOMixedScaledUniformLogGain.integrable_and_abs_normalizedIntegral_le_scaled_original_cases_log
        data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
        firstBond secondBond fixed_shape noEmpty schedule hC hO hd2 he tau smallC upsilon hu
        fixed Cstar (fun state => |Q state|) hQ.abs B hB
        (fun state => by simpa only [abs_abs] using bounded state) absSupport absCases
    have conversion := ofReal_integral_eq_lintegral_ofReal absolute.1
      (ae_of_all _ fun _ => abs_nonneg _)
    refine ⟨signed.1, signed.2, ?_⟩
    rw [← conversion, ENNReal.toReal_ofReal (integral_nonneg (fun _ => abs_nonneg _))]
    exact (le_abs_self _).trans absolute.2

end

end Boltzmann.HardSphere
