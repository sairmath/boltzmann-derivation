module

public import Boltzmann.Molecule.Definition93OriginalTwoTopBoundaryDensity
public import Boltzmann.Estimates.OriginalTwoTopScaledUniformLogGain
public import Boltzmann.Estimates.OriginalTwoTopSerialScaledUniformLogGain
public import Boltzmann.Estimates.OriginalTwoTopOScaledUniformLogGain
public import Boltzmann.Estimates.Definition93OriginalThirtyThreeCommonThreshold
public import Boltzmann.Estimates.OriginalTwoTopCrudeSourceBound
public import Boltzmann.Estimates.OriginalTwoTopSerialCrudeSourceBound
public import Boltzmann.Estimates.OriginalTwoTopOCrudeSourceBound

/-!
# The SAME explicit two-top 33A source has normal and good bounds

Use the existing three actual normal-source estimates and C/O good
estimates on the same retained-top kernel. Both C bond slots and the
regular O case retain their genuine full joint law and explicit kernel
identity. Normal tests need no good event or epsilon smallness.
Consumer: the actual selected/unselected 33A factors in (14.28)/P6.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open RetainedFixedTopDisintegration OriginalTwoTopFixedPairVolume
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- One explicit two-top native source retains its normal and good bounds
at every original fixed tuple, together with the complete joint law. -/
theorem section14_two_top_thirtyThree_gain_and_normal_bound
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
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (branch : data.incidence.atomKind F = .C ∨
      (data.incidence.atomKind F = .O ∧ slot = 1))
    (hd2 : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∃ K : Kernel (Definition73FixedPhaseConfiguration d data.incidence)
        (Definition73AllEdgeRealAssociatedVariables d data.incidence),
      IsSFiniteKernel K ∧
      K = (retainedFixedTopKernel (d := d) schedule wellFormed.linePathWellFormed presentations epsilon).comap
        (fixedTopChart data F G presentations fixed_shape d)
        (fixedTopChart data F G presentations fixed_shape d).measurable ∧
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
                      (state.1 ((presentations G).topEdgeAtSlot 1)).1‖
                    ‖(state.1 ((presentations F).topEdgeAtSlot 0)).2 -
                      (state.1 ((presentations G).topEdgeAtSlot 1)).2‖ ∨
                  epsilon ^ upsilon ≤ |state.2 F - state.2 G|)) →
            let output := fun fixed => definition73AssociatedEpsilonFactor d data.incidence epsilon *
              ∫ state, Q state ∂K fixed
            let bound := B * epsilon ^ upsilon *
              |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3)
            Measurable output ∧ ∀ fixed, Integrable Q (K fixed) ∧ |output fixed| ≤ bound ∧
              definition73AssociatedEpsilonFactor d data.incidence epsilon *
                (∫⁻ state, ENNReal.ofReal |Q state| ∂K fixed).toReal ≤ bound := by
  let chart := fixedTopChart data F G presentations fixed_shape d
  let native := retainedFixedTopKernel (d := d) schedule
    wellFormed.linePathWellFormed presentations epsilon
  letI : IsSFiniteKernel native := isSFiniteKernel_retainedFixedTopKernel
    schedule wellFormed.linePathWellFormed presentations epsilon
  let K := native.comap chart chart.measurable
  letI : IsSFiniteKernel K := by dsimp only [K]; infer_instance
  refine ⟨K, inferInstance, rfl, ?_, ?_, ?_⟩
  · intro T hT
    exact OriginalTwoTopBoundaryDensity.lintegral_joint_allFixed_retainedTop_test
      data F G presentations fixed_shape schedule wellFormed.linePathWellFormed
      (by omega : 0 < d) he hT
  · intro tau Q measurableQ B R nonnegativeRadius bounded support factor coefficient fixed
    have topSupport (state) (nonzero : Q state ≠ 0) :
        state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
          ‖(state.1 ((presentations F).topEdgeAtSlot 0)).2‖ ≤ R ∧
          ‖(state.1 ((presentations F).topEdgeAtSlot 1)).2‖ ≤ R :=
      ⟨(support state nonzero).2, (support state nonzero).1 _, (support state nonzero).1 _⟩
    rcases branch with hC | ⟨hO, hslot⟩
    · fin_cases slot
      · exact OriginalTwoTopSerialCrudeSourceBound.integrable_and_abs_normalizedIntegral_le_original_layer
          data wellFormed F G different exhaustive presentations bond bondForm uniqueBond firstBond
          secondBond fixed_shape noEmpty schedule hC (by omega : 0 < d) he tau (chart fixed)
          Q measurableQ B R nonnegativeRadius bounded topSupport
      · exact OriginalTwoTopCrudeSourceBound.integrable_and_abs_normalizedIntegral_le_original_layer
          data wellFormed F G different exhaustive presentations bond bondForm uniqueBond firstBond
          secondBond fixed_shape noEmpty schedule hC (by omega : 0 < d) he tau (chart fixed)
          Q measurableQ B R nonnegativeRadius bounded topSupport
    · subst slot
      exact OriginalTwoTopOCrudeSourceBound.integrable_and_abs_normalizedIntegral_le_original_layer
        data wellFormed F G different exhaustive presentations bond bondForm uniqueBond firstBond
        secondBond fixed_shape noEmpty schedule hO (by omega : 0 < d) he tau (chart fixed)
        Q measurableQ B R nonnegativeRadius bounded topSupport
  · intro tau small upsilon hu Cstar Q hQ B hB bounded support cases output bound
    refine ⟨measurable_const.mul hQ.stronglyMeasurable.integral_kernel.measurable, ?_⟩
    intro fixed
    let boundary := chart fixed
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
              max ‖(state.1 ((presentations F).topEdgeAtSlot 0)).1 -
                  (state.1 ((presentations G).topEdgeAtSlot 1)).1‖
                ‖(state.1 ((presentations F).topEdgeAtSlot 0)).2 -
                  (state.1 ((presentations G).topEdgeAtSlot 1)).2‖ ∨
              epsilon ^ upsilon ≤ |state.2 F - state.2 G|)) :
        Integrable P (K fixed) ∧
          |definition73AssociatedEpsilonFactor d data.incidence epsilon *
            ∫ state, P state ∂K fixed| ≤ bound := by
      change Integrable P (native boundary) ∧
        |definition73AssociatedEpsilonFactor d data.incidence epsilon *
          ∫ state, P state ∂native boundary| ≤ bound
      rcases branch with hC | ⟨hF, hslot⟩
      · fin_cases slot
        · exact OriginalTwoTopSerialScaledUniformLogGain.integrable_and_abs_normalizedIntegral_le_scaled_original_cases_log
            data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
            firstBond secondBond fixed_shape noEmpty schedule hC hd2 he tau thresholds.2.1
            upsilon hu boundary Cstar P hP B hB Pbound Psupport Pcases
        · exact OriginalTwoTopScaledUniformLogGain.integrable_and_abs_normalizedIntegral_le_scaled_original_cases_log
            data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
            firstBond secondBond fixed_shape noEmpty schedule hC hd2 he tau thresholds.2.1
            upsilon hu boundary Cstar P hP B hB Pbound Psupport Pcases
      · subst slot
        have gain := OriginalTwoTopOScaledUniformLogGain.integrable_and_abs_normalizedIntegral_le_scaled_original_cases_log
          data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
          firstBond secondBond fixed_shape noEmpty schedule hF hd2 he tau thresholds.2.2.1
          upsilon hu boundary Cstar P hP B hB Pbound Psupport Pcases
        exact ⟨gain.1, gain.2.trans
          (OriginalThirtyThreeCommonThreshold.bounded_log_power_two_le_three
            d data.layers.bounds.ellHi (tau.1 : ℝ) he small upsilon Cstar B hB)⟩
    have signed := estimate Q hQ bounded support cases
    have absCases : data.layers.atomLayer F ≠ data.layers.atomLayer G ∨
        ∀ state, |Q state| ≠ 0 →
          (epsilon ^ (1 - upsilon) ≤
            max ‖(state.1 ((presentations F).topEdgeAtSlot 0)).1 -
                (state.1 ((presentations G).topEdgeAtSlot 1)).1‖
              ‖(state.1 ((presentations F).topEdgeAtSlot 0)).2 -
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
