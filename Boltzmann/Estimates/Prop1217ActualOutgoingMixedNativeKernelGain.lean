module

public import Boltzmann.Estimates.Prop1217ActualOutgoingMixedNativeJointKernel
public import Boltzmann.Estimates.Definition93OutgoingOMixedCBoundedEitherGain
public import Boltzmann.Estimates.Definition93OutgoingOMixedOBoundedEitherGain
public import Boltzmann.Estimates.Definition93OriginalThirtyThreeCommonThreshold

/-!
# Every-boundary outgoing mixed C/O gains for the same actual source kernel

The SAME actual-free/raw-G kernel has its full original joint law and
pointwise equality with the independent native slice. Transfer the genuine
slice L1 and signed estimates at EVERY fixed input; abs Q gives the finite
absolute lower-integral bound. Both C bond slots and the original O slot1
case share the unchanged common threshold and complete exponent p+3.

The O branch uses only the proved scalar p+2 to p+3 comparison, not an
identification of changed sources. Original fixed flags, all raw phases,
signed clocks, D and the literal paper alternatives remain unchanged.
General ancestor and recursive fixed-tail compatibility is still separate.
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
theorem q1217_actual_outgoing_mixed_native_kernel_gain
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
      (∀ T : Definition73FixedPhaseConfiguration d data.incidence ×
          Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
        Measurable T →
        (∫⁻ state, T (definition73RestrictFixedPhase d data.incidence state.1, state)
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
          ∫⁻ originalFixed, ∫⁻ state, T (originalFixed, state) ∂K originalFixed ∂volume) ∧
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
  refine ⟨K, hK, source, ?_⟩
  intro tau small upsilon hu Cstar Q hQ B hB bounded support cases output bound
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
