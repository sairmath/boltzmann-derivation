module

public import Boltzmann.Estimates.Prop1217ActualIncomingMixedNativeJointKernel
public import Boltzmann.Estimates.IncomingOMixedScaledUniformLogGain
public import Boltzmann.Estimates.Definition93OriginalThirtyThreeCommonThreshold

/-!
# Pointwise gains for the explicit opposite mixed C/O native kernel

The source kernel is chosen before the threshold, exponent and test. Its
EVERY-input equality with the original native free-phase/backward source
transfers genuine L1 and the normalized signed estimate for either bond
slot. Applying the same estimate to abs Q gives the finite absolute lower
integral bound. The arbitrary original boundary/state joint law is retained.

All original fixed flags, phases, signed clocks, D support and complete
logarithmic exponent remain literal. No ambient-AE restriction to another
boundary distribution or arbitrary recursive-tail source law is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- The actual incoming mixed C/O kernel has the full original joint law
and true L1, signed and absolute gains at every original fixed tuple. -/
theorem q1217_actual_incoming_mixed_native_kernel_gain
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
  refine ⟨K, hK, source, ?_⟩
  intro tau small upsilon hu Cstar Q hQ B hB bounded support cases output bound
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
