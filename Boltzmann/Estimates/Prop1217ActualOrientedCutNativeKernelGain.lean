module

public import Boltzmann.Estimates.Prop1217ActualOrientedCutNativeJointKernel
public import Boltzmann.Estimates.OrientedActualOriginalBoundedEitherCaseLogGain
public import Boltzmann.Estimates.Definition93OriginalThirtyThreeCommonThreshold

/-!
# Every-boundary gains for the explicit actual oriented mixed-cut kernel

The SAME explicit free/fixed native kernel is chosen before all tests.
Actual inner Q integrability and actual outer absolute-test integrability
justify both conversions between lower and real integrals. The genuine
nested original estimate therefore gives complete kernel L1 and normalized
signed/absolute gains at EVERY fixed tuple, not just native-volume AE.
The full original joint-source law remains part of the same construction.

This treats the incoming oriented two-atom mixed-fixed geometry. It does
not assert arbitrary-tail ancestor composition or change original flags,
free anchoring, signed clocks, event alternatives or real log exponents.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open RetainedFixedTopDisintegration RetainedFixedBottomDisintegration
open GeneralCutRawStateRecovery
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutOrderedCoordinates
open GeneralCutOutputScheduleAlignment TerminalCutSchedule
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem integral_bound_from_actual_nested
    {A B Y : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Y]
    (mu : Measure A) (nu : A → Measure B) (target : Measure Y) (read : A × B → Y)
    (Q : Y → ℝ) (hQ : Measurable Q)
    (mass : (∫⁻ y, ENNReal.ofReal |Q y| ∂target) =
      ∫⁻ a, ∫⁻ b, ENNReal.ofReal |Q (read (a, b))| ∂nu a ∂mu)
    (inner : ∀ a, Integrable (fun b => Q (read (a, b))) (nu a))
    (outer : Integrable (fun a => ∫ b, |Q (read (a, b))| ∂nu a) mu)
    (E C : ℝ) (hE : 0 ≤ E)
    (bound : |E * ∫ a, ∫ b, |Q (read (a, b))| ∂nu a ∂mu| ≤ C) :
    Integrable Q target ∧ |E * ∫ y, Q y ∂target| ≤ C ∧
      E * (∫⁻ y, ENNReal.ofReal |Q y| ∂target).toReal ≤ C := by
  let profile := fun a => ∫ b, |Q (read (a, b))| ∂nu a
  have nonnegative (a : A) : 0 ≤ profile a := integral_nonneg (fun _ => abs_nonneg _)
  have innerConversion (a : A) : ENNReal.ofReal (profile a) =
      ∫⁻ b, ENNReal.ofReal |Q (read (a, b))| ∂nu a :=
    ofReal_integral_eq_lintegral_ofReal (inner a).abs (ae_of_all _ fun _ => abs_nonneg _)
  have conversion : ENNReal.ofReal (∫ a, profile a ∂mu) =
      ∫⁻ y, ENNReal.ofReal |Q y| ∂target := by
    rw [mass]
    exact (ofReal_integral_eq_lintegral_ofReal outer (ae_of_all _ nonnegative)).trans
      (lintegral_congr innerConversion)
  have finite : HasFiniteIntegral Q target := by
    rw [hasFiniteIntegral_iff_norm]
    simp only [Real.norm_eq_abs, ← conversion]
    exact ENNReal.ofReal_lt_top
  have normalized : E * (∫⁻ y, ENNReal.ofReal |Q y| ∂target).toReal ≤ C := by
    rw [← conversion, ENNReal.toReal_ofReal (integral_nonneg nonnegative)]
    exact (le_abs_self _).trans bound
  refine ⟨⟨hQ.aestronglyMeasurable, finite⟩, ?_, normalized⟩
  rw [abs_mul, abs_of_nonneg hE]
  refine (mul_le_mul_of_nonneg_left ?_ hE).trans normalized
  simpa only [Real.norm_eq_abs] using norm_integral_le_lintegral_norm (μ := target) Q

/-- The explicit actual oriented mixed-cut kernel has its full joint law
and normalized Borel-test gains at EVERY original ALL-fixed input. -/
theorem q1217_actual_oriented_cut_native_kernel_gain
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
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
              |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 2)
            Measurable output ∧ ∀ fixed, Integrable Q (K fixed) ∧ |output fixed| ≤ bound ∧
              definition73AssociatedEpsilonFactor d data.incidence epsilon *
                (∫⁻ state, ENNReal.ofReal |Q state| ∂K fixed).toReal ≤ bound := by
  let wholePresentations := generalCutOriginalBranchPresentationFamily
    wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
  let freePresentations := generalCutOutputBranchPresentationFamily
    data wellFormed {F} true wholePresentations
  let fixedPresentations := generalCutOutputBranchPresentationFamily
    data wellFormed {F} false wholePresentations
  let freeSchedule := generalCutOutputSchedule data wellFormed {F} true
    (originalRankWholeCutSchedule data wellFormed {F} schedule)
  let fixedSchedule := generalCutOutputSchedule data wellFormed {F} false
    (originalRankWholeCutSchedule data wellFormed {F} schedule)
  let firstFixed : Definition73FixedEdge data.incidence :=
    ⟨(presentations F).bottomEdgeAtSlot 0, (fixed_shape _).mpr (Or.inl rfl)⟩
  obtain ⟨K, hK, source, formula⟩ := q1217_actual_oriented_cut_native_joint_kernel
    data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
    firstBond secondBond fixed_shape noEmpty schedule (by omega : 0 < d) he
  letI : IsSFiniteKernel K := hK
  refine ⟨K, hK, source, ?_⟩
  intro tau small upsilon hu Cstar Q hQ B hB bounded support cases output bound
  refine ⟨measurable_const.mul hQ.stronglyMeasurable.integral_kernel.measurable, ?_⟩
  intro originalFixed
  let Free := (generalCutOutputData data wellFormed {F} true).incidence
  let Fixed := (generalCutOutputData data wellFormed {F} false).incidence
  let freeSource := retainedFixedBottomKernel (d := d) freeSchedule freePresentations epsilon
    (fun _ => originalFixed firstFixed)
  let fixedSource := fun freeState : Definition73AllEdgeRealAssociatedVariables d Free =>
    let parameters := generalCutOutputFixedParameters data wellFormed {F} d false
      (generalCutFixedPhaseFromFree data wellFormed {F} d originalFixed
        (definition73RestrictStarPhase d Free freeState.1))
    let fixedTop : FixedTopPhase d Fixed := fun edge => parameters ⟨edge.1.1, edge.2⟩
    retainedFixedTopKernel fixedSchedule
      (generalCutOutputData_wellFormed data wellFormed {F} false).linePathWellFormed
      fixedPresentations epsilon fixedTop
  let read := recoverOriginalCutPair data wellFormed {F} d
  have smallO := (OriginalThirtyThreeCommonThreshold.bounds_of_le_commonThreshold
    d data.layers.bounds.ellHi (tau.1 : ℝ) he small).1
  have absBound (state) : |(|Q state|)| ≤ B := by simpa only [abs_abs] using bounded state
  have absSupport := fun state (nonzero : |Q state| ≠ 0) =>
    support state (abs_ne_zero.mp nonzero)
  have absCases : data.layers.atomLayer F ≠ data.layers.atomLayer G ∨
      ∀ state, |Q state| ≠ 0 →
        (epsilon ^ (1 - upsilon) ≤
          max ‖(state.1 ((presentations F).bottomEdgeAtSlot 0)).1 -
              (state.1 ((presentations G).topEdgeAtSlot 1)).1‖
            ‖(state.1 ((presentations F).bottomEdgeAtSlot 0)).2 -
              (state.1 ((presentations G).topEdgeAtSlot 1)).2‖ ∨
          epsilon ^ upsilon ≤ |state.2 F - state.2 G|) :=
    cases.imp_right fun event state nonzero => event state (abs_ne_zero.mp nonzero)
  have outer :=
    OrientedActualOriginalBoundedEitherCaseLogGain.integrable_and_abs_normalizedIntegral_le_original_bounded_either_case_log
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule hd2 he tau smallO upsilon hu
      originalFixed Cstar (fun state => |Q state|) hQ.abs B hB absBound absSupport absCases
  have inner (freeState : Definition73AllEdgeRealAssociatedVariables d Free) :
      Integrable (fun fixedState => Q (read (freeState, fixedState))) (fixedSource freeState) :=
    (OrientedActualFixedSignedProfile.integrable_and_abs_integral_actual_fixed_output_original_test_le
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape schedule epsilon originalFixed freeState Q hQ B bounded).1
  exact integral_bound_from_actual_nested freeSource fixedSource (K originalFixed) read Q hQ
    (formula _ hQ.abs.ennreal_ofReal originalFixed) inner outer.1
    (definition73AssociatedEpsilonFactor d data.incidence epsilon) bound
    (by unfold definition73AssociatedEpsilonFactor; positivity) outer.2

end

end Boltzmann.HardSphere
