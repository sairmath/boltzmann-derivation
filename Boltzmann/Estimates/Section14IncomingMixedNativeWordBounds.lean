module

public import Boltzmann.Estimates.Section14IncomingMixedOriginalNativeWord
public import Boltzmann.Estimates.Section14MixedThirtyThreeNormalBound

/-!
# SAME-Q normal and good bounds on the genuine incoming native cut word

Transport the already proved original-source bounds through its exact
EVERY-fixed identity with the actual free/fixed word. The tail kernel is
chosen before all tests, supplied original parameters and free states.
The original incoming C/O geometry, threshold, layer domain and logarithmic
loss remain unchanged. Consumer: mixed33A factors in14.28/P6.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open RetainedFixedTopDisintegration RegularJointBackwardAssembly IncomingOMixedTopChart
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutAnchorFree
open MoleculeData.GeneralCutOrderedCoordinates
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open GeneralCutOutputKernelComposition GeneralCutOutputScheduleAlignment TerminalCutSchedule
open GeneralCutRawStateRecovery
open scoped ENNReal ProbabilityTheory
noncomputable section
attribute [local instance 2000] Fintype.ofFinite

/-- The SAME original real test has normal and good absolute-integral
bounds on the true actual-free/fixed-tail word at EACH original input. -/
theorem section14_incoming_mixed_native_word_normal_and_good
    {d : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge, data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (p F).bottomEdgeAtSlot slot = bond)
    (secondBond : (p G).topEdgeAtSlot 0 = bond)
    (fixedShape : ∀ edge, edge ∈ data.incidence.fixedEndEdges ↔
      edge = (p F).topEdgeAtSlot 0 ∨ edge = (p G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (kind : data.incidence.atomKind G = .O)
    (firstKind : data.incidence.atomKind F = .C)
    (dimension : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) :
    let free := (generalCutOutputData data wf {F} true).incidence
    let fixed := (generalCutOutputData data wf {F} false).incidence
    let wholeP := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic {F} p
    let freeP := generalCutOutputBranchPresentationFamily data wf {F} true wholeP
    let fixedP := generalCutOutputBranchPresentationFamily data wf {F} false wholeP
    let wholeSchedule := originalRankWholeCutSchedule data wf {F} schedule
    let freeSchedule := generalCutOutputSchedule data wf {F} true wholeSchedule
    let fixedSchedule := generalCutOutputSchedule data wf {F} false wholeSchedule
    let chart := IncomingOMixedFixedPairVolume.fixedPairChart data wf F G p fixedShape d
    let copied := fun originalFixed
      (freeState : Definition73AllEdgeRealAssociatedVariables d free) =>
      generalCutOutputFixedParameters data wf {F} d false
        (generalCutFixedPhaseFromFree data wf {F} d originalFixed
          (definition73RestrictStarPhase d free freeState.1))
    ∃ K : Kernel (Definition73FixedPhaseConfiguration d fixed)
        (Definition73AllEdgeRealAssociatedVariables d fixed),
      IsSFiniteKernel K ∧
      (∀ T : Definition73FixedPhaseConfiguration d fixed ×
          Definition73AllEdgeRealAssociatedVariables d fixed → ℝ≥0∞,
        Measurable T →
        (∫⁻ state, T (definition73RestrictFixedPhase d fixed state.1, state)
          ∂fixedSchedule.definition73ScheduledRegularJointMeasure fixedP epsilon) =
          ∫⁻ boundary, ∫⁻ state, T (boundary, state) ∂K boundary ∂volume) ∧
      (∀ (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
        (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞), Measurable Q →
        (∫⁻ state, Q state
          ∂(volume : Measure (PhasePoint d)).bind (fun second =>
            backwardRegularStateKernel schedule wf.linePathWellFormed p epsilon
              ((originalTopTripleChart data wf F G different exhaustive p
                bond bondForm uniqueBond secondBond noEmpty d).symm
                ((chart originalFixed).1, (second, (chart originalFixed).2))))) =
        ∫⁻ freeState, ∫⁻ fixedState,
          Q (recoverOriginalCutPair data wf {F} d (freeState, fixedState))
          ∂K (copied originalFixed freeState)
          ∂retainedFixedTopKernel freeSchedule
            (generalCutOutputData_wellFormed data wf {F} true).linePathWellFormed freeP epsilon
            (fun _ => (chart originalFixed).1)) ∧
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
          ∀ originalFixed, ENNReal.ofReal factor *
            (∫⁻ freeState, ∫⁻ fixedState,
              ENNReal.ofReal |Q (recoverOriginalCutPair data wf {F} d (freeState, fixedState))|
              ∂K (copied originalFixed freeState)
              ∂retainedFixedTopKernel freeSchedule
                (generalCutOutputData_wellFormed data wf {F} true).linePathWellFormed freeP epsilon
                (fun _ => (chart originalFixed).1)) ≤ coefficient) ∧
      ∀ (tau : PositiveLayerWidth),
        epsilon ≤ OriginalThirtyThreeCommonThreshold.commonThreshold
          d data.layers.bounds.ellHi (tau.1 : ℝ) →
        ∀ (upsilon : ℝ), (0 < upsilon ∧ upsilon < 1 / 3) →
          ∀ (Cstar : ℝ) (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ),
            Measurable Q → ∀ (B : ℝ), 0 ≤ B → (∀ state, |Q state| ≤ B) →
            (∀ state, Q state ≠ 0 →
              (∀ edge, ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
                state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau) →
            (data.layers.atomLayer F ≠ data.layers.atomLayer G ∨
              ∀ state, Q state ≠ 0 →
                (epsilon ^ (1 - upsilon) ≤
                  max ‖(state.1 ((p F).topEdgeAtSlot 0)).1 -
                      (state.1 ((p G).bottomEdgeAtSlot 1)).1‖
                    ‖(state.1 ((p F).topEdgeAtSlot 0)).2 -
                      (state.1 ((p G).bottomEdgeAtSlot 1)).2‖ ∨
                  epsilon ^ upsilon ≤ |state.2 F - state.2 G|)) →
            let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
            let bound := B * epsilon ^ upsilon *
              |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3)
            ∀ originalFixed, ENNReal.ofReal factor *
              (∫⁻ freeState, ∫⁻ fixedState,
                ENNReal.ofReal |Q (recoverOriginalCutPair data wf {F} d (freeState, fixedState))|
                ∂K (copied originalFixed freeState)
                ∂retainedFixedTopKernel freeSchedule
                (generalCutOutputData_wellFormed data wf {F} true).linePathWellFormed freeP epsilon
                  (fun _ => (chart originalFixed).1)) ≤ ENNReal.ofReal bound := by
  intro free fixed wholeP freeP fixedP wholeSchedule freeSchedule fixedSchedule chart copied
  obtain ⟨K, finite, tailSource, word⟩ := section14_incoming_mixed_original_native_word
    data wf F G different exhaustive p slot bond bondForm uniqueBond firstBond secondBond
    fixedShape noEmpty schedule kind epsilon
  obtain ⟨parent, _parentFinite, fiber, _parentSource, normal, good⟩ :=
    section14_incoming_mixed_thirtyThree_gain_and_normal_bound data wf F G different exhaustive
      p slot bond bondForm uniqueBond firstBond secondBond fixedShape noEmpty schedule firstKind
      kind dimension positive
  have same (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
      (hQ : Measurable Q) (originalFixed : Definition73FixedPhaseConfiguration d data.incidence) :
      (∫⁻ freeState, ∫⁻ fixedState,
        ENNReal.ofReal |Q (recoverOriginalCutPair data wf {F} d (freeState, fixedState))|
        ∂K (copied originalFixed freeState)
        ∂retainedFixedTopKernel freeSchedule
          (generalCutOutputData_wellFormed data wf {F} true).linePathWellFormed freeP epsilon
          (fun _ => (chart originalFixed).1)) =
        ∫⁻ state, ENNReal.ofReal |Q state| ∂parent originalFixed :=
    (word originalFixed (fun state => ENNReal.ofReal |Q state|) hQ.abs.ennreal_ofReal).symm.trans
      (congrArg (fun measure : Measure (Definition73AllEdgeRealAssociatedVariables d data.incidence) =>
        ∫⁻ state, ENNReal.ofReal |Q state| ∂measure) (fiber originalFixed).symm)
  refine ⟨K, finite, tailSource, word, ?_, ?_⟩
  · intro tau Q hQ B R hR bounded support factor coefficient originalFixed
    calc
      _ = ENNReal.ofReal factor * (∫⁻ state, ENNReal.ofReal |Q state| ∂parent originalFixed) :=
        congrArg (fun integral => ENNReal.ofReal factor * integral) (same Q hQ originalFixed)
      _ ≤ coefficient := (normal tau Q hQ B R hR bounded support originalFixed).2.1
  · intro tau small upsilon hu Cstar Q hQ B hB bounded support cases factor bound originalFixed
    rw [same Q hQ originalFixed]
    have estimate := (good tau small upsilon hu Cstar Q hQ B hB bounded support cases).2 originalFixed
    have finiteMass : (∫⁻ state, ENNReal.ofReal |Q state| ∂parent originalFixed) ≠ ⊤ :=
      ((hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun state => abs_nonneg (Q state))).mp
        estimate.1.abs.hasFiniteIntegral).ne
    have boundENN := ENNReal.ofReal_le_ofReal estimate.2.2
    rw [ENNReal.ofReal_mul (show 0 ≤ definition73AssociatedEpsilonFactor d data.incidence epsilon
        from (zpow_pos positive _).le), ENNReal.ofReal_toReal finiteMass] at boundENN
    exact boundENN

end
end Boltzmann.HardSphere
