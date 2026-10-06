module

public import Boltzmann.Estimates.Section14OrientedCutThirtyThreeNormalBound
public import Boltzmann.Molecule.Definition93OrientedOriginalTestNestedSource
public import Boltzmann.Molecule.Definition93OrientedAnchoredFixedSourceIndependence
public import Boltzmann.Molecule.Definition93OrientedActualFreeBottomDisintegration

/-!
# The actual oriented 33A retained-TOP source on the same bounded native kernel

Consume the existing full original-Q cut identity at EVERY supplied original
TOP restriction. Split only the genuine free F.bottom0 phase with coefficient
one. The fixed child is unchanged pointwise when the unused original F.bottom0
parameter is replaced by that very phase. The resulting source is the SAME
explicit native ALL-fixed kernel already carrying the normal and good bounds.

The kernel is chosen before the fixed tuple and test. Both C/C and C/O kinds,
all original phases, signed clocks, and zero/infinite lower values are retained.
This is the actual oriented two-atom EACH-TOP source consumer for (14.28)/P6.1;
it does not identify an external ancestor's arbitrary mixed-bottom fiber.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open RetainedFixedTopDisintegration RetainedFixedBottomDisintegration
open GeneralCutRawStateRecovery GeneralCutFreeFixedParameters OrientedActualFreeBottomDisintegration
open OrientedOriginalTestNestedSource OrientedAnchoredFixedSourceIndependence
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutOrderedCoordinates
open GeneralCutOutputScheduleAlignment TerminalCutSchedule
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem retained_top_source_of_actual_formula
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
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (K : Kernel (Definition73FixedPhaseConfiguration d data.incidence)
      (Definition73AllEdgeRealAssociatedVariables d data.incidence))
    (formula :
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
      ∀ Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
        Measurable Q → ∀ originalFixed,
        (∫⁻ state, Q state ∂K originalFixed) =
          ∫⁻ freeState,
            let parameters := generalCutOutputFixedParameters data wellFormed {F} d false
              (generalCutFixedPhaseFromFree data wellFormed {F} d originalFixed
                (definition73RestrictStarPhase d
                  (generalCutOutputData data wellFormed {F} true).incidence freeState.1))
            let fixedTop : FixedTopPhase d
                (generalCutOutputData data wellFormed {F} false).incidence :=
              fun edge => parameters ⟨edge.1.1, edge.2⟩
            ∫⁻ fixedState,
              Q (recoverOriginalCutPair data wellFormed {F} d (freeState, fixedState))
              ∂retainedFixedTopKernel fixedSchedule
                (generalCutOutputData_wellFormed data wellFormed {F} false).linePathWellFormed
                fixedPresentations epsilon fixedTop
            ∂retainedFixedBottomKernel freeSchedule freePresentations epsilon
              (fun _ => originalFixed firstFixed)) :
    ∀ originalFixed : Definition73FixedPhaseConfiguration d data.incidence,
        ∀ Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
          Measurable Q →
          let originalTop : FixedTopPhase d data.incidence :=
            fun edge => originalFixed ⟨edge.1.1, edge.2⟩
          let boundaryChart := OrientedOriginalFixedPairVolume.fixedPairChart
            data wellFormed F G presentations 1 fixed_shape d
          let secondFixed : Definition73FixedEdge data.incidence :=
            ⟨(presentations G).topEdgeAtSlot 1, (fixed_shape _).mpr (Or.inr rfl)⟩
          (∫⁻ state, Q state ∂retainedFixedTopKernel schedule
            wellFormed.linePathWellFormed presentations epsilon originalTop) =
            ∫⁻ bottom : PhasePoint d, ∫⁻ state, Q state
              ∂K (boundaryChart.symm (bottom, originalFixed secondFixed)) ∂volume := by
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
  let Free := (generalCutOutputData data wellFormed {F} true).incidence
  let Fixed := (generalCutOutputData data wellFormed {F} false).incidence
  let Boundary := Definition73FixedPhaseConfiguration d data.incidence
  let Input := Boundary × Definition73AllEdgeRealAssociatedVariables d Free
  let firstFixed : Definition73FixedEdge data.incidence :=
    ⟨(presentations F).bottomEdgeAtSlot 0, (fixed_shape _).mpr (Or.inl rfl)⟩
  let secondFixed : Definition73FixedEdge data.incidence :=
    ⟨(presentations G).topEdgeAtSlot 1, (fixed_shape _).mpr (Or.inr rfl)⟩
  let boundaryChart := OrientedOriginalFixedPairVolume.fixedPairChart
    data wellFormed F G presentations 1 fixed_shape d
  let fixedPath :=
    (generalCutOutputData_wellFormed data wellFormed {F} false).linePathWellFormed
  let parameters := fun input : Input =>
    generalCutOutputFixedParameters data wellFormed {F} d false
      (generalCutFixedPhaseFromFree data wellFormed {F} d input.1
        (definition73RestrictStarPhase d Free input.2.1))
  let outer := fun state : Definition73AllEdgeRealAssociatedVariables d Free =>
    (definition73RestrictStarPhase d Free state.1, state.2)
  have houter : Measurable outer :=
    ((measurable_definition73RestrictStarPhase d Free).comp measurable_fst).prodMk measurable_snd
  have hparameters : Measurable parameters :=
    (measurable_generalCutAnchoredFixedOutputParameters data wellFormed {F} d).comp
      (measurable_fst.prodMk (houter.comp measurable_snd))
  let top := fun (input : Input) (edge : FixedTopEdge Fixed) =>
    parameters input ⟨edge.1.1, edge.2⟩
  have htop : Measurable top := by
    apply measurable_pi_lambda
    intro edge
    have coordinate : Measurable
        (fun fixed : Definition73FixedPhaseConfiguration d Fixed =>
          fixed ⟨edge.1.1, edge.2⟩) := measurable_pi_apply _
    exact coordinate.comp hparameters
  let fixedKernel := retainedFixedTopKernel (d := d) fixedSchedule fixedPath
    fixedPresentations epsilon
  letI : IsSFiniteKernel fixedKernel := isSFiniteKernel_retainedFixedTopKernel
    fixedSchedule fixedPath fixedPresentations epsilon
  let fixedSource := fixedKernel.comap top htop
  letI : IsSFiniteKernel fixedSource := by dsimp only [fixedSource]; infer_instance
  intro originalFixed Q hQ
  let test := fun input : Input × Definition73AllEdgeRealAssociatedVariables d Fixed =>
    Q (recoverOriginalCutPair data wellFormed {F} d (input.1.2, input.2))
  have htest : Measurable test :=
    hQ.comp ((measurable_recoverOriginalCutPair data wellFormed {F} d).comp
      (measurable_fst.snd.prodMk measurable_snd))
  let profile := fun input : Input => ∫⁻ fixedState,
    Q (recoverOriginalCutPair data wellFormed {F} d (input.2, fixedState))
      ∂fixedSource input
  have hprofile : Measurable profile :=
    htest.lintegral_kernel_prod_right' (κ := fixedSource)
  have hsection : Measurable
      (fun freeState : Definition73AllEdgeRealAssociatedVariables d Free =>
        profile (originalFixed, freeState)) :=
    hprofile.comp (measurable_prodMk_left (x := originalFixed))
  have source := lintegral_retainedFixedTop_original_test_actual_nested_sources
    data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
    firstBond secondBond fixed_shape noEmpty schedule hd he originalFixed hQ
  have freeSource := lintegral_actualFreeJoint_eq_phase_retainedFixedBottom
    data wellFormed F G different presentations 1 fixed_shape freeSchedule epsilon hsection
  refine source.trans (freeSource.trans ?_)
  apply lintegral_congr
  intro bottom
  let assembled := boundaryChart.symm (bottom, originalFixed secondFixed)
  have reads : assembled firstFixed = bottom ∧
      assembled secondFixed = originalFixed secondFixed := by
    have pair := boundaryChart.apply_symm_apply (bottom, originalFixed secondFixed)
    change (assembled firstFixed, assembled secondFixed) =
      (bottom, originalFixed secondFixed) at pair
    exact ⟨congrArg Prod.fst pair, congrArg Prod.snd pair⟩
  have sameInner (freeState : Definition73AllEdgeRealAssociatedVariables d Free) :
      fixedSource (originalFixed, freeState) = fixedSource (assembled, freeState) :=
    retainedFixedTop_anchored_eq_of_original_top_agree data wellFormed F G different
      exhaustive presentations bond bondForm uniqueBond firstBond secondBond fixed_shape
      noEmpty schedule epsilon originalFixed assembled reads.2.symm freeState
  have native := formula Q hQ assembled
  change (∫⁻ state, Q state ∂K assembled) =
    ∫⁻ freeState, profile (assembled, freeState)
      ∂retainedFixedBottomKernel freeSchedule freePresentations epsilon
        (fun _ => assembled firstFixed) at native
  rw [reads.1] at native
  refine (lintegral_congr fun freeState => ?_).trans native.symm
  change (∫⁻ fixedState,
    Q (recoverOriginalCutPair data wellFormed {F} d (freeState, fixedState))
      ∂fixedSource (originalFixed, freeState)) =
    ∫⁻ fixedState,
      Q (recoverOriginalCutPair data wellFormed {F} d (freeState, fixedState))
        ∂fixedSource (assembled, freeState)
  rw [sameInner]

/-- The oriented actual 33A native kernel has its EACH original retained-TOP
source identity and the original normal/good bounds on that SAME kernel.
The F.bottom0 phase remains integrated with its genuine native volume. -/
theorem section14_oriented_cut_thirtyThree_retained_top_gain_source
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
    ∃ K : Kernel (Definition73FixedPhaseConfiguration d data.incidence)
        (Definition73AllEdgeRealAssociatedVariables d data.incidence),
      IsSFiniteKernel K ∧
      (∀ T : Definition73FixedPhaseConfiguration d data.incidence ×
          Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
        Measurable T →
        (∫⁻ state, T (definition73RestrictFixedPhase d data.incidence state.1, state)
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
          ∫⁻ originalFixed, ∫⁻ state, T (originalFixed, state) ∂K originalFixed ∂volume) ∧
      (∀ Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
        Measurable Q → ∀ originalFixed,
        (∫⁻ state, Q state ∂K originalFixed) =
          ∫⁻ freeState,
            let parameters := generalCutOutputFixedParameters data wellFormed {F} d false
              (generalCutFixedPhaseFromFree data wellFormed {F} d originalFixed
                (definition73RestrictStarPhase d
                  (generalCutOutputData data wellFormed {F} true).incidence freeState.1))
            let fixedTop : FixedTopPhase d
                (generalCutOutputData data wellFormed {F} false).incidence :=
              fun edge => parameters ⟨edge.1.1, edge.2⟩
            ∫⁻ fixedState,
              Q (recoverOriginalCutPair data wellFormed {F} d (freeState, fixedState))
              ∂retainedFixedTopKernel fixedSchedule
                (generalCutOutputData_wellFormed data wellFormed {F} false).linePathWellFormed
                fixedPresentations epsilon fixedTop
            ∂retainedFixedBottomKernel freeSchedule freePresentations epsilon
              (fun _ => originalFixed firstFixed)) ∧
      (∀ originalFixed : Definition73FixedPhaseConfiguration d data.incidence,
        ∀ Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
          Measurable Q →
          let originalTop : FixedTopPhase d data.incidence :=
            fun edge => originalFixed ⟨edge.1.1, edge.2⟩
          let boundaryChart := OrientedOriginalFixedPairVolume.fixedPairChart
            data wellFormed F G presentations 1 fixed_shape d
          let secondFixed : Definition73FixedEdge data.incidence :=
            ⟨(presentations G).topEdgeAtSlot 1, (fixed_shape _).mpr (Or.inr rfl)⟩
          (∫⁻ state, Q state ∂retainedFixedTopKernel schedule
            wellFormed.linePathWellFormed presentations epsilon originalTop) =
            ∫⁻ bottom : PhasePoint d, ∫⁻ state, Q state
              ∂K (boundaryChart.symm (bottom, originalFixed secondFixed)) ∂volume) ∧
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
              |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 2)
            Measurable output ∧ ∀ fixed, Integrable Q (K fixed) ∧ |output fixed| ≤ bound ∧
              definition73AssociatedEpsilonFactor d data.incidence epsilon *
                (∫⁻ state, ENNReal.ofReal |Q state| ∂K fixed).toReal ≤ bound := by
  intro wholePresentations freePresentations fixedPresentations freeSchedule fixedSchedule firstFixed
  obtain ⟨K, hK, joint, formula, normal, good⟩ :=
    section14_oriented_cut_thirtyThree_gain_and_normal_bound data wellFormed F G
      different exhaustive presentations bond bondForm uniqueBond firstBond secondBond
      fixed_shape noEmpty schedule hd2 he
  refine ⟨K, hK, joint, formula, ?_, normal, good⟩
  exact retained_top_source_of_actual_formula data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty
    schedule (by omega : 0 < d) he K formula

end

end Boltzmann.HardSphere
