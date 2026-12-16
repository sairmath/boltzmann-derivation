module

public import Boltzmann.Molecule.Definition93OrientedActualNestedCutSource
public import Boltzmann.Molecule.Definition814GeneralCutRawStateRecovery

/-!
# The unchanged original test in the actual nested cut sources

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79, the literal oriented j=2 source step toward (9.26).

An arbitrary measurable test of the COMPLETE original raw state is
transported through the existing measurable recovery from both actual
cut outputs. Its pointwise left inverse, including every original phase
and signed clock, removes the output-pair-test restriction without any
support or source-law premise. The nested measures remain the actual F
scheduled source and the actual G retained-TOP source at its existing
anchored tuple, dependent on the SAME free state and original fixed tuple.

The original measure conditions only the TOP restriction of that tuple;
both F bottom phases are still integrated. No every-mixed-fixed-fiber
identity, normalization, independent-boundary sampling or full (9.26)
claim is made. The explicit no-empty geometry is unchanged from the
oriented source theorem, not weakened or inferred from a test restriction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedOriginalTestNestedSource

open Classical MeasureTheory
open RetainedFixedTopDisintegration OrientedActualNestedCutSource GeneralCutRawStateRecovery
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutOrderedCoordinates
open GeneralCutOutputKernelComposition GeneralCutOutputScheduleAlignment TerminalCutSchedule
open scoped ENNReal

noncomputable section

/-- The SAME arbitrary original raw-state test against the original
retained-TOP source equals its reconstructed test against the two actual
dependent output sources. No factorization of the original test is used. -/
theorem lintegral_retainedFixedTop_original_test_actual_nested_sources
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
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    let hp := wellFormed.linePathWellFormed
    let wholePresentations := generalCutOriginalBranchPresentationFamily hp
      wellFormed.parentAcyclic {F} presentations
    let freePresentations := generalCutOutputBranchPresentationFamily
      data wellFormed {F} true wholePresentations
    let fixedPresentations := generalCutOutputBranchPresentationFamily
      data wellFormed {F} false wholePresentations
    let freeSchedule := generalCutOutputSchedule data wellFormed {F} true
      (originalRankWholeCutSchedule data wellFormed {F} schedule)
    let fixedSchedule := generalCutOutputSchedule data wellFormed {F} false
      (originalRankWholeCutSchedule data wellFormed {F} schedule)
    let originalTop : FixedTopPhase d data.incidence :=
      fun edge => originalFixed ⟨edge.1.1, edge.2⟩
    (∫⁻ state, Q state
      ∂retainedFixedTopKernel schedule hp presentations epsilon originalTop) =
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
        ∂freeSchedule.definition73ScheduledRegularJointMeasure freePresentations epsilon := by
  let originalTop : FixedTopPhase d data.incidence :=
    fun edge => originalFixed ⟨edge.1.1, edge.2⟩
  let P : (Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wellFormed {F} true).incidence) ×
      (Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wellFormed {F} false).incidence) → ℝ≥0∞ :=
    fun pair => Q (recoverOriginalCutPair data wellFormed {F} d pair)
  have hP : Measurable P :=
    hQ.comp (measurable_recoverOriginalCutPair data wellFormed {F} d)
  have source := lintegral_retainedFixedTop_actual_nested_cut_sources data wellFormed
    F G different exhaustive presentations bond bondForm uniqueBond firstBond secondBond
    fixed_shape noEmpty schedule hd he originalFixed hP
  have recovered :
      (∫⁻ state, P (generalCutJointOutputState data wellFormed {F}
        (generalCutOriginalState wellFormed.linePathWellFormed
          wellFormed.parentAcyclic {F} state))
        ∂retainedFixedTopKernel schedule wellFormed.linePathWellFormed
          presentations epsilon originalTop) =
      ∫⁻ state, Q state
        ∂retainedFixedTopKernel schedule wellFormed.linePathWellFormed
          presentations epsilon originalTop := by
    apply lintegral_congr
    intro state
    exact congrArg Q (recoverOriginalCutPair_read data wellFormed {F} d state)
  exact recovered.symm.trans source

end

end Boltzmann.Molecule.OrientedOriginalTestNestedSource
