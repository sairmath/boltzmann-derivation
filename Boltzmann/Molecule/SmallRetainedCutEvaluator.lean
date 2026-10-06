module

public import Boltzmann.Molecule.SingletonNativeCutStep
public import Boltzmann.Molecule.SmallCutGeometry
public import Boltzmann.Molecule.Definition818ActualProfileCutTree

/-!
# A retained-source evaluator on the existing small actual cut tree

Leaves integrate their independently defined retained-top source. Each cut
recurses into BOTH literal actual children, FREE before FIXED, with canonical
original-rank schedules, ordered ports and the SAME current copied boundary.
The complete raw-state test is composed with actual cut recovery at each node.

For singleton-or-zero all-C/noEmpty/top-fixed data, induction identifies this
direct evaluator with the original retained source at EVERY fixed tuple.
Continuation measurability is derived from the fixed-child induction hypothesis
and its own s-finite retained kernel. No source or measurability premise is added.
This does not yet identify a whole-leaf law with the complete-component word.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.SmallRetainedCutEvaluator

open Classical MeasureTheory ProbabilityTheory
open ActualProfileCutTree SmallCutGeometry ActualEmptyCutCollapse
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open GeneralCutRawStateRecovery RetainedFixedTopDisintegration
open TerminalCutTopCoordinates TerminalCutSchedule GeneralCutOutputScheduleAlignment
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- Direct dependent evaluation on the existing actual CutTree. The three
geometric invariants descend through the actual output constructors. All-C
is needed for the source theorem, not for this independent definition. -/
def retainedSmallCutEvaluator
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ)
    (small : data.incidence.atomCount ≤ 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (fixedAreTop : ∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges →
      data.incidence.IsTopEnd edge)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (originalFixed : FixedTopPhase d data.incidence)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) : ℝ≥0∞ :=
  match tree with
  | .leaf _ _ =>
      ∫⁻ state, Q state ∂retainedFixedTopKernel schedule wf.linePathWellFormed
        presentations epsilon originalFixed
  | .cut selection free fixed =>
      let childSmall := fun side =>
        (output_atomCount_le data wf selection side).trans small
      let childNoEmpty := generalCutOutput_noEmpty data wf noEmpty selection
      let childTop := output_fixedEndsAreTop data wf small noEmpty fixedAreTop selection
      let childSchedule := fun side => generalCutOutputSchedule data wf selection side
        (originalRankWholeCutSchedule data wf selection schedule)
      let whole := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
        wf.parentAcyclic selection presentations
      let childPresentations := fun side =>
        generalCutOutputBranchPresentationFamily data wf selection side whole
      retainedSmallCutEvaluator free d (childSmall true) (childNoEmpty true) (childTop true)
        (childSchedule true) (childPresentations true) epsilon
        (outputFixedTopFromFreeState data wf selection true fixedAreTop originalFixed 0)
        (fun outer =>
          retainedSmallCutEvaluator fixed d
            (childSmall false) (childNoEmpty false) (childTop false)
            (childSchedule false) (childPresentations false) epsilon
            (outputFixedTopFromFreeState data wf selection false fixedAreTop originalFixed outer)
            (fun inner => Q (recoverOriginalCutPair data wf selection d (outer, inner))))

/-- BOTH-subtree induction at every current fixed tuple. The source at a leaf
is the independent retained law; the uniform actual cut law closes each node.
No subtree source identity or continuation measurability is assumed. -/
theorem evaluator_eq_retained
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ) :
    ∀ (small : data.incidence.atomCount ≤ 1)
      (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
      (fixedAreTop : ∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges →
        data.incidence.IsTopEnd edge)
      (schedule : data.incidence.Definition73AtomLinearization)
      (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
      (epsilon : ℝ)
      (_allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
      (originalFixed : FixedTopPhase d data.incidence)
      (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
      (_measurableQ : Measurable Q),
      retainedSmallCutEvaluator tree d small noEmpty fixedAreTop schedule presentations
        epsilon originalFixed Q =
        ∫⁻ state, Q state ∂retainedFixedTopKernel schedule wf.linePathWellFormed
          presentations epsilon originalFixed := by
  induction tree with
  | leaf data wf =>
      intro small noEmpty fixedAreTop schedule presentations epsilon allC originalFixed Q measurableQ
      rfl
  | @cut data wf selection free fixed ihFree ihFixed =>
      intro small noEmpty fixedAreTop schedule presentations epsilon allC originalFixed Q measurableQ
      let childSmall := fun side =>
        (output_atomCount_le data wf selection side).trans small
      let childNoEmpty := generalCutOutput_noEmpty data wf noEmpty selection
      let childTop := output_fixedEndsAreTop data wf small noEmpty fixedAreTop selection
      let childSchedule := fun side => generalCutOutputSchedule data wf selection side
        (originalRankWholeCutSchedule data wf selection schedule)
      let whole := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
        wf.parentAcyclic selection presentations
      let childPresentations := fun side =>
        generalCutOutputBranchPresentationFamily data wf selection side whole
      let childAllC := output_allC data wf allC selection
      let right := retainedFixedTopKernel (d := d) (childSchedule false)
        (generalCutOutputData_wellFormed data wf selection false).linePathWellFormed
        (childPresentations false) epsilon
      letI : IsSFiniteKernel right := isSFiniteKernel_retainedFixedTopKernel
        (childSchedule false)
        (generalCutOutputData_wellFormed data wf selection false).linePathWellFormed
        (childPresentations false) epsilon
      let fixedBoundary :=
        outputFixedTopFromFreeState data wf selection false fixedAreTop originalFixed
      have boundaryMeasurable : Measurable fixedBoundary :=
        measurable_outputFixedTopFromFreeState data wf selection false fixedAreTop originalFixed
      let dependent : Kernel
          (Definition73AllEdgeRealAssociatedVariables d
            (generalCutOutputData data wf selection true).incidence)
          (Definition73AllEdgeRealAssociatedVariables d
            (generalCutOutputData data wf selection false).incidence) :=
        right.comap fixedBoundary boundaryMeasurable
      letI : IsSFiniteKernel dependent := by
        dsimp only [dependent]
        infer_instance
      let continuation := fun outer =>
        retainedSmallCutEvaluator fixed d
          (childSmall false) (childNoEmpty false) (childTop false)
          (childSchedule false) (childPresentations false) epsilon (fixedBoundary outer)
          (fun inner => Q (recoverOriginalCutPair data wf selection d (outer, inner)))
      have continuation_eq : continuation = fun outer =>
          ∫⁻ inner, Q (recoverOriginalCutPair data wf selection d (outer, inner))
            ∂right (fixedBoundary outer) := by
        funext outer
        exact ihFixed (childSmall false) (childNoEmpty false) (childTop false)
          (childSchedule false) (childPresentations false) epsilon (childAllC false)
          (fixedBoundary outer)
          (fun inner => Q (recoverOriginalCutPair data wf selection d (outer, inner)))
          ((measurableQ.comp (measurable_recoverOriginalCutPair data wf selection d)).comp
            measurable_prodMk_left)
      have continuation_measurable : Measurable continuation := by
        rw [continuation_eq]
        exact (measurableQ.comp
          (measurable_recoverOriginalCutPair data wf selection d)).lintegral_kernel_prod_right'
            (κ := dependent)
      change retainedSmallCutEvaluator free d
          (childSmall true) (childNoEmpty true) (childTop true)
          (childSchedule true) (childPresentations true) epsilon
          (outputFixedTopFromFreeState data wf selection true fixedAreTop originalFixed 0)
          continuation = _
      rw [ihFree (childSmall true) (childNoEmpty true) (childTop true)
        (childSchedule true) (childPresentations true) epsilon (childAllC true)
        (outputFixedTopFromFreeState data wf selection true fixedAreTop originalFixed 0)
        continuation continuation_measurable]
      rw [continuation_eq]
      exact (SingletonNativeCutStep.lintegral_retained_eq_native_cut
        data wf noEmpty fixedAreTop schedule presentations allC small selection
        epsilon originalFixed measurableQ).symm

end

end Boltzmann.Molecule.SmallRetainedCutEvaluator
