module

public import Boltzmann.Molecule.Definition814GeneralCutRawStateRecovery
public import Boltzmann.Molecule.Definition812GeneralCutFreeFixedParameters
public import Boltzmann.Molecule.Definition73RetainedFixedTopDisintegration
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Joint measurability of the actual signed original-test integral

Locked arXiv:2408.07818v3, Definition 8.12
and Proposition 9.3(1), printed pages 71--79.

The actual dependent G retained-TOP integral of the SAME recovered original
real Q is jointly measurable in the original ALL-fixed tuple and actual
free raw state. This is the Bochner counterpart needed by the existing
real gain consumers. The literal anchor, fixed TOP restriction, complete
raw recovery and signed clocks are unchanged. The proof constructs the
actual s-finite pulled-back kernel and uses joint strong measurability.

No fiber integrability, source law, alignment or AE premise is assumed.
Measurability of the total Bochner integral does not by itself prove L1:
its genuine integrability and coefficient-one bound remain separate.
No physical mixed-fixed fiber identity or weak-contact indicator is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.GeneralCutActualFixedSignedIntegralMeasurable

open Classical MeasureTheory ProbabilityTheory
open GeneralCutRawStateRecovery GeneralCutFreeFixedParameters RetainedFixedTopDisintegration
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutOrderedCoordinates
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- Joint measurability is derived for the actual anchored retained-TOP
kernel and SAME original test, including arbitrary original fixed tuples.
No measurability of the integrated function is supplied as an assumption. -/
theorem measurable_integral_actual_fixed_output_original_test
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (selection : Finset data.incidence.Atom)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (fixedSchedule : (generalCutOutputData data wellFormed selection false).incidence.Definition73AtomLinearization)
    (epsilon : ℝ)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ}
    (hQ : Measurable Q) :
    let wholePresentations := generalCutOriginalBranchPresentationFamily
      wellFormed.linePathWellFormed wellFormed.parentAcyclic selection presentations
    let fixedPresentations := generalCutOutputBranchPresentationFamily
      data wellFormed selection false wholePresentations
    Measurable (fun input : Definition73FixedPhaseConfiguration d data.incidence ×
        Definition73AllEdgeRealAssociatedVariables d
          (generalCutOutputData data wellFormed selection true).incidence =>
      let parameters := generalCutOutputFixedParameters data wellFormed selection d false
        (generalCutFixedPhaseFromFree data wellFormed selection d input.1
          (definition73RestrictStarPhase d
            (generalCutOutputData data wellFormed selection true).incidence input.2.1))
      let fixedTop : FixedTopPhase d
          (generalCutOutputData data wellFormed selection false).incidence :=
        fun edge => parameters ⟨edge.1.1, edge.2⟩
      ∫ fixedState,
        Q (recoverOriginalCutPair data wellFormed selection d (input.2, fixedState))
        ∂retainedFixedTopKernel fixedSchedule
          (generalCutOutputData_wellFormed data wellFormed selection false).linePathWellFormed
          fixedPresentations epsilon fixedTop) := by
  let Free := (generalCutOutputData data wellFormed selection true).incidence
  let Fixed := (generalCutOutputData data wellFormed selection false).incidence
  let Input := Definition73FixedPhaseConfiguration d data.incidence ×
    Definition73AllEdgeRealAssociatedVariables d Free
  let wholePresentations := generalCutOriginalBranchPresentationFamily
    wellFormed.linePathWellFormed wellFormed.parentAcyclic selection presentations
  let fixedPresentations := generalCutOutputBranchPresentationFamily
    data wellFormed selection false wholePresentations
  let fixedPath :=
    (generalCutOutputData_wellFormed data wellFormed selection false).linePathWellFormed
  let outer := fun state : Definition73AllEdgeRealAssociatedVariables d Free =>
    (definition73RestrictStarPhase d Free state.1, state.2)
  have outerMeasurable : Measurable outer :=
    ((measurable_definition73RestrictStarPhase d Free).comp measurable_fst).prodMk
      measurable_snd
  let parameters := fun input : Input =>
    generalCutOutputFixedParameters data wellFormed selection d false
      (generalCutFixedPhaseFromFree data wellFormed selection d input.1
        (definition73RestrictStarPhase d Free input.2.1))
  have parametersMeasurable : Measurable parameters :=
    (measurable_generalCutAnchoredFixedOutputParameters data wellFormed selection d).comp
      (measurable_fst.prodMk (outerMeasurable.comp measurable_snd))
  let top := fun (input : Input) (edge : FixedTopEdge Fixed) =>
    parameters input ⟨edge.1.1, edge.2⟩
  have topMeasurable : Measurable top := by
    apply measurable_pi_lambda
    intro edge
    have coordinate : Measurable
        (fun fixed : Definition73FixedPhaseConfiguration d Fixed =>
          fixed ⟨edge.1.1, edge.2⟩) := measurable_pi_apply _
    exact coordinate.comp parametersMeasurable
  let actualKernel := retainedFixedTopKernel (d := d) fixedSchedule fixedPath
    fixedPresentations epsilon
  letI : IsSFiniteKernel actualKernel :=
    isSFiniteKernel_retainedFixedTopKernel fixedSchedule fixedPath fixedPresentations epsilon
  let conditional := actualKernel.comap top topMeasurable
  letI : IsSFiniteKernel conditional := by
    dsimp only [conditional]
    infer_instance
  have testMeasurable : Measurable
      (fun input : Input × Definition73AllEdgeRealAssociatedVariables d Fixed =>
        Q (recoverOriginalCutPair data wellFormed selection d (input.1.2, input.2))) :=
    hQ.comp ((measurable_recoverOriginalCutPair data wellFormed selection d).comp
      (measurable_fst.snd.prodMk measurable_snd))
  exact (testMeasurable.stronglyMeasurable.integral_kernel_prod_right'
    (κ := conditional)).measurable

end

end Boltzmann.Molecule.GeneralCutActualFixedSignedIntegralMeasurable
