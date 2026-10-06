module

public import Boltzmann.Molecule.Definition818ActualComponentRefinedCutTree
public import Boltzmann.Molecule.Definition818ActualComponentOrderedLeafIntegral
public import Boltzmann.Molecule.Definition818ActualCutTreeFinalComponentOrder

/-!
# Direct ordered evaluation of an actual cut tree

Translation of the induction on printed page 74 of
Proposition 8.18 and the ordering of Definition 8.16 / equation (8.7).
The evaluator is defined by successive integrals, not by integrating the
recursive cut-tree kernel. A leaf integrates ALL its actual complete
components in the leaf order of `terminalEquivFin`, with each component's
own normalization and inherited fixed tuple. At a cut the free subtree is
outermost and the fixed subtree is evaluated at the anchored boundary
of THAT SAME free output. The whole joint test is retained through the
actual inverse cut chart.

The proof identifies this directly defined recursion with the already
constructed component-refined kernel, by induction. Measurability of the
fixed-child continuation follows from that child's induction hypothesis
and kernel integration; it is not supplied as a new evaluator premise.

This is ordinary finite-profile integration. The final source-law
corollary remains all-C. There is no flattened independent product over
all tree terminals, no interchange of dependent child operators, and no
native singular/general C-O/physical-Q/Proposition 8.18 closure claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOrderedCutEvaluator

open Classical MeasureTheory ProbabilityTheory
open ActualProfileCutTree ActualComponentRefinedCutTree
open ActualComponentProfileDensity ActualComponentLeafKernel
open ActualComponentOrderedLeafIntegral ActualCutTreeFinalComponentOrder
open FixedProfileFluxKernel FiniteOrderedJointIntegral
open GeneralCutProfileKernelComposition GeneralCutFreeFixedParameters
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOutputVolume MoleculeData.GeneralCutOrderedCoordinates
open MoleculeData.GeneralCutAnchoredIntegral
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- Evaluate by actual component integrals at leaves and dependent ordered
child evaluation at cuts. Neither the recursive source kernel nor an
assumed cut law appears in this definition. -/
def orderedCutEvaluator {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (Q : Definition73RealAssociatedVariables d data.incidence → ℝ≥0∞) : ℝ≥0∞ :=
  match tree with
  | .leaf data wellFormed =>
      orderedLIntegral (terminalEquivFin (.leaf data wellFormed))
        (fun component =>
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d
            (componentRestrictionData data wellFormed {component}).incidence epsilon) •
              fixedProfileFluxKernel
                (componentPresentations data wellFormed presentations component) epsilon
                (componentProfiles data wellFormed profiles component)
                (fixedRestriction data wellFormed d originalFixed component))
        (fun inputs => Q ((ActualComponentProductCoordinates.associatedMeasurableEquiv
          data wellFormed d).symm inputs))
  | .cut selection free fixed =>
      let whole := generalCutOriginalBranchPresentationFamily wellFormed.linePathWellFormed
        wellFormed.parentAcyclic selection presentations
      let freePresentations :=
        generalCutOutputBranchPresentationFamily data wellFormed selection true whole
      let fixedPresentations :=
        generalCutOutputBranchPresentationFamily data wellFormed selection false whole
      let freeProfiles := fun atom => profiles
        (generalCutOutputAtomEquiv data wellFormed selection true atom).val
      let fixedProfiles := fun atom => profiles
        (generalCutOutputAtomEquiv data wellFormed selection false atom).val
      orderedCutEvaluator free d freePresentations epsilon freeProfiles
        (generalCutFreeFixedParameters data wellFormed selection d originalFixed)
        (fun outer =>
          orderedCutEvaluator fixed d fixedPresentations epsilon fixedProfiles
            (generalCutOutputFixedParameters data wellFormed selection d false
              (generalCutAnchoredParameters data wellFormed selection d originalFixed outer))
            (fun inner => Q ((generalCutOutputRealAssociatedMeasurableEquiv
              data wellFormed selection d).symm (outer, inner))))

/-- The direct ordered evaluator equals the independently assembled
component-refined law. The fixed-child induction hypothesis proves the
measurability needed to apply the free-child induction hypothesis. -/
theorem orderedCutEvaluator_eq_lintegral_componentRefinedKernel
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ) :
    ∀ (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
      {epsilon : ℝ} (positive : 0 < epsilon)
      (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
      (measurableProfiles : ∀ atom, Measurable (profiles atom))
      (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞)
      (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
      (Q : Definition73RealAssociatedVariables d data.incidence → ℝ≥0∞)
      (_measurableQ : Measurable Q),
      orderedCutEvaluator tree d presentations epsilon profiles originalFixed Q =
        ∫⁻ input, Q input ∂componentRefinedKernel tree d presentations positive profiles
          measurableProfiles finiteProfiles originalFixed := by
  induction tree with
  | leaf data wellFormed =>
      intro presentations epsilon positive profiles measurableProfiles finiteProfiles
        originalFixed Q measurableQ
      exact (lintegral_componentLeafKernel_eq_ordered data wellFormed d
        (terminalEquivFin (.leaf data wellFormed)) presentations positive profiles
        measurableProfiles finiteProfiles originalFixed Q measurableQ).symm
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      intro presentations epsilon positive profiles measurableProfiles finiteProfiles
        originalFixed Q measurableQ
      let whole := generalCutOriginalBranchPresentationFamily wellFormed.linePathWellFormed
        wellFormed.parentAcyclic selection presentations
      let freePresentations :=
        generalCutOutputBranchPresentationFamily data wellFormed selection true whole
      let fixedPresentations :=
        generalCutOutputBranchPresentationFamily data wellFormed selection false whole
      let freeProfiles := fun atom => profiles
        (generalCutOutputAtomEquiv data wellFormed selection true atom).val
      let fixedProfiles := fun atom => profiles
        (generalCutOutputAtomEquiv data wellFormed selection false atom).val
      let freeMeasurable : ∀ atom, Measurable (freeProfiles atom) :=
        fun atom => measurableProfiles _
      let fixedMeasurable : ∀ atom, Measurable (fixedProfiles atom) :=
        fun atom => measurableProfiles _
      let freeFinite : ∀ atom point, freeProfiles atom point ≠ ∞ :=
        fun atom point => finiteProfiles _ point
      let fixedFinite : ∀ atom point, fixedProfiles atom point ≠ ∞ :=
        fun atom point => finiteProfiles _ point
      let left := componentRefinedKernel free d freePresentations positive freeProfiles
        freeMeasurable freeFinite
      let right := componentRefinedKernel fixed d fixedPresentations positive fixedProfiles
        fixedMeasurable fixedFinite
      letI : IsSFiniteKernel left := isSFiniteKernel_componentRefinedKernel
        free d freePresentations positive freeProfiles freeMeasurable freeFinite
      letI : IsSFiniteKernel right := isSFiniteKernel_componentRefinedKernel
        fixed d fixedPresentations positive fixedProfiles fixedMeasurable fixedFinite
      let chart := generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d
      let parameters := generalCutAnchoredParameters data wellFormed selection d
      let dependent : Kernel
          (Definition73FixedPhaseConfiguration d data.incidence ×
            Definition73RealAssociatedVariables d
              (generalCutOutputData data wellFormed selection true).incidence)
          (Definition73RealAssociatedVariables d
            (generalCutOutputData data wellFormed selection false).incidence) :=
        right.comap
          (fun pair => generalCutOutputFixedParameters data wellFormed selection d false
            (parameters pair.1 pair.2))
          (measurable_generalCutAnchoredFixedOutputParameters data wellFormed selection d)
      let continuation := fun outer =>
        orderedCutEvaluator fixed d fixedPresentations epsilon fixedProfiles
          (generalCutOutputFixedParameters data wellFormed selection d false
            (parameters originalFixed outer))
          (fun inner => Q (chart.symm (outer, inner)))
      have continuation_eq : continuation = fun outer =>
          ∫⁻ inner, Q (chart.symm (outer, inner))
            ∂right (generalCutOutputFixedParameters data wellFormed selection d false
              (parameters originalFixed outer)) := by
        funext outer
        exact ihFixed fixedPresentations positive fixedProfiles fixedMeasurable fixedFinite
          (generalCutOutputFixedParameters data wellFormed selection d false
            (parameters originalFixed outer))
          (fun inner => Q (chart.symm (outer, inner)))
          ((measurableQ.comp chart.symm.measurable).comp measurable_prodMk_left)
      have continuation_measurable : Measurable continuation := by
        rw [continuation_eq]
        exact (measurableQ.comp chart.symm.measurable).lintegral_kernel_prod_right''
          (η := dependent) (a := originalFixed)
      change orderedCutEvaluator free d freePresentations epsilon freeProfiles
          (generalCutFreeFixedParameters data wellFormed selection d originalFixed)
          continuation =
        ∫⁻ input, Q input
          ∂composeGeneralCutKernels data wellFormed selection d left right originalFixed
      rw [ihFree freePresentations positive freeProfiles freeMeasurable freeFinite
        (generalCutFreeFixedParameters data wellFormed selection d originalFixed)
        continuation continuation_measurable]
      rw [lintegral_composeGeneralCutKernels data wellFormed selection d left right
        originalFixed measurableQ]
      exact congrArg (fun test => ∫⁻ outer, test outer
        ∂left (generalCutFreeFixedParameters data wellFormed selection d originalFixed))
        continuation_eq

/-- Measurable joint dependence on the original fixed tuple is derived
from the proved recursion, with no measurable-evaluator assumption. -/
theorem measurable_orderedCutEvaluator_joint
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (measurableProfiles : ∀ atom, Measurable (profiles atom))
    (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞)
    (Q : Definition73FixedPhaseConfiguration d data.incidence ×
      Definition73RealAssociatedVariables d data.incidence → ℝ≥0∞)
    (measurableQ : Measurable Q) :
    Measurable (fun originalFixed => orderedCutEvaluator tree d presentations epsilon profiles
      originalFixed (fun input => Q (originalFixed, input))) := by
  let law := componentRefinedKernel tree d presentations positive profiles
    measurableProfiles finiteProfiles
  letI : IsSFiniteKernel law := isSFiniteKernel_componentRefinedKernel tree d presentations
    positive profiles measurableProfiles finiteProfiles
  have equal : (fun originalFixed => orderedCutEvaluator tree d presentations epsilon profiles
      originalFixed (fun input => Q (originalFixed, input))) =
      fun originalFixed => ∫⁻ input, Q (originalFixed, input) ∂law originalFixed := by
    funext originalFixed
    exact orderedCutEvaluator_eq_lintegral_componentRefinedKernel tree d presentations positive
      profiles measurableProfiles finiteProfiles originalFixed _
      (measurableQ.comp measurable_prodMk_left)
  rw [equal]
  exact measurableQ.lintegral_kernel_prod_right'

/-- For all-C input the direct ordered recursion evaluates the original
profile integral with its original printed normalization and SAME joint Q.
This uses the proved source law, not a new source-equivalence premise. -/
theorem orderedCutEvaluator_eq_original
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ)
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (measurableProfiles : ∀ atom, Measurable (profiles atom))
    (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (Q : Definition73RealAssociatedVariables d data.incidence → ℝ≥0∞)
    (measurableQ : Measurable Q) :
    orderedCutEvaluator tree d presentations epsilon profiles originalFixed Q =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        ∫⁻ input, Q input ∂fixedProfileFluxKernel presentations epsilon profiles originalFixed := by
  rw [orderedCutEvaluator_eq_lintegral_componentRefinedKernel tree d presentations positive
    profiles measurableProfiles finiteProfiles originalFixed Q measurableQ]
  exact lintegral_componentRefinedKernel_eq_original tree d allC presentations positive
    profiles measurableProfiles finiteProfiles originalFixed Q

end

end Boltzmann.Molecule.ActualOrderedCutEvaluator
