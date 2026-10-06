module

public import Boltzmann.Molecule.Definition818ActualComponentLeafKernel
public import Boltzmann.Molecule.Definition818NormalizedActualProfileCutTree

/-!
# Actual cut-tree leaves refined into all their complete components

Translation of Definition 8.16 and the induction in
Proposition 8.18, printed page 74, at ordinary finite profile scale.
The existing actual CutTree is reused. Each leaf is evaluated using the
independently normalized actual component laws from Definition818ActualComponentLeafKernel; internal nodes
keep the very same free-before-fixed composition and copied-boundary map.

Thus the fixed input at a leaf may depend on earlier free outputs. It is
not replaced by an independent tuple. Isolated empty-edge components stay
inside the actual leaf component product. The structural refinement
identity does not need all-C data; that hypothesis is used only to identify
the complete cut algorithm with the original source profile measure.

This does not claim native singular composition, general C/O source
identity, leafwise convergence, physical Q limits or Proposition 8.18.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualComponentRefinedCutTree

open Classical MeasureTheory ProbabilityTheory
open ActualProfileCutTree NormalizedActualProfileCutTree
open ActualComponentLeafKernel FixedProfileFluxKernel ActualCutKernelScaling
open GeneralCutProfileKernelComposition
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open scoped ENNReal

noncomputable section

/-- The SAME actual cut recursion, with only the leaf law refined into
its actual complete-component product. No root source law is inserted. -/
def componentRefinedKernel {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (measurableProfiles : ∀ atom, Measurable (profiles atom))
    (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞) :
    Kernel (Definition73FixedPhaseConfiguration d data.incidence)
      (Definition73RealAssociatedVariables d data.incidence) :=
  match tree with
  | .leaf data wellFormed =>
      componentLeafKernel data wellFormed d presentations positive profiles
        measurableProfiles finiteProfiles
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
      composeGeneralCutKernels data wellFormed selection d
        (componentRefinedKernel free d freePresentations positive freeProfiles
          (fun atom => measurableProfiles
            (generalCutOutputAtomEquiv data wellFormed selection true atom).val)
          (fun atom point => finiteProfiles
            (generalCutOutputAtomEquiv data wellFormed selection true atom).val point))
        (componentRefinedKernel fixed d fixedPresentations positive fixedProfiles
          (fun atom => measurableProfiles
            (generalCutOutputAtomEquiv data wellFormed selection false atom).val)
          (fun atom point => finiteProfiles
            (generalCutOutputAtomEquiv data wellFormed selection false atom).val point))

/-- Component refinement is proved at EVERY actual leaf. The cut step
retains the production dependent composition, so copied fixed parameters
and all couplings in a joint test remain exactly where they were. -/
theorem componentRefinedKernel_eq_normalized
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ) :
    ∀ (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
      {epsilon : ℝ} (positive : 0 < epsilon)
      (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
      (measurableProfiles : ∀ atom, Measurable (profiles atom))
      (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞),
      componentRefinedKernel tree d presentations positive profiles
          measurableProfiles finiteProfiles =
        normalizedProfileKernel tree d presentations epsilon profiles finiteProfiles := by
  induction tree with
  | leaf data wellFormed =>
      intro presentations epsilon positive profiles measurableProfiles finiteProfiles
      exact componentLeafKernel_eq data wellFormed d presentations positive profiles
        measurableProfiles finiteProfiles
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      intro presentations epsilon positive profiles measurableProfiles finiteProfiles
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
      change composeGeneralCutKernels data wellFormed selection d
          (componentRefinedKernel free d freePresentations positive freeProfiles
            freeMeasurable freeFinite)
          (componentRefinedKernel fixed d fixedPresentations positive fixedProfiles
            fixedMeasurable fixedFinite) =
        composeGeneralCutKernels data wellFormed selection d
          (normalizedProfileKernel free d freePresentations epsilon freeProfiles freeFinite)
          (normalizedProfileKernel fixed d fixedPresentations epsilon fixedProfiles fixedFinite)
      rw [ihFree freePresentations positive freeProfiles freeMeasurable freeFinite,
        ihFixed fixedPresentations positive fixedProfiles fixedMeasurable fixedFinite]

/-- The refined actual tree remains s-finite by its proved equality with
the already constructed independently normalized tree. -/
theorem isSFiniteKernel_componentRefinedKernel
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (measurableProfiles : ∀ atom, Measurable (profiles atom))
    (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞) :
    IsSFiniteKernel (componentRefinedKernel tree d presentations positive profiles
      measurableProfiles finiteProfiles) := by
  rw [componentRefinedKernel_eq_normalized tree d presentations positive profiles
    measurableProfiles finiteProfiles]
  exact isSFiniteKernel_normalizedProfileKernel tree d presentations epsilon profiles finiteProfiles

/-- For all-C input, the actual algorithm refined at every leaf is the
original profile law with the original printed factor. No component
connectedness, source equality or output-fullness premise is added. -/
theorem componentRefinedKernel_eq_original
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ)
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (measurableProfiles : ∀ atom, Measurable (profiles atom))
    (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞) :
    letI := isSFiniteKernel_fixedProfileFluxKernel presentations epsilon profiles finiteProfiles
    componentRefinedKernel tree d presentations positive profiles
        measurableProfiles finiteProfiles =
      scaledKernel (ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon))
        (fixedProfileFluxKernel presentations epsilon profiles) := by
  exact (componentRefinedKernel_eq_normalized tree d presentations positive profiles
    measurableProfiles finiteProfiles).trans
      (normalizedProfileKernel_eq tree d allC presentations epsilon profiles
        measurableProfiles finiteProfiles positive)

/-- The whole SAME joint nonnegative Q is retained, including infinite
values. No product decomposition of Q or extra L1 premise is required. -/
theorem lintegral_componentRefinedKernel_eq_original
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ)
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (measurableProfiles : ∀ atom, Measurable (profiles atom))
    (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (Q : Definition73RealAssociatedVariables d data.incidence → ℝ≥0∞) :
    (∫⁻ input, Q input ∂componentRefinedKernel tree d presentations positive profiles
      measurableProfiles finiteProfiles fixed) =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        ∫⁻ input, Q input ∂fixedProfileFluxKernel presentations epsilon profiles fixed := by
  letI := isSFiniteKernel_fixedProfileFluxKernel presentations epsilon profiles finiteProfiles
  rw [componentRefinedKernel_eq_original tree d allC presentations positive profiles
    measurableProfiles finiteProfiles, lintegral_scaledKernel]

end

end Boltzmann.Molecule.ActualComponentRefinedCutTree
