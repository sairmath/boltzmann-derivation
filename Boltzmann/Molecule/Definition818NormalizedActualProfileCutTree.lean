module

public import Boltzmann.Molecule.Definition814ActualCutKernelScaling
public import Boltzmann.Molecule.Definition818ActualProfileCutTree
public import Boltzmann.Molecule.Definition812GeneralCutOutputNormalization

/-!
# Each actual cut-tree leaf carries its own printed epsilon factor

Locked arXiv:2408.07818v3, Proposition 8.14, printed page 72, and the
ordered component operators (8.7) in Definition 8.16, printed page 74.
The existing actual binary tree is reused. At a leaf we multiply that
leaf's own ordinary profile law by its own literal integer-power epsilon
factor. At a cut node we independently compose the two recursively
normalized child kernels, in the same free-before-fixed order and with
the same actual copied-boundary reader. No root factor is inserted in
the recursive definition.

The actual output prefactor partition and scalar composition prove that
this independently constructed normalized tree equals the original
factor times the unnormalized tree. This structural identity does not
require all-C data or measurable profiles. Those hypotheses occur only
in the subsequent identification with the original ordinary profile law.
Positive epsilon, finite profiles, empty carriers and signed clocks are
handled explicitly. No native singular contraction or leafwise limit is
asserted, and no new tree or hypothetical cutting execution is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NormalizedActualProfileCutTree

open Classical MeasureTheory ProbabilityTheory
open FixedProfileFluxKernel GeneralCutProfileKernelComposition
open ActualProfileCutTree ActualCutKernelScaling
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOutputNormalization
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- Actual normalized leaf laws, composed recursively without a supplied
source equality. Finiteness supplies the leaf kernel's required instance. -/
def normalizedProfileKernel {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞) :
    Kernel (Definition73FixedPhaseConfiguration d data.incidence)
      (Definition73RealAssociatedVariables d data.incidence) :=
  match tree with
  | .leaf _ _ =>
      letI := isSFiniteKernel_fixedProfileFluxKernel presentations epsilon profiles finiteProfiles
      scaledKernel (ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon))
        (fixedProfileFluxKernel presentations epsilon profiles)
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
        (normalizedProfileKernel free d freePresentations epsilon freeProfiles
          (fun atom point => finiteProfiles
            (generalCutOutputAtomEquiv data wellFormed selection true atom).val point))
        (normalizedProfileKernel fixed d fixedPresentations epsilon fixedProfiles
          (fun atom point => finiteProfiles
            (generalCutOutputAtomEquiv data wellFormed selection false atom).val point))

/-- Every recursively normalized law is s-finite. The literal real
prefactor is converted by ofReal, so no total-mass finiteness is needed. -/
theorem isSFiniteKernel_normalizedProfileKernel
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ) :
    ∀ (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
      (epsilon : ℝ)
      (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
      (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞),
      IsSFiniteKernel (normalizedProfileKernel tree d presentations epsilon profiles finiteProfiles) := by
  induction tree with
  | leaf data wellFormed =>
      intro presentations epsilon profiles finiteProfiles
      letI := isSFiniteKernel_fixedProfileFluxKernel presentations epsilon profiles finiteProfiles
      exact isSFiniteKernel_scaledKernel
        (ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon))
        (fixedProfileFluxKernel presentations epsilon profiles) ENNReal.ofReal_ne_top
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      intro presentations epsilon profiles finiteProfiles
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
      let freeFinite : ∀ atom point, freeProfiles atom point ≠ ∞ :=
        fun atom point => finiteProfiles _ point
      let fixedFinite : ∀ atom point, fixedProfiles atom point ≠ ∞ :=
        fun atom point => finiteProfiles _ point
      letI := ihFree freePresentations epsilon freeProfiles freeFinite
      letI := ihFixed fixedPresentations epsilon fixedProfiles fixedFinite
      exact isSFiniteKernel_composeGeneralCutKernels data wellFormed selection d
        (normalizedProfileKernel free d freePresentations epsilon freeProfiles freeFinite)
        (normalizedProfileKernel fixed d fixedPresentations epsilon fixedProfiles fixedFinite)

/-- The distributed actual leaf prefactors equal the one original
prefactor, by genuine structural induction and the actual cut exponent
partition. No atom-kind or source-law hypothesis enters this identity. -/
theorem normalizedProfileKernel_eq_scaled
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ) :
    ∀ (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
      (epsilon : ℝ)
      (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
      (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞)
      (_positive : 0 < epsilon),
      letI := isSFiniteKernel_profileKernel tree d presentations epsilon profiles finiteProfiles
      normalizedProfileKernel tree d presentations epsilon profiles finiteProfiles =
        scaledKernel (ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon))
          (profileKernel tree d presentations epsilon profiles) := by
  induction tree with
  | leaf data wellFormed =>
      intro presentations epsilon profiles finiteProfiles positive
      rfl
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      intro presentations epsilon profiles finiteProfiles positive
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
      let freeFinite : ∀ atom point, freeProfiles atom point ≠ ∞ :=
        fun atom point => finiteProfiles _ point
      let fixedFinite : ∀ atom point, fixedProfiles atom point ≠ ∞ :=
        fun atom point => finiteProfiles _ point
      let left := profileKernel free d freePresentations epsilon freeProfiles
      let right := profileKernel fixed d fixedPresentations epsilon fixedProfiles
      letI : IsSFiniteKernel left :=
        isSFiniteKernel_profileKernel free d freePresentations epsilon freeProfiles freeFinite
      letI : IsSFiniteKernel right :=
        isSFiniteKernel_profileKernel fixed d fixedPresentations epsilon fixedProfiles fixedFinite
      letI := isSFiniteKernel_composeGeneralCutKernels data wellFormed selection d left right
      let freeFactor := definition73AssociatedEpsilonFactor d
        (generalCutOutputData data wellFormed selection true).incidence epsilon
      let fixedFactor := definition73AssociatedEpsilonFactor d
        (generalCutOutputData data wellFormed selection false).incidence epsilon
      have freeNonnegative : 0 ≤ freeFactor := le_of_lt (zpow_pos positive _)
      have coefficients : ENNReal.ofReal freeFactor * ENNReal.ofReal fixedFactor =
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) := by
        rw [← ENNReal.ofReal_mul freeNonnegative]
        exact congrArg ENNReal.ofReal
          (generalCutOutput_associatedEpsilonFactor_mul data wellFormed selection d positive.ne')
      change composeGeneralCutKernels data wellFormed selection d
          (normalizedProfileKernel free d freePresentations epsilon freeProfiles freeFinite)
          (normalizedProfileKernel fixed d fixedPresentations epsilon fixedProfiles fixedFinite) =
        scaledKernel (ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon))
          (composeGeneralCutKernels data wellFormed selection d left right)
      rw [ihFree freePresentations epsilon freeProfiles freeFinite positive,
        ihFixed fixedPresentations epsilon fixedProfiles fixedFinite positive]
      exact (composeGeneralCutKernels_scaled data wellFormed selection d left right
        (ENNReal.ofReal freeFactor) (ENNReal.ofReal fixedFactor)
        ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top).trans
          (congrArg (fun coefficient => scaledKernel coefficient
            (composeGeneralCutKernels data wellFormed selection d left right)) coefficients)

/-- For all-C input, the independently normalized actual leaf algorithm
is the original ordinary profile operator with its OWN printed factor.
Neither an output-fullness nor a scalar/source identity is assumed. -/
theorem normalizedProfileKernel_eq
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ)
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (measurableProfiles : ∀ atom, Measurable (profiles atom))
    (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞)
    (positive : 0 < epsilon) :
    letI := isSFiniteKernel_fixedProfileFluxKernel presentations epsilon profiles finiteProfiles
    normalizedProfileKernel tree d presentations epsilon profiles finiteProfiles =
      scaledKernel (ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon))
        (fixedProfileFluxKernel presentations epsilon profiles) := by
  letI := isSFiniteKernel_profileKernel tree d presentations epsilon profiles finiteProfiles
  letI := isSFiniteKernel_fixedProfileFluxKernel presentations epsilon profiles finiteProfiles
  refine (normalizedProfileKernel_eq_scaled tree d presentations epsilon profiles
    finiteProfiles positive).trans ?_
  apply Kernel.ext
  intro parameter
  rw [scaledKernel_apply, scaledKernel_apply,
    profileKernel_eq tree d allC presentations epsilon profiles measurableProfiles finiteProfiles]

end

end Boltzmann.Molecule.NormalizedActualProfileCutTree
