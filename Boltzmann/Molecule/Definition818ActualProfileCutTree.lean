module

public import Boltzmann.Molecule.Definition814GeneralCutProfileKernelComposition

/-!
# Actual finite cut trees for ordinary profile laws

Locked arXiv:2408.07818v3, Proposition 8.18, printed pages 73--74,
with the ordinary common-profile interpretation of Remark 8.15.
Every internal node is an actual general cut. Its two children have
exactly the actual free and fixed output data and their proved
well-formedness, not independently supplied isomorphic molecules.

The recursive kernel is constructed from leaf profile kernels and the
free-before-fixed composition operator. At every node the fixed child
receives the copied boundary from that same free output. Literal atom
decoders transport all profiles and ordered presentations. For all-C
input this independently constructed kernel equals the original profile
kernel, with no assumed step law, source equality or output fullness.

This is a finite-tree ordinary-profile result. It asserts no native
singular mixed-fixed contraction, distributional limit interchange,
exhaustion, deletion step, or unrestricted Proposition 8.18.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualProfileCutTree

open Classical MeasureTheory ProbabilityTheory
open FixedProfileFluxKernel GeneralCutProfileKernelComposition
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- A finite binary tree whose children are the two literal actual cut
outputs. Selection may be empty or total; leaves need not be full. -/
inductive CutTree : (data : MoleculeData) → data.WellFormed → Type
  | leaf (data : MoleculeData) (wellFormed : data.WellFormed) :
      CutTree data wellFormed
  | cut {data : MoleculeData} {wellFormed : data.WellFormed}
      (selection : Finset data.incidence.Atom)
      (free : CutTree (generalCutOutputData data wellFormed selection true)
        (generalCutOutputData_wellFormed data wellFormed selection true))
      (fixed : CutTree (generalCutOutputData data wellFormed selection false)
        (generalCutOutputData_wellFormed data wellFormed selection false)) :
      CutTree data wellFormed

/-- Independent recursive ordinary-profile kernel. Internal nodes do not
reuse the parent profile kernel: they compose the two recursively built
actual output laws through the literal inverse star/time chart. -/
def profileKernel {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞) :
    Kernel (Definition73FixedPhaseConfiguration d data.incidence)
      (Definition73RealAssociatedVariables d data.incidence) :=
  match tree with
  | .leaf _ _ => fixedProfileFluxKernel presentations epsilon profiles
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
        (profileKernel free d freePresentations epsilon freeProfiles)
        (profileKernel fixed d fixedPresentations epsilon fixedProfiles)

/-- S-finiteness follows inductively from the pointwise finite original
profiles. No finiteness of total mass or normalization is required. -/
theorem isSFiniteKernel_profileKernel
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ) :
    ∀ (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
      (epsilon : ℝ)
      (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
      (_finiteProfiles : ∀ atom point, profiles atom point ≠ ∞),
      IsSFiniteKernel (profileKernel tree d presentations epsilon profiles) := by
  induction tree with
  | leaf data wellFormed =>
      intro presentations epsilon profiles finiteProfiles
      exact isSFiniteKernel_fixedProfileFluxKernel
        presentations epsilon profiles finiteProfiles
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
      letI : IsSFiniteKernel (profileKernel free d freePresentations epsilon freeProfiles) :=
        ihFree freePresentations epsilon freeProfiles (fun atom point => finiteProfiles _ point)
      letI : IsSFiniteKernel (profileKernel fixed d fixedPresentations epsilon fixedProfiles) :=
        ihFixed fixedPresentations epsilon fixedProfiles (fun atom point => finiteProfiles _ point)
      exact isSFiniteKernel_composeGeneralCutKernels data wellFormed selection d
        (profileKernel free d freePresentations epsilon freeProfiles)
        (profileKernel fixed d fixedPresentations epsilon fixedProfiles)

/-- Genuine induction on the constructed actual tree. Each original atom
profile and incoming flux is retained exactly once, at every supplied
fixed tuple and against every measurable joint test. The input may be
nonfull, with arbitrary fixed-end orientations, real epsilon and dimension. -/
theorem profileKernel_eq
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ) :
    ∀ (_allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
      (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
      (epsilon : ℝ)
      (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
      (_measurableProfiles : ∀ atom, Measurable (profiles atom))
      (_finiteProfiles : ∀ atom point, profiles atom point ≠ ∞),
      profileKernel tree d presentations epsilon profiles =
        fixedProfileFluxKernel presentations epsilon profiles := by
  induction tree with
  | leaf data wellFormed =>
      intro allC presentations epsilon profiles measurableProfiles finiteProfiles
      rfl
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      intro allC presentations epsilon profiles measurableProfiles finiteProfiles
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
      have freeAllC : ∀ atom :
          (generalCutOutputData data wellFormed selection true).incidence.Atom,
          (generalCutOutputData data wellFormed selection true).incidence.atomKind atom = .C := by
        intro atom
        rw [generalCutOutput_atomKind]
        exact allC (generalCutOutputAtomEquiv data wellFormed selection true atom).val
      have fixedAllC : ∀ atom :
          (generalCutOutputData data wellFormed selection false).incidence.Atom,
          (generalCutOutputData data wellFormed selection false).incidence.atomKind atom = .C := by
        intro atom
        rw [generalCutOutput_atomKind]
        exact allC (generalCutOutputAtomEquiv data wellFormed selection false atom).val
      change composeGeneralCutKernels data wellFormed selection d
          (profileKernel free d freePresentations epsilon freeProfiles)
          (profileKernel fixed d fixedPresentations epsilon fixedProfiles) = _
      rw [ihFree freeAllC freePresentations epsilon freeProfiles
        (fun atom => measurableProfiles _) (fun atom point => finiteProfiles _ point),
        ihFixed fixedAllC fixedPresentations epsilon fixedProfiles
          (fun atom => measurableProfiles _) (fun atom point => finiteProfiles _ point)]
      exact composeGeneralCutKernels_profile_eq data wellFormed selection d allC
        presentations epsilon profiles measurableProfiles finiteProfiles

end

end Boltzmann.Molecule.ActualProfileCutTree
