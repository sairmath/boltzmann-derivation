module

public import Boltzmann.Molecule.Definition818ActualCutTreeFinalComponentOrder
public import Boltzmann.Molecule.Definition818ActualComponentLeafKernel

/-!
# Actual independently normalized local laws at every terminal component

Formalization of the local operators in Definition 8.16 / (8.7).
Every terminal is the EXISTING literal complete-component restriction at
an actual cut-tree leaf. Presentations retain the same four-port order
through each actual cut and then the singleton restriction. Profiles are
the original functions pulled through the same literal atom decoders.

Each terminal's local kernel has its own printed epsilon factor and the
existing ordinary profile/flux law, at an arbitrary supplied fixed tuple.
Its s-finiteness is proved from pointwise finite original profiles; its
literal local-density formula also uses their original measurability.
The exact C590 leaf product is proved to be the product of these laws at
the inherited fixed tuples. Empty-edge and atom-free components remain.

The causal/prefix fixed reader can supply the boundary of each of these
local laws. This file does not redefine that reader, assemble a global
independent product, assert a whole-source identity, or identify ordinary
profile measures with singular Delta or physical-Q limits.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalLocalLaws

open Classical MeasureTheory ProbabilityTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualComponentProfileDensity ActualComponentLeafKernel
open FixedProfileFluxKernel ActualCutKernelScaling
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- Inherit the actual ordered presentations at each cut, then apply the
existing singleton-component presentation at the literal terminal leaf. -/
def terminalPresentations {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    (terminal : TerminalComponent tree) →
      (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily :=
  match tree with
  | .leaf data wellFormed => fun component =>
      componentPresentations data wellFormed presentations component
  | .cut selection free fixed =>
      let whole := generalCutOriginalBranchPresentationFamily wellFormed.linePathWellFormed
        wellFormed.parentAcyclic selection presentations
      fun terminal =>
        match terminal with
        | .inl value => terminalPresentations free
            (generalCutOutputBranchPresentationFamily data wellFormed selection true whole) value
        | .inr value => terminalPresentations fixed
            (generalCutOutputBranchPresentationFamily data wellFormed selection false whole) value

/-- Restrict the original profiles through each literal cut atom decoder
and the leaf's actual singleton-component decoder, without changing them. -/
def terminalProfiles {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞) :
    (terminal : TerminalComponent tree) → (terminalData tree terminal).incidence.Atom →
      Definition73LocalPhaseTimeOutput d → ℝ≥0∞ :=
  match tree with
  | .leaf data wellFormed => fun component =>
      componentProfiles data wellFormed profiles component
  | .cut selection free fixed => fun terminal =>
      match terminal with
      | .inl value => terminalProfiles free d
          (fun atom => profiles
            (generalCutOutputAtomEquiv data wellFormed selection true atom).val) value
      | .inr value => terminalProfiles fixed d
          (fun atom => profiles
            (generalCutOutputAtomEquiv data wellFormed selection false atom).val) value

/-- Every terminal profile is measurable because it is one of the
original profiles at its actual decoded atom. -/
theorem measurable_terminalProfiles
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ) :
    ∀ (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
      (_measurableProfiles : ∀ atom, Measurable (profiles atom))
      (terminal : TerminalComponent tree) (atom : (terminalData tree terminal).incidence.Atom),
      Measurable (terminalProfiles tree d profiles terminal atom) := by
  induction tree with
  | leaf data wellFormed =>
      intro profiles measurableProfiles terminal atom
      exact measurableProfiles _
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      intro profiles measurableProfiles terminal atom
      cases terminal with
      | inl terminal =>
          exact ihFree
            (fun original => profiles
              (generalCutOutputAtomEquiv data wellFormed selection true original).val)
            (fun original => measurableProfiles _) terminal atom
      | inr terminal =>
          exact ihFixed
            (fun original => profiles
              (generalCutOutputAtomEquiv data wellFormed selection false original).val)
            (fun original => measurableProfiles _) terminal atom

/-- Pointwise finiteness is inherited from the same original profile,
without a uniform bound, positivity, or nonempty-atom premise. -/
theorem terminalProfiles_ne_top
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ) :
    ∀ (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
      (_finiteProfiles : ∀ atom point, profiles atom point ≠ ∞)
      (terminal : TerminalComponent tree) (atom : (terminalData tree terminal).incidence.Atom)
      (point : Definition73LocalPhaseTimeOutput d),
      terminalProfiles tree d profiles terminal atom point ≠ ∞ := by
  induction tree with
  | leaf data wellFormed =>
      intro profiles finiteProfiles terminal atom point
      exact finiteProfiles _ point
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      intro profiles finiteProfiles terminal atom point
      cases terminal with
      | inl terminal =>
          exact ihFree
            (fun original => profiles
              (generalCutOutputAtomEquiv data wellFormed selection true original).val)
            (fun original point => finiteProfiles _ point) terminal atom point
      | inr terminal =>
          exact ihFixed
            (fun original => profiles
              (generalCutOutputAtomEquiv data wellFormed selection false original).val)
            (fun original point => finiteProfiles _ point) terminal atom point

/-- The actual independently normalized local law of a literal terminal.
The supplied boundary is on that terminal's fixed-edge carrier; its own
star edges and signed atom times are the only integrated coordinates. -/
def terminalLocalKernel
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞)
    (terminal : TerminalComponent tree) :
    Kernel (Definition73FixedPhaseConfiguration d (terminalData tree terminal).incidence)
      (Definition73RealAssociatedVariables d (terminalData tree terminal).incidence) :=
  letI := isSFiniteKernel_fixedProfileFluxKernel
    (terminalPresentations tree presentations terminal) epsilon
    (terminalProfiles tree d profiles terminal)
    (terminalProfiles_ne_top tree d profiles finiteProfiles terminal)
  scaledKernel
    (ENNReal.ofReal
      (definition73AssociatedEpsilonFactor d (terminalData tree terminal).incidence epsilon))
    (fixedProfileFluxKernel (terminalPresentations tree presentations terminal) epsilon
      (terminalProfiles tree d profiles terminal))

/-- Every fiber is the same normalized profile law as in the C590
component product; normalization is not normalization to total mass one. -/
theorem terminalLocalKernel_apply
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞)
    (terminal : TerminalComponent tree)
    (fixed : Definition73FixedPhaseConfiguration d (terminalData tree terminal).incidence) :
    terminalLocalKernel tree d presentations epsilon profiles finiteProfiles terminal fixed =
      ENNReal.ofReal
          (definition73AssociatedEpsilonFactor d (terminalData tree terminal).incidence epsilon) •
        fixedProfileFluxKernel (terminalPresentations tree presentations terminal) epsilon
          (terminalProfiles tree d profiles terminal) fixed := by
  letI := isSFiniteKernel_fixedProfileFluxKernel
    (terminalPresentations tree presentations terminal) epsilon
    (terminalProfiles tree d profiles terminal)
    (terminalProfiles_ne_top tree d profiles finiteProfiles terminal)
  unfold terminalLocalKernel
  exact scaledKernel_apply _ _ fixed

/-- S-finiteness is derived from the original finite profiles and the
finite real epsilon prefactor, not imposed on the terminal law. -/
theorem isSFiniteKernel_terminalLocalKernel
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞)
    (terminal : TerminalComponent tree) :
    IsSFiniteKernel (terminalLocalKernel tree d presentations epsilon profiles
      finiteProfiles terminal) := by
  letI := isSFiniteKernel_fixedProfileFluxKernel
    (terminalPresentations tree presentations terminal) epsilon
    (terminalProfiles tree d profiles terminal)
    (terminalProfiles_ne_top tree d profiles finiteProfiles terminal)
  unfold terminalLocalKernel
  exact isSFiniteKernel_scaledKernel _ _ ENNReal.ofReal_ne_top

/-- The complete measurable local test has the printed ordinary density
formula. Original profile measurability supplies the actual withDensity
branch; no fallback kernel or factorization of the test is used. -/
theorem lintegral_terminalLocalKernel
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (measurableProfiles : ∀ atom, Measurable (profiles atom))
    (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞)
    (terminal : TerminalComponent tree)
    (fixed : Definition73FixedPhaseConfiguration d (terminalData tree terminal).incidence)
    (Q : Definition73RealAssociatedVariables d (terminalData tree terminal).incidence → ℝ≥0∞)
    (measurableQ : Measurable Q) :
    (∫⁻ input, Q input ∂terminalLocalKernel tree d presentations epsilon profiles
      finiteProfiles terminal fixed) =
      ENNReal.ofReal
          (definition73AssociatedEpsilonFactor d (terminalData tree terminal).incidence epsilon) *
        ∫⁻ input, Q input *
          fixedProfileFluxDensity (terminalPresentations tree presentations terminal) epsilon
            (terminalProfiles tree d profiles terminal) fixed input
          ∂definition73RealAssociatedLebesgueVolume d (terminalData tree terminal).incidence := by
  rw [terminalLocalKernel_apply, lintegral_smul_measure, smul_eq_mul,
    lintegral_fixedProfileFluxKernel (terminalPresentations tree presentations terminal) epsilon
      (terminalProfiles tree d profiles terminal)
      (measurable_terminalProfiles tree d profiles measurableProfiles terminal)
      fixed (Q := Q) measurableQ]

/-- The existing C590 product at a literal leaf is exactly the product
of these local laws at the SAME inherited component fixed tuples. -/
theorem normalizedComponentProductMeasure_eq_terminalLocalKernel_pi
    (data : MoleculeData) (wellFormed : data.WellFormed) (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence) :
    normalizedComponentProductMeasure data wellFormed d presentations epsilon profiles fixed =
      Measure.pi (fun component : data.incidence.MoleculeComponent =>
        terminalLocalKernel (.leaf data wellFormed) d presentations epsilon profiles
          finiteProfiles component (fixedRestriction data wellFormed d fixed component)) := by
  unfold normalizedComponentProductMeasure
  congr 1
  funext component
  exact (terminalLocalKernel_apply (.leaf data wellFormed) d presentations epsilon profiles
    finiteProfiles component (fixedRestriction data wellFormed d fixed component)).symm

section Cut

variable {data : MoleculeData} {wellFormed : data.WellFormed}
  (selection : Finset data.incidence.Atom)
  (free : CutTree (generalCutOutputData data wellFormed selection true)
    (generalCutOutputData_wellFormed data wellFormed selection true))
  (fixed : CutTree (generalCutOutputData data wellFormed selection false)
    (generalCutOutputData_wellFormed data wellFormed selection false))

/-- The free child's terminal law is unchanged by viewing it in the
parent tree, with the literal inherited child presentations and profiles. -/
theorem terminalLocalKernel_inl (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞)
    (terminal : TerminalComponent free) :
    let whole := generalCutOriginalBranchPresentationFamily wellFormed.linePathWellFormed
      wellFormed.parentAcyclic selection presentations
    terminalLocalKernel (.cut selection free fixed) d presentations epsilon profiles
        finiteProfiles (.inl terminal) =
      terminalLocalKernel free d
        (generalCutOutputBranchPresentationFamily data wellFormed selection true whole) epsilon
        (fun atom => profiles (generalCutOutputAtomEquiv data wellFormed selection true atom).val)
        (fun atom point => finiteProfiles
          (generalCutOutputAtomEquiv data wellFormed selection true atom).val point) terminal := rfl

/-- The fixed child's terminal law is unchanged by viewing it in the
parent tree. Its dependent fixed tuple is still supplied by the existing
causal boundary reader, not by an independent boundary distribution. -/
theorem terminalLocalKernel_inr (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞)
    (terminal : TerminalComponent fixed) :
    let whole := generalCutOriginalBranchPresentationFamily wellFormed.linePathWellFormed
      wellFormed.parentAcyclic selection presentations
    terminalLocalKernel (.cut selection free fixed) d presentations epsilon profiles
        finiteProfiles (.inr terminal) =
      terminalLocalKernel fixed d
        (generalCutOutputBranchPresentationFamily data wellFormed selection false whole) epsilon
        (fun atom => profiles (generalCutOutputAtomEquiv data wellFormed selection false atom).val)
        (fun atom point => finiteProfiles
          (generalCutOutputAtomEquiv data wellFormed selection false atom).val point) terminal := rfl

end Cut

end

end Boltzmann.Molecule.ActualTerminalLocalLaws
