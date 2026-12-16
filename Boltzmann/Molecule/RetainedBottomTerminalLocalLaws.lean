module

public import Boltzmann.Molecule.SoleComponentBottomSource
public import Boltzmann.Molecule.ActualEmptyBottomSource
public import Boltzmann.Molecule.Definition818ActualTerminalLocalLaws
public import Boltzmann.Molecule.Definition818ActualTerminalBoundaryMeasurability

/-!
# Actual retained-bottom terminal laws at their literal current boundary

Each existing terminal uses its OWN retained-bottom kernel on its canonical
schedule and actual ordered presentations, mapped to literal STAR phases
and signed clocks. The existing allFixedToFixedBottom projects the supplied
ALL-fixed tuple without claiming a source law for mixed fixed orientations.
The small-leaf equality derives the needed bottomness and exact boundary.

The configuration kernel reads the existing terminalFixedParameters on the
SAME entire current tuple. The fixed child sees the SAME reconstructed free
tuple. No profile, per-terminal epsilon factor, new tree, all-C assumption,
source equality, AE restriction or matching premise is introduced. These
are local laws for the existing dependent finite update executor; no general
bottom-tree source identity is asserted by their definition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RetainedBottomTerminalLocalLaws

open Classical MeasureTheory ProbabilityTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalLocalLaws ActualTerminalBoundaryCausality
open ActualTerminalBoundaryMeasurability ActualTerminalCoordinateChart
open RetainedFixedBottomDisintegration RetainedBottomStarFiber RetainedBottomIsoSource
open SmallSoleComponentIso SoleComponentBottomSource
open ComponentRestrictionConstruction ActualComponentProfileDensity
open GeneralCutFreeFixedParameters
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open scoped ENNReal

noncomputable section

section Terminal

variable {data : MoleculeData} {wf : data.WellFormed}
  (tree : CutTree data wf) (d : ℕ)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (epsilon : ℝ) (terminal : TerminalComponent tree)

/-- The terminal's OWN retained-bottom law at its literal supplied bottom
subtuple, mapped to its actual STAR/time coordinates with no extra scalar. -/
def retainedTerminalLocalKernel :
    Kernel (Definition73FixedPhaseConfiguration d (terminalData tree terminal).incidence)
      (Definition73RealAssociatedVariables d (terminalData tree terminal).incidence) :=
  ((retainedFixedBottomKernel
    (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
    (terminalPresentations tree presentations terminal) epsilon).map
      (fun state =>
        (definition73RestrictStarPhase d (terminalData tree terminal).incidence state.1,
          state.2))).comap
    (allFixedToFixedBottom d (terminalData tree terminal).incidence)
    (measurable_allFixedToFixedBottom d (terminalData tree terminal).incidence)

/-- The measurable literal STAR/time map gives the genuine pushforward,
not the nonmeasurable fallback of Kernel.map. -/
theorem retainedTerminalLocalKernel_apply
    (fixed : Definition73FixedPhaseConfiguration d (terminalData tree terminal).incidence) :
    retainedTerminalLocalKernel tree d presentations epsilon terminal fixed =
      (retainedFixedBottomKernel
        (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
        (terminalPresentations tree presentations terminal) epsilon
        (allFixedToFixedBottom d (terminalData tree terminal).incidence fixed)).map
        (fun state =>
          (definition73RestrictStarPhase d (terminalData tree terminal).incidence state.1,
            state.2)) := by
  unfold retainedTerminalLocalKernel
  rw [Kernel.comap_apply]
  exact Kernel.map_apply _
    (((measurable_definition73RestrictStarPhase d (terminalData tree terminal).incidence).comp
      measurable_fst).prodMk measurable_snd) _

/-- S-finiteness comes from the independently constructed bottom kernel,
with no profile or finite/probability-mass assumption. -/
theorem isSFiniteKernel_retainedTerminalLocalKernel :
    IsSFiniteKernel (retainedTerminalLocalKernel tree d presentations epsilon terminal) := by
  letI := isSFiniteKernel_retainedFixedBottomKernel (d := d)
    (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
    (terminalPresentations tree presentations terminal) epsilon
  unfold retainedTerminalLocalKernel
  infer_instance

/-- Supply the actual local law at the existing jointly measurable CURRENT
terminal boundary, retaining the complete external fixed tuple and inputs. -/
def retainedTerminalConfigurationKernel :
    Kernel (Definition73FixedPhaseConfiguration d data.incidence ×
      ((part : TerminalComponent tree) →
        Definition73RealAssociatedVariables d (terminalData tree part).incidence))
      (Definition73RealAssociatedVariables d (terminalData tree terminal).incidence) :=
  (retainedTerminalLocalKernel tree d presentations epsilon terminal).comap
    (fun input => terminalFixedParameters tree d input.1 input.2 terminal)
    (measurable_terminalFixedParameters_apply tree d terminal)

theorem isSFiniteKernel_retainedTerminalConfigurationKernel :
    IsSFiniteKernel
      (retainedTerminalConfigurationKernel tree d presentations epsilon terminal) := by
  letI := isSFiniteKernel_retainedTerminalLocalKernel tree d presentations epsilon terminal
  unfold retainedTerminalConfigurationKernel
  infer_instance

/-- EVERY complete current configuration supplies exactly the actual
terminal boundary. No support, contact or almost-everywhere premise occurs. -/
theorem retainedTerminalConfigurationKernel_apply
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (inputs : (part : TerminalComponent tree) →
      Definition73RealAssociatedVariables d (terminalData tree part).incidence) :
    retainedTerminalConfigurationKernel tree d presentations epsilon terminal
        (originalFixed, inputs) =
      retainedTerminalLocalKernel tree d presentations epsilon terminal
        (terminalFixedParameters tree d originalFixed inputs terminal) := rfl

end Terminal

/-- At a small no-empty leaf with bottom-only original fixed ends, the
literal inherited boundary gives the SAME independent component law. Its
canonical schedule and actual presentation family are not replaced. -/
theorem retainedTerminalLocalKernel_leaf
    (data : MoleculeData) (wf : data.WellFormed)
    (small : data.incidence.atomCount ≤ 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (fixedAreBottom : ∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges →
      data.incidence.IsBottomEnd edge)
    (d : ℕ) (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (fixed : FixedBottomPhase d data.incidence)
    (component : data.incidence.MoleculeComponent) :
    retainedTerminalLocalKernel (.leaf data wf) d presentations epsilon component
        (fixedRestriction data wf d (fixedBottomToAllFixed data fixedAreBottom fixed) component) =
      (retainedFixedBottomKernel
        (canonicalComponentRestrictionRealization wf {component}).targetWellFormed.parentAcyclic.definition73AtomLinearization
        (componentPresentations data wf presentations component) epsilon
        (fixedPhaseEquiv (soleComponentIso data wf small noEmpty component) d fixed)).map
        (fun state => (definition73RestrictStarPhase d
          (componentRestrictionData data wf {component}).incidence state.1, state.2)) := by
  rw [retainedTerminalLocalKernel_apply]
  dsimp only [terminalData, terminalWellFormed, terminalPresentations]
  rw [← soleComponent_allFixedBoundary data wf small noEmpty component fixedAreBottom d fixed]
  exact congrArg (fun boundary =>
    (retainedFixedBottomKernel
      (canonicalComponentRestrictionRealization wf {component}).targetWellFormed.parentAcyclic.definition73AtomLinearization
      (componentPresentations data wf presentations component) epsilon boundary).map
      (fun state => (definition73RestrictStarPhase d
        (componentRestrictionData data wf {component}).incidence state.1, state.2)))
    (allFixedToFixedBottom_fixedBottomToAllFixed
      (componentRestrictionData data wf {component})
      (soleComponent_fixedEndsAreBottom data wf small noEmpty component fixedAreBottom) d
      (fixedPhaseEquiv (soleComponentIso data wf small noEmpty component) d fixed))

section Cut

variable {data : MoleculeData} {wf : data.WellFormed}
  (d : ℕ) (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (epsilon : ℝ) (selection : Finset data.incidence.Atom)
  (free : CutTree (generalCutOutputData data wf selection true)
    (generalCutOutputData_wellFormed data wf selection true))
  (fixed : CutTree (generalCutOutputData data wf selection false)
    (generalCutOutputData_wellFormed data wf selection false))

/-- Parent free-terminal law is literally the child configuration law
at its inherited fixed boundary and SAME free-child coordinate tuple. -/
theorem retainedTerminalConfigurationKernel_cut_inl
    (terminal : TerminalComponent free)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (inputs : (part : TerminalComponent (.cut selection free fixed)) →
      Definition73RealAssociatedVariables d
        (terminalData (.cut selection free fixed) part).incidence) :
    let whole := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
      wf.parentAcyclic selection presentations
    retainedTerminalConfigurationKernel (.cut selection free fixed) d presentations epsilon
        (.inl terminal) (originalFixed, inputs) =
      retainedTerminalConfigurationKernel free d
        (generalCutOutputBranchPresentationFamily data wf selection true whole) epsilon terminal
        (generalCutFreeFixedParameters data wf selection d originalFixed,
          fun part => inputs (.inl part)) := by
  dsimp only
  rw [retainedTerminalConfigurationKernel_apply, retainedTerminalConfigurationKernel_apply]
  rfl

/-- Parent fixed-terminal law is the child law at the actual boundary
anchored to THAT SAME reconstructed complete free tuple. -/
theorem retainedTerminalConfigurationKernel_cut_inr
    (terminal : TerminalComponent fixed)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (inputs : (part : TerminalComponent (.cut selection free fixed)) →
      Definition73RealAssociatedVariables d
        (terminalData (.cut selection free fixed) part).incidence) :
    let whole := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
      wf.parentAcyclic selection presentations
    retainedTerminalConfigurationKernel (.cut selection free fixed) d presentations epsilon
        (.inr terminal) (originalFixed, inputs) =
      retainedTerminalConfigurationKernel fixed d
        (generalCutOutputBranchPresentationFamily data wf selection false whole) epsilon terminal
        (generalCutOutputFixedParameters data wf selection d false
          (generalCutAnchoredParameters data wf selection d originalFixed
            ((terminalMeasurableEquiv free d).symm (fun part => inputs (.inl part)))),
          fun part => inputs (.inr part)) := by
  dsimp only
  rw [retainedTerminalConfigurationKernel_apply, retainedTerminalConfigurationKernel_apply]
  rfl

end Cut

end

end Boltzmann.Molecule.RetainedBottomTerminalLocalLaws
