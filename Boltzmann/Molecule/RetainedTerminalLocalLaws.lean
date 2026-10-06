module

public import Boltzmann.Molecule.SoleComponentFixedBoundary
public import Boltzmann.Molecule.Definition818ActualTerminalLocalLaws
public import Boltzmann.Molecule.Definition818ActualTerminalBoundaryMeasurability

/-!
# Actual retained terminal laws at their literal current boundary

Each terminal uses its independently defined retained contact kernel on
its canonical schedule and actual ordered presentations, mapped to its
STAR/time coordinates. The supplied all-fixed boundary is projected to
its literal fixed-top subtuple. This projection needs no topness premise;
without topness, no assertion about supplied bottom-fixed coordinates is
made. The small-leaf match derives the needed topness and exact boundary.

The configuration kernel reads the existing terminalFixedParameters on
the SAME entire current tuple. The fixed child sees the SAME reconstructed
completed free tuple. No profile law, vector-only law, per-terminal epsilon
scalar, new tree, or source/AE/matching premise is introduced. These kernels
have the exact dependent input type of the existing finite update executor.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RetainedTerminalLocalLaws

open Classical MeasureTheory ProbabilityTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalLocalLaws ActualTerminalBoundaryCausality
open ActualTerminalBoundaryMeasurability ActualTerminalCoordinateChart
open RetainedFixedTopDisintegration TerminalCutTopCoordinates
open SmallSoleComponentIso SoleComponentFixedBoundary FixedTopIsoVolume
open ComponentRestrictionConstruction ActualComponentProfileDensity
open GeneralCutFreeFixedParameters
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open scoped ENNReal

noncomputable section

/-- Read the same edge in the supplied all-fixed tuple, only at fixed TOP
indices. No claim that every fixed edge is top is needed for this projection. -/
def allFixedToFixedTop (d : ℕ) (M : RawIncidence)
    (fixed : Definition73FixedPhaseConfiguration d M) : FixedTopPhase d M :=
  fun edge => fixed ⟨edge.val.val, edge.property⟩

theorem measurable_allFixedToFixedTop (d : ℕ) (M : RawIncidence) :
    Measurable (allFixedToFixedTop d M) :=
  measurable_pi_lambda _ fun edge =>
    measurable_pi_apply (⟨edge.val.val, edge.property⟩ : Definition73FixedEdge M)

/-- On a proved top-only boundary this projection recovers the original
supplied fixed-top tuple pointwise, including an empty fixed-index carrier. -/
theorem allFixedToFixedTop_fixedTopToAllFixed
    (data : MoleculeData)
    (fixedAreTop : ∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges →
      data.incidence.IsTopEnd edge)
    (d : ℕ) (fixed : FixedTopPhase d data.incidence) :
    allFixedToFixedTop d data.incidence (fixedTopToAllFixed data fixedAreTop fixed) = fixed := by
  funext edge
  change fixed (fixedEdgeAsTop data fixedAreTop ⟨edge.val.val, edge.property⟩) = fixed edge
  apply congrArg fixed
  apply Subtype.ext
  apply Subtype.ext
  rfl

section Terminal

variable {data : MoleculeData} {wf : data.WellFormed}
  (tree : CutTree data wf) (d : ℕ)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (epsilon : ℝ) (terminal : TerminalComponent tree)

/-- The terminal's OWN retained contact law at its literal fixed-top
subtuple, projected to the same terminal's STAR phases and signed clocks.
There is no component-dependent scalar or normalization. -/
def retainedTerminalLocalKernel :
    Kernel (Definition73FixedPhaseConfiguration d (terminalData tree terminal).incidence)
      (Definition73RealAssociatedVariables d (terminalData tree terminal).incidence) :=
  ((retainedFixedTopKernel
    (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
    (terminalWellFormed tree terminal).linePathWellFormed
    (terminalPresentations tree presentations terminal) epsilon).map
      (fun state =>
        (definition73RestrictStarPhase d (terminalData tree terminal).incidence state.1,
          state.2))).comap
    (allFixedToFixedTop d (terminalData tree terminal).incidence)
    (measurable_allFixedToFixedTop d (terminalData tree terminal).incidence)

/-- Measurability of the actual STAR/time projection gives the genuine
pushforward fiber, not the nonmeasurable fallback of Kernel.map. -/
theorem retainedTerminalLocalKernel_apply
    (fixed : Definition73FixedPhaseConfiguration d (terminalData tree terminal).incidence) :
    retainedTerminalLocalKernel tree d presentations epsilon terminal fixed =
      (retainedFixedTopKernel
        (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
        (terminalWellFormed tree terminal).linePathWellFormed
        (terminalPresentations tree presentations terminal) epsilon
        (allFixedToFixedTop d (terminalData tree terminal).incidence fixed)).map
        (fun state =>
          (definition73RestrictStarPhase d (terminalData tree terminal).incidence state.1,
            state.2)) := by
  unfold retainedTerminalLocalKernel
  rw [Kernel.comap_apply]
  exact Kernel.map_apply _
    (((measurable_definition73RestrictStarPhase d (terminalData tree terminal).incidence).comp
      measurable_fst).prodMk measurable_snd) _

/-- S-finiteness comes from the constructed retained kernel and its actual
map/comap operations, with no hypothesis on profiles or on fiber mass. -/
theorem isSFiniteKernel_retainedTerminalLocalKernel :
    IsSFiniteKernel (retainedTerminalLocalKernel tree d presentations epsilon terminal) := by
  letI := isSFiniteKernel_retainedFixedTopKernel (d := d)
    (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
    (terminalWellFormed tree terminal).linePathWellFormed
    (terminalPresentations tree presentations terminal) epsilon
  unfold retainedTerminalLocalKernel
  infer_instance

/-- Supply the local law from the existing jointly measurable CURRENT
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

/-- EVERY complete current configuration gives the terminal's own law at
precisely the existing actual causal boundary; no AE transfer is involved. -/
theorem retainedTerminalConfigurationKernel_apply
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (inputs : (part : TerminalComponent tree) →
      Definition73RealAssociatedVariables d (terminalData tree part).incidence) :
    retainedTerminalConfigurationKernel tree d presentations epsilon terminal
        (originalFixed, inputs) =
      retainedTerminalLocalKernel tree d presentations epsilon terminal
        (terminalFixedParameters tree d originalFixed inputs terminal) := rfl

end Terminal

/-- At a small no-empty leaf with top-only original fixed ends, the
actual inherited all-fixed input gives EXACTLY the factor used by C2384.
The independent component law has its own canonical schedule; its fixed
input is the same transported original tuple, not an additional parameter. -/
theorem retainedTerminalLocalKernel_leaf
    (data : MoleculeData) (wf : data.WellFormed)
    (small : data.incidence.atomCount ≤ 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (fixedAreTop : ∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges →
      data.incidence.IsTopEnd edge)
    (d : ℕ) (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (fixed : FixedTopPhase d data.incidence)
    (component : data.incidence.MoleculeComponent) :
    retainedTerminalLocalKernel (.leaf data wf) d presentations epsilon component
        (fixedRestriction data wf d (fixedTopToAllFixed data fixedAreTop fixed) component) =
      (retainedFixedTopKernel
        (canonicalComponentRestrictionRealization wf {component}).targetWellFormed.parentAcyclic.definition73AtomLinearization
        (canonicalComponentRestrictionRealization wf {component}).targetWellFormed.linePathWellFormed
        (componentPresentations data wf presentations component) epsilon
        (fixedPhaseEquiv (soleComponentIso data wf small noEmpty component) d fixed)).map
        (fun state => (definition73RestrictStarPhase d
          (componentRestrictionData data wf {component}).incidence state.1, state.2)) := by
  rw [retainedTerminalLocalKernel_apply]
  dsimp only [terminalData, terminalWellFormed, terminalPresentations]
  rw [← soleComponent_allFixedBoundary data wf small noEmpty component fixedAreTop d fixed]
  exact congrArg (fun boundary =>
    (retainedFixedTopKernel
      (canonicalComponentRestrictionRealization wf {component}).targetWellFormed.parentAcyclic.definition73AtomLinearization
      (canonicalComponentRestrictionRealization wf {component}).targetWellFormed.linePathWellFormed
      (componentPresentations data wf presentations component) epsilon boundary).map
      (fun state => (definition73RestrictStarPhase d
        (componentRestrictionData data wf {component}).incidence state.1, state.2)))
    (allFixedToFixedTop_fixedTopToAllFixed
      (componentRestrictionData data wf {component})
      (soleComponent_fixedEndsAreTop data wf small noEmpty component fixedAreTop) d
      (fixedPhaseEquiv (soleComponentIso data wf small noEmpty component) d fixed))

section Cut

variable {data : MoleculeData} {wf : data.WellFormed}
  (d : ℕ) (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (epsilon : ℝ) (selection : Finset data.incidence.Atom)
  (free : CutTree (generalCutOutputData data wf selection true)
    (generalCutOutputData_wellFormed data wf selection true))
  (fixed : CutTree (generalCutOutputData data wf selection false)
    (generalCutOutputData_wellFormed data wf selection false))

/-- A parent free-terminal measure is literally the child configuration
law at its inherited boundary and the SAME free-child coordinates. -/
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

/-- A parent fixed-terminal measure is the child law at the boundary
anchored to THAT SAME reconstructed complete free tuple. The original
external fixed input and every free coordinate are retained literally. -/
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

end Boltzmann.Molecule.RetainedTerminalLocalLaws
