module

public import Boltzmann.Molecule.TotalRetainedBottomSource
public import Boltzmann.Molecule.RetainedBottomStarFiber
public import Boltzmann.Molecule.EmptyRetainedBottomSource
public import Boltzmann.Molecule.Definition812GeneralCutFreeFixedParameters
public import Boltzmann.Molecule.Definition814GeneralCutRawStateRecovery
public import Boltzmann.Molecule.Definition814TerminalCutSchedule

/-!
# Actual TOTAL-cut composition of the two retained-bottom sources

Universal selection allocates EVERY whole-cut edge free, including original
empty ends. Its actual FIXED atom and edge carriers are therefore empty.
Only that independently constructed FIXED source becomes unit Dirac. The
FREE source retains every original complementary phase volume.

The actual inherited ALL-fixed parameters agree, at every supplied bottom
tuple and every outer input, with the SAME inverse fixed chart used by the
retained-bottom source transport. The complete two-output recovery then
reads the actual all-selected free chart. Both independent kernels remain
in FREE-before-FIXED order, with canonical actual schedules/presentations
and arbitrary measurable complete original Q. No full, all-C, smallness,
noEmpty, source, AE, positivity, or finite-mass premise is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTotalBottomComposition

open Classical MeasureTheory
open RawIncidence.OvSegment
open AffectedSegmentPorts GeneralCutPhaseReader GeneralCutOriginalFactors GeneralCutFixedData
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutOutputVolume
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral
open ActualDeletedFullSelection ActualAllSelectedState
open RetainedFixedBottomDisintegration RetainedBottomStarFiber TotalRetainedBottomSource
open GeneralCutRawStateRecovery GeneralCutOutputKernelComposition
open TerminalCutSchedule GeneralCutOutputScheduleAlignment
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)

local notation "M" => data.incidence
local notation "FreeData" => generalCutOutputData data wf Finset.univ true
local notation "FixedData" => generalCutOutputData data wf Finset.univ false
local notation "Free" => MoleculeData.incidence (FreeData)
local notation "Fixed" => MoleculeData.incidence (FixedData)

private theorem no_affected_total (edgeClass : AffectedOriginalClass wf.linePathWellFormed
    Finset.univ) : False := by
  obtain ⟨_, atom, _, outside⟩ := edgeClass.property
  exact outside (Finset.mem_univ atom)

private theorem totalFixed_isEmpty_atoms : IsEmpty (Fixed).Atom := by
  refine ⟨fun atom => ?_⟩
  have impossible := (generalCutOutputAtomEquiv data wf Finset.univ false atom).property
  simp at impossible

/-- TOTAL sends even atom-free original edges to FREE. The FIXED edge
carrier is empty by its actual allocation, without original noEmpty. -/
theorem totalFixed_isEmpty_edges : IsEmpty (Fixed).Edge := by
  refine ⟨fun edge => ?_⟩
  have notFree := of_decide_eq_false
    (generalCutOutputEdgeEquiv_allocation data wf Finset.univ false edge)
  apply notFree
  intro port _
  exact Finset.mem_univ (data.incidence.portAtom port)

private theorem totalFixed_zero : (Fixed).atomCount = 0 := by
  letI := totalFixed_isEmpty_atoms data wf
  simpa only [Identity.card] using (Fintype.card_eq_zero (α := (Fixed).Atom))

/-- The true empty FIXED retained-bottom law is unit Dirac at its unique
raw state. No original empty-edge phase volume is involved in this step. -/
theorem totalFixed_retained_eq_dirac
    (d : ℕ) (schedule : (Fixed).Definition73AtomLinearization)
    (presentations : (Fixed).Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (fixed : FixedBottomPhase d (Fixed))
    (state : Definition73AllEdgeRealAssociatedVariables d (Fixed)) :
    retainedFixedBottomKernel schedule presentations epsilon fixed = Measure.dirac state := by
  letI := totalFixed_isEmpty_edges data wf
  exact EmptyRetainedBottomSource.retainedFixedBottomKernel_eq_dirac_of_zero_atoms_noEmpty
    (FixedData) (generalCutOutputData_wellFormed data wf Finset.univ false)
    (totalFixed_zero data wf) (fun edge => isEmptyElim edge)
    d schedule presentations epsilon fixed state

/-- Every actual FREE fixed edge keeps its original bottom orientation
through the exact TOTAL edge decoder. Empty ends remain in the other block. -/
theorem totalFree_fixedEndsAreBottom
    (fixedAreBottom : ∀ edge : (M).Edge,
      edge ∈ (M).fixedEndEdges → (M).IsBottomEnd edge)
    (edge : (Free).Edge) (fixed : edge ∈ (Free).fixedEndEdges) :
    (Free).IsBottomEnd edge := by
  apply (allSelectedFreeEdgeEquiv_bottom data wf edge).mpr
  exact fixedAreBottom (allSelectedFreeEdgeEquiv data wf edge)
    ((TotalRetainedBottomSource.fixed_mem_map data wf edge).mpr fixed)

private theorem total_allFixed_source {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (outer : Definition73RealAssociatedVariables d (Free)) :
    generalCutOutputFixedParameters data wf Finset.univ d true
        (generalCutAnchoredParameters data wf Finset.univ d
          (definition73RestrictFixedPhase d M state.1) outer) =
      definition73RestrictFixedPhase d (Free)
        (generalCutOutputState data wf Finset.univ true
          (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic
            Finset.univ state)).1 := by
  funext edge
  change generalCutFixedPhaseFromFree data wf Finset.univ d
      (definition73RestrictFixedPhase d M state.1) outer.1
      (generalCutOutputFixedEdge data wf Finset.univ true edge) =
    (generalCutOutputState data wf Finset.univ true
      (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic
        Finset.univ state)).1 edge.val
  rw [generalCutOutputState_phase]
  change _ = generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic
    Finset.univ d state.1 (generalCutOutputFixedEdge data wf Finset.univ true edge).val
  rw [← generalCutFixedPhaseFromFree_phaseReader data wf Finset.univ d state.1
    (generalCutOutputFixedEdge data wf Finset.univ true edge)]
  unfold generalCutFixedPhaseFromFree
  cases decoded : generalCutFixedEdgeEquiv wf.linePathWellFormed wf.parentAcyclic
      Finset.univ (generalCutOutputFixedEdge data wf Finset.univ true edge) with
  | inl original => rfl
  | inr block => exact False.elim (no_affected_total data wf block.1)

private theorem fixedBottomReader_transport {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d (Free)) :
    fixedBottomReader (allSelectedFreeStateEquiv data wf d state) =
      fixedPhaseEquiv data wf d (fixedBottomReader state) := by
  funext edge
  obtain ⟨original, rfl⟩ := (fixedEdgeEquiv data wf).surjective edge
  change (allSelectedFreeStateEquiv data wf d state).1
      (allSelectedFreeEdgeEquiv data wf original.1.1) =
    (MeasurableEquiv.piCongrLeft (fun _ : FixedBottomEdge M => PhasePoint d)
      (fixedEdgeEquiv data wf) (fixedBottomReader state)) (fixedEdgeEquiv data wf original)
  rw [allSelectedFreeStateEquiv_phase, MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

private theorem fixedBottomReader_inverse {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    fixedBottomReader ((allSelectedFreeStateEquiv data wf d).symm state) =
      (fixedPhaseEquiv data wf d).symm (fixedBottomReader state) := by
  apply (fixedPhaseEquiv data wf d).injective
  rw [MeasurableEquiv.apply_symm_apply, ← fixedBottomReader_transport,
    MeasurableEquiv.apply_symm_apply]

private def fixedBottomSeed {N : RawIncidence} {d : ℕ}
    (fixed : FixedBottomPhase d N) : Definition73AllEdgeRealAssociatedVariables d N :=
  (fun edge => if h : N.IsBottomEnd edge ∧ edge ∈ N.fixedEndEdges then
    fixed ⟨⟨edge, h.1⟩, h.2⟩ else 0, fun _ => 0)

private theorem fixedBottomSeed_reader {N : RawIncidence} {d : ℕ}
    (fixed : FixedBottomPhase d N) : fixedBottomReader (fixedBottomSeed fixed) = fixed := by
  funext edge
  change (if h : N.IsBottomEnd edge.1.1 ∧ edge.1.1 ∈ N.fixedEndEdges then
    fixed ⟨⟨edge.1.1, h.1⟩, h.2⟩ else 0) = fixed edge
  rw [dite_eq_left ⟨edge.1.property, edge.property⟩]

/-- SAME actual ALL-fixed free parameters, at EVERY supplied original
bottom tuple and EVERY outer STAR/time input, equal the inverse source chart. -/
theorem totalFree_currentAllFixedBoundary
    (fixedAreBottom : ∀ edge : (M).Edge,
      edge ∈ (M).fixedEndEdges → (M).IsBottomEnd edge)
    {d : ℕ} (fixed : FixedBottomPhase d M)
    (outer : Definition73RealAssociatedVariables d (Free)) :
    generalCutOutputFixedParameters data wf Finset.univ d true
        (generalCutAnchoredParameters data wf Finset.univ d
          (fixedBottomToAllFixed data fixedAreBottom fixed) outer) =
      fixedBottomToAllFixed (FreeData) (totalFree_fixedEndsAreBottom data wf fixedAreBottom)
        ((fixedPhaseEquiv data wf d).symm fixed) := by
  let state : Definition73AllEdgeRealAssociatedVariables d M := fixedBottomSeed fixed
  have supplied : fixedBottomReader state = fixed := fixedBottomSeed_reader fixed
  have allFixed : definition73RestrictFixedPhase d M state.1 =
      fixedBottomToAllFixed data fixedAreBottom fixed := by
    rw [← fixedBottomToAllFixed_readback data fixedAreBottom state, supplied]
  rw [← allFixed, total_allFixed_source data wf state outer,
    ← allSelectedFreeStateEquiv_symm data wf state,
    ← fixedBottomToAllFixed_readback (FreeData)
      (totalFree_fixedEndsAreBottom data wf fixedAreBottom),
    fixedBottomReader_inverse, supplied]

/-- Literal restriction of the actual ALL-fixed tuple to bottom-fixed
edges gives exactly the boundary of the independent TOTAL FREE source. -/
theorem totalFree_currentBottomBoundary
    (fixedAreBottom : ∀ edge : (M).Edge,
      edge ∈ (M).fixedEndEdges → (M).IsBottomEnd edge)
    {d : ℕ} (fixed : FixedBottomPhase d M)
    (outer : Definition73RealAssociatedVariables d (Free)) :
    (fun edge : FixedBottomEdge (Free) =>
      generalCutOutputFixedParameters data wf Finset.univ d true
        (generalCutAnchoredParameters data wf Finset.univ d
          (fixedBottomToAllFixed data fixedAreBottom fixed) outer) ⟨edge.1.1, edge.2⟩) =
      (fixedPhaseEquiv data wf d).symm fixed := by
  funext edge
  exact congrFun (totalFree_currentAllFixedBoundary data wf fixedAreBottom fixed outer)
    ⟨edge.1.1, edge.2⟩

/-- Complete original recovery at every pair of actual TOTAL output raw
states. Uniqueness is used only for the genuinely empty FIXED raw carrier. -/
theorem recoverOriginalCutPair_total {d : ℕ}
    (free : Definition73AllEdgeRealAssociatedVariables d (Free))
    (next : Definition73AllEdgeRealAssociatedVariables d (Fixed)) :
    recoverOriginalCutPair data wf Finset.univ d (free, next) =
      allSelectedFreeStateEquiv data wf d free := by
  letI := totalFixed_isEmpty_atoms data wf
  letI := totalFixed_isEmpty_edges data wf
  let state := allSelectedFreeStateEquiv data wf d free
  have freeRead : generalCutOutputState data wf Finset.univ true
      (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic Finset.univ state) =
        free := by
    rw [← allSelectedFreeStateEquiv_symm]
    exact (allSelectedFreeStateEquiv data wf d).symm_apply_apply free
  have fixedRead : generalCutOutputState data wf Finset.univ false
      (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic Finset.univ state) =
        next := by
    exact Prod.ext (funext fun edge => isEmptyElim edge)
      (funext fun atom => isEmptyElim atom)
  have recovery := recoverOriginalCutPair_read data wf Finset.univ d state
  change recoverOriginalCutPair data wf Finset.univ d
    (generalCutOutputState data wf Finset.univ true
      (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic Finset.univ state),
     generalCutOutputState data wf Finset.univ false
      (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic Finset.univ state)) =
        state at recovery
  rw [freeRead, fixedRead] at recovery
  exact recovery

/-- Actual TOTAL composition of the TWO independently constructed bottom
laws, in FREE-before-FIXED order. Q reads the complete original after BOTH
actual recoveries, and all real clocks and arbitrary infinite masses remain. -/
theorem lintegral_retained_eq_total_native_composition
    (fixedAreBottom : ∀ edge : (M).Edge,
      edge ∈ (M).fixedEndEdges → (M).IsBottomEnd edge)
    (schedule : (M).Definition73AtomLinearization)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    {d : ℕ} (epsilon : ℝ) (fixed : FixedBottomPhase d M)
    {Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed) =
      ∫⁻ free, ∫⁻ next, Q (recoverOriginalCutPair data wf Finset.univ d (free, next))
        ∂retainedFixedBottomKernel
          (generalCutOutputSchedule data wf Finset.univ false
            (originalRankWholeCutSchedule data wf Finset.univ schedule))
          (generalCutOutputBranchPresentationFamily data wf Finset.univ false
            (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
              wf.parentAcyclic Finset.univ presentations)) epsilon
          (fun edge : FixedBottomEdge (Fixed) =>
            generalCutOutputFixedParameters data wf Finset.univ d false
              (generalCutAnchoredParameters data wf Finset.univ d
                (fixedBottomToAllFixed data fixedAreBottom fixed)
                (definition73RestrictStarPhase d (Free) free.1, free.2)) ⟨edge.1.1, edge.2⟩)
        ∂retainedFixedBottomKernel
          (generalCutOutputSchedule data wf Finset.univ true
            (originalRankWholeCutSchedule data wf Finset.univ schedule))
          (generalCutOutputBranchPresentationFamily data wf Finset.univ true
            (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
              wf.parentAcyclic Finset.univ presentations)) epsilon
          (fun edge : FixedBottomEdge (Free) =>
            generalCutOutputFixedParameters data wf Finset.univ d true
              (generalCutAnchoredParameters data wf Finset.univ d
                (fixedBottomToAllFixed data fixedAreBottom fixed) 0) ⟨edge.1.1, edge.2⟩) := by
  rw [totalFree_currentBottomBoundary data wf fixedAreBottom fixed 0]
  have source := (lintegral_retainedFixedBottomKernel_total data wf
    (generalCutOutputSchedule data wf Finset.univ true
      (originalRankWholeCutSchedule data wf Finset.univ schedule)) schedule
    (generalCutOutputBranchPresentationFamily data wf Finset.univ true
      (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
        wf.parentAcyclic Finset.univ presentations)) presentations epsilon
    ((fixedPhaseEquiv data wf d).symm fixed) hQ).symm
  rw [MeasurableEquiv.apply_symm_apply] at source
  refine source.trans ?_
  apply lintegral_congr
  intro free
  rw [totalFixed_retained_eq_dirac data wf d _ _ epsilon _
    (0 : Definition73AllEdgeRealAssociatedVariables d (Fixed)), lintegral_dirac,
    recoverOriginalCutPair_total]

end

end Boltzmann.Molecule.ActualTotalBottomComposition
