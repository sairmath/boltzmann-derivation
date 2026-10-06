module

public import Boltzmann.Molecule.ActualEmptyFixedReadback
public import Boltzmann.Molecule.Definition812GeneralCutAnchoredIntegral
public import Boltzmann.Molecule.RetainedBottomIsoSource
public import Boltzmann.Molecule.RetainedBottomStarFiber

/-!
# Actual empty-cut inherited fixed-bottom boundary

The empty selection has no affected original segment. Its actual fixed
output therefore retains every supplied original fixed phase independently
of EVERY actual free STAR/time tuple. The orientation-neutral actual state
reader identifies these inherited coordinates with the SAME emptyFixedIso;
the fixed-bottom coordinate equivalence is the one used by the independent
retained-bottom source transport, not a newly chosen boundary map.

Bottom-only fixed ends on the output are derived from that actual incidence
isomorphism. No source, AE, contact, all-C, fullness, smallness, positivity,
mass or alignment premise is used. This is only the empty-selection current
boundary bridge, not a kernel identity or a general bottom cut theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualEmptyBottomBoundary

open Classical
open RawIncidence.OvSegment
open AffectedSegmentPorts GeneralCutPhaseReader GeneralCutOriginalFactors GeneralCutFixedData
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutOutputVolume
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral
open ActualEmptyFixedOutputEquiv ActualEmptyFixedReadback
open RetainedFixedBottomDisintegration RetainedBottomIsoSource RetainedBottomStarFiber

noncomputable section

private theorem no_affected_empty {M : RawIncidence}
    (path : M.LinePathWellFormed) (edgeClass : AffectedOriginalClass path ∅) : False := by
  obtain ⟨atom, _, selected⟩ := edgeClass.property.1
  exact Finset.notMem_empty atom selected

/-- Every actual fixed-output fixed end is bottom, using the existing
empty-cut incidence isomorphism and the ORIGINAL bottom-only hypothesis. -/
theorem emptyFixed_fixedEndsAreBottom
    (data : MoleculeData) (wf : data.WellFormed)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (fixedAreBottom : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsBottomEnd edge) :
    ∀ edge : (generalCutOutputData data wf ∅ false).incidence.Edge,
      edge ∈ (generalCutOutputData data wf ∅ false).incidence.fixedEndEdges →
        (generalCutOutputData data wf ∅ false).incidence.IsBottomEnd edge := by
  intro edge fixed
  apply ((emptyFixedIso data wf noEmpty).isBottomEnd_iff edge).mp
  exact fixedAreBottom _
    ((FixedTopIsoVolume.fixed_mem_map (emptyFixedIso data wf noEmpty) edge).mpr fixed)

private theorem empty_allFixed_source
    (data : MoleculeData) (wf : data.WellFormed) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (outer : Definition73RealAssociatedVariables d
      (generalCutOutputData data wf ∅ true).incidence) :
    generalCutOutputFixedParameters data wf ∅ d false
        (generalCutAnchoredParameters data wf ∅ d
          (definition73RestrictFixedPhase d data.incidence state.1) outer) =
      definition73RestrictFixedPhase d (generalCutOutputData data wf ∅ false).incidence
        (generalCutOutputState data wf ∅ false
          (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic ∅ state)).1 := by
  funext edge
  change generalCutFixedPhaseFromFree data wf ∅ d
      (definition73RestrictFixedPhase d data.incidence state.1) outer.1
      (generalCutOutputFixedEdge data wf ∅ false edge) =
    (generalCutOutputState data wf ∅ false
      (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic ∅ state)).1 edge.val
  rw [generalCutOutputState_phase]
  change _ = generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic ∅ d state.1
    (generalCutOutputFixedEdge data wf ∅ false edge).val
  rw [← generalCutFixedPhaseFromFree_phaseReader data wf ∅ d state.1
    (generalCutOutputFixedEdge data wf ∅ false edge)]
  unfold generalCutFixedPhaseFromFree
  cases decoded : generalCutFixedEdgeEquiv wf.linePathWellFormed wf.parentAcyclic ∅
      (generalCutOutputFixedEdge data wf ∅ false edge) with
  | inl original => rfl
  | inr block => exact False.elim (no_affected_empty wf.linePathWellFormed block.1)

private theorem fixedBottomReader_transport {M N : RawIncidence}
    (iso : RawIncidenceIso M N) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    fixedBottomReader (iso.definition73RealStateMeasurableEquiv d state) =
      fixedPhaseEquiv iso d (fixedBottomReader state) := by
  funext edge
  obtain ⟨original, rfl⟩ := (fixedEdgeEquiv iso).surjective edge
  change (iso.definition73RealStateMeasurableEquiv d state).1 (iso.edgeEquiv original.1.1) =
    (MeasurableEquiv.piCongrLeft (fun _ : FixedBottomEdge N => PhasePoint d)
      (fixedEdgeEquiv iso) (fixedBottomReader state)) (fixedEdgeEquiv iso original)
  rw [iso.definition73RealStateMeasurableEquiv_phase,
    MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

private def fixedBottomSeed {M : RawIncidence} {d : ℕ}
    (fixed : FixedBottomPhase d M) : Definition73AllEdgeRealAssociatedVariables d M :=
  (fun edge => if h : M.IsBottomEnd edge ∧ edge ∈ M.fixedEndEdges then
    fixed ⟨⟨edge, h.1⟩, h.2⟩ else 0, fun _ => 0)

private theorem fixedBottomSeed_reader {M : RawIncidence} {d : ℕ}
    (fixed : FixedBottomPhase d M) : fixedBottomReader (fixedBottomSeed fixed) = fixed := by
  funext edge
  change (if h : M.IsBottomEnd edge.1.1 ∧ edge.1.1 ∈ M.fixedEndEdges then
    fixed ⟨⟨edge.1.1, h.1⟩, h.2⟩ else 0) = fixed edge
  rw [dite_eq_left ⟨edge.1.property, edge.property⟩]

/-- At EVERY supplied original fixed-bottom tuple and EVERY actual outer
STAR/time tuple, the inherited ALL-fixed boundary is precisely the expansion
of the SAME actual incidence-isomorphism fixed-bottom transport. -/
theorem emptyFixed_currentAllFixedBoundary
    (data : MoleculeData) (wf : data.WellFormed)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (fixedAreBottom : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsBottomEnd edge)
    {d : ℕ} (fixed : FixedBottomPhase d data.incidence)
    (outer : Definition73RealAssociatedVariables d
      (generalCutOutputData data wf ∅ true).incidence) :
    generalCutOutputFixedParameters data wf ∅ d false
        (generalCutAnchoredParameters data wf ∅ d
          (fixedBottomToAllFixed data fixedAreBottom fixed) outer) =
      fixedBottomToAllFixed (generalCutOutputData data wf ∅ false)
        (emptyFixed_fixedEndsAreBottom data wf noEmpty fixedAreBottom)
        (fixedPhaseEquiv (emptyFixedIso data wf noEmpty).symm d fixed) := by
  let state : Definition73AllEdgeRealAssociatedVariables d data.incidence :=
    fixedBottomSeed fixed
  have supplied : fixedBottomReader state = fixed := fixedBottomSeed_reader fixed
  have allFixed : definition73RestrictFixedPhase d data.incidence state.1 =
      fixedBottomToAllFixed data fixedAreBottom fixed := by
    rw [← fixedBottomToAllFixed_readback data fixedAreBottom state, supplied]
  rw [← allFixed, empty_allFixed_source data wf state outer,
    emptyFixed_actualState data wf noEmpty state,
    ← fixedBottomToAllFixed_readback (generalCutOutputData data wf ∅ false)
      (emptyFixed_fixedEndsAreBottom data wf noEmpty fixedAreBottom),
    fixedBottomReader_transport, supplied]

end

end Boltzmann.Molecule.ActualEmptyBottomBoundary
