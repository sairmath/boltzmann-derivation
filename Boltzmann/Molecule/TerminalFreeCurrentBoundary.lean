module

public import Boltzmann.Molecule.Definition814TerminalFreeFixedBoundary
public import Boltzmann.Molecule.Definition812GeneralCutFreeFixedParameters

/-!
# The same inherited current boundary for the terminal free output

The generic actual free-output boundary reader agrees pointwise with the
terminal free fixed-top restriction, for every supplied original fixed
tuple and every supplied actual free raw state. The generic inherited-free
parameter theorem removes dependence on that raw state. A raw seed then
combines the actual source readback with the terminal inherited-top reader.

No source law, support, almost-everywhere, contact, no-empty-edge, all-C,
dimension, epsilon, or normalization premise is used. The selection is the
literal singleton of the last atom in the supplied schedule.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TerminalFreeCurrentBoundary

open Classical
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open GeneralCutFreeFixedParameters
open RetainedFixedTopDisintegration TerminalCutTopCoordinates TerminalFreeFixedBoundary

noncomputable section

private theorem free_boundary_independent
    (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom)
    (fixedAreTop : ∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges →
      data.incidence.IsTopEnd edge)
    {d : ℕ} (fixed : FixedTopPhase d data.incidence)
    (first second : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf selection true).incidence) :
    outputFixedTopFromFreeState data wf selection true fixedAreTop fixed first =
      outputFixedTopFromFreeState data wf selection true fixedAreTop fixed second := by
  funext edge
  let fixedEdge : Definition73FixedEdge
      (generalCutOutputData data wf selection true).incidence :=
    ⟨edge.val.val, edge.property⟩
  have firstRead := congrFun
    (generalCutOutputFixedParameters_anchored_free data wf selection d
      (fixedTopToAllFixed data fixedAreTop fixed)
      (definition73RestrictStarPhase d _ first.1, first.2)) fixedEdge
  have secondRead := congrFun
    (generalCutOutputFixedParameters_anchored_free data wf selection d
      (fixedTopToAllFixed data fixedAreTop fixed)
      (definition73RestrictStarPhase d _ second.1, second.2)) fixedEdge
  exact firstRead.trans secondRead.symm

private def fixedTopSeed {M : RawIncidence} {d : ℕ}
    (fixed : FixedTopPhase d M) : Definition73AllEdgeRealAssociatedVariables d M :=
  (fun edge => if h : M.IsTopEnd edge ∧ edge ∈ M.fixedEndEdges then
    fixed ⟨⟨edge, h.1⟩, h.2⟩ else 0, fun _ => 0)

private theorem fixedTopSeed_reader {M : RawIncidence} {d : ℕ}
    (fixed : FixedTopPhase d M) : fixedTopReader (fixedTopSeed fixed) = fixed := by
  funext edge
  change (if h : M.IsTopEnd edge.1.1 ∧ edge.1.1 ∈ M.fixedEndEdges then
    fixed ⟨⟨edge.1.1, h.1⟩, h.2⟩ else 0) = fixed edge
  rw [dite_eq_left ⟨edge.1.property, edge.property⟩]

/-- Every actual free raw state gives the SAME terminal inherited fixed-top
tuple at every original supplied fixed tuple, before imposing any law. -/
theorem terminalFree_currentBoundary
    (data : MoleculeData) (wf : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization)
    (last : Fin data.incidence.atomCount)
    (hlast : last.val + 1 = data.incidence.atomCount)
    (fixedAreTop : ∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges →
      data.incidence.IsTopEnd edge)
    {d : ℕ} (fixed : FixedTopPhase d data.incidence)
    (free : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf {schedule.atomAt last} true).incidence) :
    outputFixedTopFromFreeState data wf {schedule.atomAt last} true
        fixedAreTop fixed free =
      terminalFreeFixedTop data wf schedule last hlast fixed := by
  let state : Definition73AllEdgeRealAssociatedVariables d data.incidence := fixedTopSeed fixed
  let actualFree := generalCutOutputState data wf {schedule.atomAt last} true
    (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic {schedule.atomAt last} state)
  have supplied : fixedTopReader state = fixed := fixedTopSeed_reader fixed
  calc
    outputFixedTopFromFreeState data wf {schedule.atomAt last} true fixedAreTop fixed free =
        outputFixedTopFromFreeState data wf {schedule.atomAt last} true
          fixedAreTop fixed actualFree :=
      free_boundary_independent data wf {schedule.atomAt last}
        fixedAreTop fixed free actualFree
    _ = fixedTopReader (generalCutOutputState data wf {schedule.atomAt last} true
        (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic
          {schedule.atomAt last} state)) := by
      rw [← supplied]
      exact outputFixedTopFromFreeState_source data wf {schedule.atomAt last} true
        fixedAreTop state
    _ = terminalFreeFixedTop data wf schedule last hlast fixed := by
      rw [terminalFreeFixedTop_readback data wf schedule last hlast, supplied]

end

end Boltzmann.Molecule.TerminalFreeCurrentBoundary
