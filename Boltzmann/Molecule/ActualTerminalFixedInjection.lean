module

public import Boltzmann.Molecule.ActualExplorationFrontier
public import Boltzmann.Molecule.Definition818ActualTerminalRetainedFixed
public import Mathlib.Data.Sum.Basic

/-!
# Distinct retained fixed edges have distinct actual terminal positions


The existing terminalRetainedFixed map is injective on its literal
original fixed-edge carrier. The proof follows the actual carrier maps:
the leaf fixed-edge equivalence, inherited original summand, whole-cut
fixed-edge equivalence, free/fixed output partition, and the two recursive
terminal routings. It does not use phase assignments to separate edges.

Consequently a finite eligible endpoint frontier at one actual cut has
an injective routing to actual terminal fixed positions in its fixed
subtree. Each location is explicitly the retained createdFixedOutput of
the SAME affected class and endpoint copy supplied by the one-cut route.
All terminal components remain, including atom-free/empty components;
there is no fullness, atom-kind, source or phase premise.

This transports fixed-edge nonduplication through all later cuts. It
does not identify fixed copies with independent integrated coordinates,
make the shared anchor map injective, or prove the still separate
consume-once C-pair/global exploration contraction invariant.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalFixedInjection

open Classical ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalRetainedFixed ActualComponentFixedPartition ActualCreatedFixedOrigin
open ActualExplorationFrontier
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOrderedCoordinates
open RawIncidence.OvSegment GeneralCutFixedData AffectedSegmentPorts GeneralCutRaw

noncomputable section

/-- Inherited fixed edges remain distinct in the full actual terminal
fixed-edge sigma, including after arbitrary later free/fixed cuts. -/
theorem terminalRetainedFixed_injective
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) :
    Function.Injective (terminalRetainedFixed tree) := by
  induction tree with
  | leaf data wellFormed =>
      exact (fixedSigmaEquiv data wellFormed).symm.injective
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      let inherited := fun edge : Definition73FixedEdge data.incidence =>
        (generalCutOutputFixedSumEquiv data wellFormed selection).symm
          ((generalCutFixedEdgeEquiv wellFormed.linePathWellFormed
            wellFormed.parentAcyclic selection).symm (Sum.inl edge))
      have inheritedInjective : Function.Injective inherited :=
        (generalCutOutputFixedSumEquiv data wellFormed selection).symm.injective.comp
          ((generalCutFixedEdgeEquiv wellFormed.linePathWellFormed
            wellFormed.parentAcyclic selection).symm.injective.comp Sum.inl_injective)
      let distribute := Equiv.sumSigmaDistrib
        (α := TerminalComponent free) (β := TerminalComponent fixed)
        (fun terminal : TerminalComponent free ⊕ TerminalComponent fixed =>
          Definition73FixedEdge
            (terminalData (.cut selection free fixed) terminal).incidence)
      let assembled := fun edge : Definition73FixedEdge data.incidence =>
        distribute.symm
          (Sum.map (terminalRetainedFixed free) (terminalRetainedFixed fixed)
            (inherited edge))
      have assembledInjective : Function.Injective assembled :=
        distribute.symm.injective.comp
          ((Sum.map_injective.mpr ⟨ihFree, ihFixed⟩).comp inheritedInjective)
      have actual (edge : Definition73FixedEdge data.incidence) :
          terminalRetainedFixed (.cut selection free fixed) edge = assembled edge := by
        rw [terminalRetainedFixed_cut]
        dsimp only [assembled, inherited]
        cases (generalCutOutputFixedSumEquiv data wellFormed selection).symm
          ((generalCutFixedEdgeEquiv wellFormed.linePathWellFormed
            wellFormed.parentAcyclic selection).symm (Sum.inl edge)) <;> rfl
      intro first second same
      exact assembledInjective ((actual first).symm.trans (same.trans (actual second)))

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "hp" => wellFormed.linePathWellFormed
local notation "ha" => wellFormed.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wellFormed selection)

private theorem endpoint_route_has_created_output
    {reached copied : (Whole).Edge}
    (route : EndpointRoute data wellFormed selection reached copied) :
    ∃ (edgeClass : AffectedOriginalClass hp selection)
      (copy : AffectedFixedCopy hp ha selection edgeClass),
      (generalCutOutputFixedEdge data wellFormed selection false
        (createdFixedOutput data wellFormed selection edgeClass copy)).val = copied := by
  obtain ⟨edgeClass, _output, copy, _reached, copiedRead, _endpoint⟩ := route
  refine ⟨edgeClass, copy, ?_⟩
  rw [createdFixedOutput_whole, generalCutFixedEdgeEquiv_symm_new_val]
  exact copiedRead.symm

/-- An eligible one-cut frontier injects into the fixed subtree's actual
terminal fixed positions. The statement retains the affected class,
endpoint copy and exact retained location for each original frontier
edge; injectivity is derived from carrier routing, not assumed. -/
theorem exists_injective_terminal_endpoint_frontier
    (fixed : CutTree (generalCutOutputData data wellFormed selection false)
      (generalCutOutputData_wellFormed data wellFormed selection false))
    (frontier : Finset (Whole).Edge)
    (free : ∀ edge ∈ frontier, (Whole).edgeForm edge = .nonemptyEnd .free)
    (nonoriginal : ∀ edge ∈ frontier, ∀ original : ↥data.incidence.endEdges,
      edge ≠ GeneralCutInheritedEnds.generalCutRetainedEnd hp ha selection original)
    (notInternal : ∀ edge ∈ frontier, ∀ (edgeClass : AffectedOriginalClass hp selection)
      (internal : Definition812OrderedCut.InternalUnselected
        (GeneralCutAnchors.affectedSelectedIndices hp ha selection edgeClass)),
      edge ≠ generalCutEdgeNaming hp ha selection
        (Sum.inr ⟨edgeClass, Sum.inl (Sum.inr (Sum.inr internal))⟩)) :
    ∃ located : ↥frontier → (Σ terminal : TerminalComponent fixed,
        Definition73FixedEdge (terminalData fixed terminal).incidence),
      Function.Injective located ∧
      ∀ edge : ↥frontier,
        ∃ (edgeClass : AffectedOriginalClass hp selection)
          (copy : AffectedFixedCopy hp ha selection edgeClass),
          EndpointRoute data wellFormed selection edge.val
            (generalCutOutputFixedEdge data wellFormed selection false
              (createdFixedOutput data wellFormed selection edgeClass copy)).val ∧
          located edge = terminalRetainedFixed fixed
            (createdFixedOutput data wellFormed selection edgeClass copy) := by
  classical
  have hasBlock (edge : ↥frontier) :
      ∃ block : Σ edgeClass : AffectedOriginalClass hp selection,
          AffectedFixedCopy hp ha selection edgeClass,
        EndpointRoute data wellFormed selection edge.val
          (generalCutOutputFixedEdge data wellFormed selection false
            (createdFixedOutput data wellFormed selection block.1 block.2)).val := by
    obtain ⟨copied, _fixedForm, route⟩ := reached_free_has_endpoint_route
      data wellFormed selection edge.val (free edge.val edge.property)
      (nonoriginal edge.val edge.property) (notInternal edge.val edge.property)
    obtain ⟨edgeClass, copy, readback⟩ := endpoint_route_has_created_output
      data wellFormed selection route
    refine ⟨⟨edgeClass, copy⟩, ?_⟩
    rw [readback]
    exact route
  choose block routed using hasBlock
  let native := fun edge : ↥frontier =>
    createdFixedOutput data wellFormed selection (block edge).1 (block edge).2
  let located := fun edge : ↥frontier => terminalRetainedFixed fixed (native edge)
  refine ⟨located, ?_, ?_⟩
  · intro first second same
    have nativeEqual : native first = native second :=
      terminalRetainedFixed_injective fixed same
    have wholeEqual := congrArg
      (fun edge => (generalCutOutputFixedEdge data wellFormed selection false edge).val)
      nativeEqual
    apply Subtype.ext
    apply endpoint_route_left_unique data wellFormed selection (routed first)
    change EndpointRoute data wellFormed selection second.val
      (generalCutOutputFixedEdge data wellFormed selection false (native first)).val
    rw [wholeEqual]
    exact routed second
  · intro edge
    exact ⟨(block edge).1, (block edge).2, routed edge, rfl⟩

end

end Boltzmann.Molecule.ActualTerminalFixedInjection
