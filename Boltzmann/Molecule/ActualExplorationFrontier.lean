module

public import Boltzmann.Molecule.GeneralCutReachedFreeEndpoint

/-!
# Nonduplicating endpoint routing at one actual cut


The first reverse step in the printed Proposition 9.9 exploration sends
an eligible new free endpoint to the omitted endpoint FixedCopy created
by that SAME general cut. This file proves that this routing cannot send
two distinct reached edges to the same fixed edge. It uses the literal
affected-class naming and the two endpoint cases, not phase equality or
an assumed exploration graph. Every finite eligible frontier therefore
has an injective routing to actual new fixed edges.

This is deliberately narrower than injectivity of the existing anchor
map. Several fixed copies of one affected class have the SAME chosen
anchor, so that general map is not the nonduplication invariant needed
for the paper's simultaneous energy accounting. The singleton-lowest-C
case still reads its actual incoming anchor, not an external bottom.

The remaining tree-wide step is to transport this endpoint routing
through the actual terminal edge carriers and prove that an exploration
which consumes a selected C pair once keeps a disjoint live frontier.
Original O-serial equations and fixed-normal C-pair isometries must then
be applied to the displayed original velocity labels. No contraction,
per-output energy estimate, source law, terminal exclusion or Y-volume
statement is assumed or claimed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualExplorationFrontier

open Classical Definition812OrderedCut
open RawIncidence.OvSegment AffectedSegmentPorts GeneralCutRaw
open GeneralCutLinePath GeneralCutInheritedEnds GeneralCutAnchors GeneralCutFixedData
open MoleculeData.GeneralCutData GeneralCutReachedFreeEndpoint

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "hp" => wellFormed.linePathWellFormed
local notation "ha" => wellFormed.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wellFormed selection)

/-- Literal endpoint routing on the actual named cut carrier. The copy
is index zero at a top boundary and the last original index at the
terminal selected-down boundary; its subtype proves that endpoint was
omitted. These are carrier conditions, not supplied analytic laws. -/
def EndpointRoute (reached copied : (Whole).Edge) : Prop :=
  ∃ edgeClass : AffectedOriginalClass hp selection,
    let A := affectedSelectedIndices hp ha selection edgeClass
    let nonempty := affectedSelectedIndices_nonempty hp ha selection edgeClass
    ∃ (output : Output A nonempty) (copy : AffectedFixedCopy hp ha selection edgeClass),
      reached = generalCutEdgeNaming hp ha selection
        (Sum.inr ⟨edgeClass, Sum.inl output⟩) ∧
      copied = generalCutEdgeNaming hp ha selection
        (Sum.inr ⟨edgeClass, Sum.inr copy⟩) ∧
      ((∃ boundary : TopBoundary A nonempty,
        output = Sum.inr (Sum.inl boundary) ∧ copy.val = 0) ∨
       (∃ down : SelectedDown A, output = Sum.inl down ∧
        (∀ atom ∈ A, atom.val ≤ down.val.val) ∧
        copy.val = Fin.last
          (bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length))

private theorem ordered_endpoint_output_unique {q : ℕ} (positive : 0 < q)
    (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (output₁ output₂ : Output A nonempty) (copy : Incidence.FixedCopy A)
    (first : (∃ boundary : TopBoundary A nonempty,
        output₁ = Sum.inr (Sum.inl boundary) ∧ copy.val = 0) ∨
      (∃ down : SelectedDown A, output₁ = Sum.inl down ∧
        (∀ atom ∈ A, atom.val ≤ down.val.val) ∧ copy.val = Fin.last q))
    (second : (∃ boundary : TopBoundary A nonempty,
        output₂ = Sum.inr (Sum.inl boundary) ∧ copy.val = 0) ∨
      (∃ down : SelectedDown A, output₂ = Sum.inl down ∧
        (∀ atom ∈ A, atom.val ≤ down.val.val) ∧ copy.val = Fin.last q)) :
    output₁ = output₂ := by
  rcases first with ⟨boundary₁, rfl, firstCopy⟩ | ⟨down₁, rfl, maximal₁, firstCopy⟩
  · rcases second with ⟨boundary₂, rfl, _⟩ | ⟨down₂, rfl, _, secondCopy⟩
    · exact congrArg (fun boundary => Sum.inr (Sum.inl boundary))
        (Subsingleton.elim boundary₁ boundary₂)
    · have equal : (0 : Fin (q + 1)) = Fin.last q := firstCopy.symm.trans secondCopy
      have impossible := congrArg Fin.val equal
      simp only [Fin.val_zero, Fin.val_last] at impossible
      omega
  · rcases second with ⟨boundary₂, rfl, secondCopy⟩ | ⟨down₂, rfl, maximal₂, _⟩
    · have equal : (0 : Fin (q + 1)) = Fin.last q := secondCopy.symm.trans firstCopy
      have impossible := congrArg Fin.val equal
      simp only [Fin.val_zero, Fin.val_last] at impossible
      omega
    · have le₁ := maximal₁ down₂.val down₂.property.1
      have le₂ := maximal₂ down₁.val down₁.property.1
      have sameIndex : down₁.val = down₂.val := Fin.ext (Nat.le_antisymm le₂ le₁)
      exact congrArg Sum.inl (Subtype.ext sameIndex)

/-- The actual one-cut classification supplies a route and its fixed form
for every eligible reached free edge, with no routing hypothesis. -/
theorem reached_free_has_endpoint_route
    (edge : (Whole).Edge) (free : (Whole).edgeForm edge = .nonemptyEnd .free)
    (nonoriginal : ∀ original : ↥data.incidence.endEdges,
      edge ≠ generalCutRetainedEnd hp ha selection original)
    (notInternal : ∀ (edgeClass : AffectedOriginalClass hp selection)
      (internal : InternalUnselected (affectedSelectedIndices hp ha selection edgeClass)),
      edge ≠ generalCutEdgeNaming hp ha selection
        (Sum.inr ⟨edgeClass, Sum.inl (Sum.inr (Sum.inr internal))⟩)) :
    ∃ copied : (Whole).Edge, (Whole).edgeForm copied = .nonemptyEnd .fixed ∧
      EndpointRoute data wellFormed selection edge copied := by
  obtain ⟨edgeClass, output, copy, _port, reached, _copied, _, _, endpoint, _⟩ :=
    reached_free_endpoint_cases data wellFormed selection edge free nonoriginal notInternal
  let target := generalCutEdgeNaming hp ha selection
    (Sum.inr ⟨edgeClass, Sum.inr copy⟩)
  refine ⟨target, ?_, edgeClass, output, copy, reached, rfl, ?_⟩
  · exact generalCutRaw_edgeForm_named hp ha selection
      (Sum.inr ⟨edgeClass, Sum.inr copy⟩)
  · rcases endpoint with ⟨boundary, named, endpointIndex, _⟩ |
      ⟨down, named, maximal, endpointIndex, _⟩
    · exact Or.inl ⟨boundary, named, endpointIndex⟩
    · exact Or.inr ⟨down, named, maximal, endpointIndex⟩

/-- Distinct eligible reached edges cannot charge the same endpoint fixed
copy. The proof compares actual class/copy names, not their anchors. -/
theorem endpoint_route_left_unique
    {first second copied : (Whole).Edge}
    (firstRoute : EndpointRoute data wellFormed selection first copied)
    (secondRoute : EndpointRoute data wellFormed selection second copied) :
    first = second := by
  obtain ⟨class₁, output₁, copy₁, firstRead, firstCopy, firstEndpoint⟩ := firstRoute
  obtain ⟨class₂, output₂, copy₂, secondRead, secondCopy, secondEndpoint⟩ := secondRoute
  have tagged := Sum.inr.inj ((generalCutEdgeNaming hp ha selection).injective
    (firstCopy.symm.trans secondCopy))
  have sameClass : class₁ = class₂ := congrArg Sigma.fst tagged
  subst class₂
  have sameLocal := eq_of_heq (Sigma.mk.inj tagged).2
  have sameCopy : copy₁ = copy₂ := Sum.inr.inj sameLocal
  subst copy₂
  have sameOutput := ordered_endpoint_output_unique
    (affectedOriginalBondCount_positive hp ha selection class₁)
    (affectedSelectedIndices hp ha selection class₁)
    (affectedSelectedIndices_nonempty hp ha selection class₁)
    output₁ output₂ copy₁ firstEndpoint secondEndpoint
  exact firstRead.trans ((congrArg (fun output => generalCutEdgeNaming hp ha selection
    (Sum.inr ⟨class₁, Sum.inl output⟩)) sameOutput).trans secondRead.symm)

/-- Every finite eligible one-cut frontier has a constructed injective
map into the actual fixed-edge carrier. This is a simultaneous carrier
nonduplication statement, not independent scalar bounds per output. -/
theorem exists_injective_endpoint_frontier
    (frontier : Finset (Whole).Edge)
    (free : ∀ edge ∈ frontier, (Whole).edgeForm edge = .nonemptyEnd .free)
    (nonoriginal : ∀ edge ∈ frontier, ∀ original : ↥data.incidence.endEdges,
      edge ≠ generalCutRetainedEnd hp ha selection original)
    (notInternal : ∀ edge ∈ frontier, ∀ (edgeClass : AffectedOriginalClass hp selection)
      (internal : InternalUnselected (affectedSelectedIndices hp ha selection edgeClass)),
      edge ≠ generalCutEdgeNaming hp ha selection
        (Sum.inr ⟨edgeClass, Sum.inl (Sum.inr (Sum.inr internal))⟩)) :
    ∃ route : ↥frontier → Definition73FixedEdge Whole,
      Function.Injective route ∧
      ∀ edge : ↥frontier, EndpointRoute data wellFormed selection edge.val (route edge).val := by
  classical
  have existsRoute (edge : ↥frontier) :
      ∃ copied : Definition73FixedEdge Whole,
        EndpointRoute data wellFormed selection edge.val copied.val := by
    obtain ⟨copied, fixedForm, routed⟩ := reached_free_has_endpoint_route
      data wellFormed selection edge.val (free edge.val edge.property)
      (nonoriginal edge.val edge.property) (notInternal edge.val edge.property)
    exact ⟨⟨copied, ((Whole).mem_fixedEndEdges copied).mpr fixedForm⟩, routed⟩
  choose route routed using existsRoute
  refine ⟨route, ?_, routed⟩
  intro first second same
  apply Subtype.ext
  apply endpoint_route_left_unique data wellFormed selection (routed first)
  rw [same]
  exact routed second

end

end Boltzmann.Molecule.ActualExplorationFrontier
