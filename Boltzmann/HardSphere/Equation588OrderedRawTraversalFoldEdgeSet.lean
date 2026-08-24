import Boltzmann.HardSphere.Equation588OrderedRawTraversalFold
import Boltzmann.Molecule.LineTraversalEndpointPosition

/-!
# Equation (5.88): edge set of the ordered raw traversal fold

This module identifies the edge finset of the right-associated ordered raw
traversal fold with the finset of the concatenated complete chosen source-
segment edge lists.  The recursive proof uses the exact splice edge-list law,
the lower-top and upper-incoming bridge identities, and pointwise list
membership; it does not infer any termwise fact from a length or cardinality.

As a consequence, every edge of the fold lies in the exact candidate raw
fiber of its encoded pushout-line owner.  This module does not prove fold edge
nodup, atom-list properties, reverse owner-fiber coverage,
`LinePathWellFormed`, layer or molecule data, or equation (5.88).
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
variable
  (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
variable (owner : Equation588PushoutLine sequence)

/-- Concatenation of the complete chosen raw source-segment edge lists over
an attached occurrence-index list.  Endpoint duplicates remain in this list;
the traversal fold removes only their repeated positions. -/
def equation588ChosenSourceSegmentRawEdgeLists
    (indices : List (Equation588NonemptyOccurrenceIndex sequence owner)) :
    List (equation588CandidateRawIncidence sequence).Edge :=
  indices.flatMap
    (fun index => (equation588ChosenSourceSegmentRawWalk
      sequence owner index).edges)

/-- The right-associated traversal fold has exactly the same edge finset as
the concatenation of all complete chosen source-segment raw edge lists. -/
theorem equation588OrderedRawTraversalFold_edges_toFinset
    (before : List (Equation588NonemptyOccurrenceIndex sequence owner))
    (head : Equation588NonemptyOccurrenceIndex sequence owner)
    (tail : List (Equation588NonemptyOccurrenceIndex sequence owner))
    (whole : equation588OrderedNonemptyOccurrenceIndicesAttached sequence owner =
      before ++ head :: tail) :
    (equation588OrderedRawTraversalFold
      sequence owner before head tail whole).edges.toFinset =
      (equation588ChosenSourceSegmentRawEdgeLists
        sequence owner (head :: tail)).toFinset := by
  induction tail generalizing before head with
  | nil =>
      simp [equation588OrderedRawTraversalFold,
        equation588ChosenSourceSegmentRawEdgeLists,
        equation588ChosenSourceSegmentRawWalk]
      rfl
  | cons upper rest ih =>
      let adjacentBase := equation588AdjacentAttached_map_val
        sequence owner before rest head upper whole
      let pair := equation588AdjacentSourceSegmentPairOfAttached
        sequence owner before rest head upper whole
      have suffixWhole :
          equation588OrderedNonemptyOccurrenceIndicesAttached sequence owner =
            (before ++ [head]) ++ upper :: rest := by
        simpa [List.append_assoc] using whole
      have suffixExact := ih (before ++ [head]) upper suffixWhole
      have lowerTopEq :
          Equation588ChosenSourceSegmentTop sequence owner head =
            equation588CandidateRawCompressionBondEdge
              (equation588OrderedAdjacentCompressionBond sequence owner
                (before.map Subtype.val) (rest.map Subtype.val)
                head.1 upper.1 adjacentBase) := by
        exact equation588OrderedAdjacentLowerSegment_top_target_eq_bridge
          sequence owner (before.map Subtype.val) (rest.map Subtype.val)
          head.1 upper.1 adjacentBase pair.lowerSegment
      have upperIncomingEq :
          Equation588ChosenSourceSegmentIncoming sequence owner upper =
            equation588CandidateRawCompressionBondEdge
              (equation588OrderedAdjacentCompressionBond sequence owner
                (before.map Subtype.val) (rest.map Subtype.val)
                head.1 upper.1 adjacentBase) := by
        exact equation588OrderedAdjacentUpperSegment_incoming_target_eq_bridge
          sequence owner (before.map Subtype.val) (rest.map Subtype.val)
          head.1 upper.1 adjacentBase pair.upperSegment
      ext rawEdge
      rw [List.mem_toFinset, List.mem_toFinset]
      simp only [equation588OrderedRawTraversalFold,
        RawIncidence.LineTraversal.splice_edges,
        equation588ChosenSourceSegmentRawEdgeLists, List.flatMap_cons,
        List.mem_append, List.mem_cons]
      constructor
      · rintro (lowerPrefixMember | bridgeOrSuffixMember)
        · left
          rw [RawIncidence.LineTraversal.edges_eq_edgesBeforeTop_append_top]
          exact List.mem_append_left _ lowerPrefixMember
        · rcases bridgeOrSuffixMember with bridgeEqual | suffixTailMember
          · left
            rw [RawIncidence.LineTraversal.edges_eq_edgesBeforeTop_append_top,
              List.mem_append, List.mem_singleton]
            exact Or.inr (bridgeEqual.trans lowerTopEq.symm)
          · right
            have suffixMember : rawEdge ∈
                (equation588OrderedRawTraversalFold sequence owner
                  (before ++ [head]) upper rest suffixWhole).edges := by
              rw [RawIncidence.LineTraversal.edges_eq_incoming_cons_tail]
              rw [List.mem_cons]
              exact Or.inr suffixTailMember
            have suffixFinsetMember : rawEdge ∈
                (equation588OrderedRawTraversalFold sequence owner
                  (before ++ [head]) upper rest suffixWhole).edges.toFinset := by
              simpa using suffixMember
            rw [suffixExact] at suffixFinsetMember
            have suffixListMember : rawEdge ∈
                equation588ChosenSourceSegmentRawEdgeLists
                  sequence owner (upper :: rest) := by
              simpa using suffixFinsetMember
            simpa only [equation588ChosenSourceSegmentRawEdgeLists,
              List.flatMap_cons, List.mem_append] using suffixListMember
      · rintro (lowerMember | upperOrRestMember)
        · rw [RawIncidence.LineTraversal.edges_eq_edgesBeforeTop_append_top,
            List.mem_append, List.mem_singleton] at lowerMember
          rcases lowerMember with lowerPrefixMember | lowerTopEqual
          · exact Or.inl lowerPrefixMember
          · exact Or.inr (Or.inl (lowerTopEqual.trans lowerTopEq))
        · have suffixListMember : rawEdge ∈
              equation588ChosenSourceSegmentRawEdgeLists
                sequence owner (upper :: rest) := by
            simpa only [equation588ChosenSourceSegmentRawEdgeLists,
              List.flatMap_cons, List.mem_append] using upperOrRestMember
          have suffixFinsetMember : rawEdge ∈
              (equation588ChosenSourceSegmentRawEdgeLists
                sequence owner (upper :: rest)).toFinset := by
            simpa using suffixListMember
          rw [← suffixExact] at suffixFinsetMember
          have suffixMember : rawEdge ∈
              (equation588OrderedRawTraversalFold sequence owner
                (before ++ [head]) upper rest suffixWhole).edges := by
            simpa using suffixFinsetMember
          rw [RawIncidence.LineTraversal.edges_eq_incoming_cons_tail,
            List.mem_cons] at suffixMember
          rcases suffixMember with upperIncomingEqual | suffixTailMember
          · exact Or.inr (Or.inl
              (upperIncomingEqual.trans upperIncomingEq))
          · exact Or.inr (Or.inr suffixTailMember)

/-- An edge occurs in the ordered fold exactly when it occurs in one of the
complete chosen source-segment walks indexed by the folded suffix. -/
theorem equation588OrderedRawTraversalFold_edge_mem_iff_exists_chosenSourceSegment
    (before : List (Equation588NonemptyOccurrenceIndex sequence owner))
    (head : Equation588NonemptyOccurrenceIndex sequence owner)
    (tail : List (Equation588NonemptyOccurrenceIndex sequence owner))
    (whole : equation588OrderedNonemptyOccurrenceIndicesAttached sequence owner =
      before ++ head :: tail)
    (rawEdge : (equation588CandidateRawIncidence sequence).Edge) :
    rawEdge ∈ (equation588OrderedRawTraversalFold
        sequence owner before head tail whole).edges ↔
      ∃ index ∈ head :: tail,
        rawEdge ∈
          (equation588ChosenSourceSegmentRawWalk sequence owner index).edges := by
  rw [← List.mem_toFinset,
    equation588OrderedRawTraversalFold_edges_toFinset
      sequence owner before head tail whole,
    List.mem_toFinset, equation588ChosenSourceSegmentRawEdgeLists,
    List.mem_flatMap]

/-- Every edge of the iterated raw traversal fold lies in the exact encoded
owner fiber. -/
theorem equation588OrderedRawTraversalFold_edge_mem_ownerFiber
    (before : List (Equation588NonemptyOccurrenceIndex sequence owner))
    (head : Equation588NonemptyOccurrenceIndex sequence owner)
    (tail : List (Equation588NonemptyOccurrenceIndex sequence owner))
    (whole : equation588OrderedNonemptyOccurrenceIndicesAttached sequence owner =
      before ++ head :: tail)
    (rawEdge : (equation588CandidateRawIncidence sequence).Edge)
    (member : rawEdge ∈
      (equation588OrderedRawTraversalFold
        sequence owner before head tail whole).edges) :
    rawEdge ∈ (equation588CandidateRawIncidence sequence).edgesOfLine
      (equation588PushoutLineEquivIdentity sequence owner) := by
  rcases
      (equation588OrderedRawTraversalFold_edge_mem_iff_exists_chosenSourceSegment
        sequence owner before head tail whole rawEdge).mp member with
    ⟨index, _indexMember, edgeMember⟩
  exact (equation588ChosenSourceSegmentData sequence owner index)
    |>.raw_edge_mem_ownerFiber sequence owner rawEdge edgeMember

end

end Boltzmann.HardSphere
