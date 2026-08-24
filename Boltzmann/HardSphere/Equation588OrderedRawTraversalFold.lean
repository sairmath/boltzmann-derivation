import Boltzmann.HardSphere.Equation588CandidateSourceEdgeOwner
import Boltzmann.HardSphere.Equation588CandidateSourceAtomDisjointness
import Boltzmann.HardSphere.Equation588OrderedAdjacentSourceTraversalSplice

/-!
# Equation (5.88): attached nonempty source segments and ordered raw fold

This module attaches the pointwise nonemptiness proof to every index in the
exact increasing list of nonempty occurrences of one pushout line.  Forgetting
those proof fields recovers the established base-index list exactly, while
nodup, strict order, and nonemptiness of the list are retained without any
aggregate-to-term inference.

Each attached index receives one fixed exact source traversal and its lifted
candidate raw segment.  A right-associated dependent fold then splices the
fixed segments in increasing order.  Every recursive step retains the exact
prefix decomposition that names its adjacent compression bond, and uses the
registered `ParentVia` orientation and line-owner equalities.

The fold is construction data only.  This module proves pointwise nodup and
owner-fiber inclusion for the chosen individual segments, but does not prove
nodup or exact raw edge-fiber coverage for the complete fold,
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

/-- One exact occurrence index together with its pointwise nonemptiness. -/
abbrev Equation588NonemptyOccurrenceIndex :=
  {index : Equation588PushoutLineOccurrenceIndex sequence owner //
    Equation588PushoutLineOccurrenceIndexIsNonempty
      sequence owner index}

/-- The literal source occurrence decoded through the inverse occurrence/index
equivalence from a nonempty occurrence index. -/
abbrev Equation588OccurrenceOfNonemptyIndex
    (index : Equation588NonemptyOccurrenceIndex sequence owner) :
    Equation588PushoutLineOccurrence sequence owner :=
  Equation588OccurrenceOfIndex sequence owner index.1

/-- The increasing base-index list lifted pointwise to the carrier that
retains exact nonemptiness. -/
def equation588OrderedNonemptyOccurrenceIndicesAttached :
    List (Equation588NonemptyOccurrenceIndex sequence owner) :=
  (equation588OrderedNonemptyOccurrenceIndices sequence owner).attach.map
    (fun member =>
      ⟨member.1,
        (equation588OrderedNonemptyOccurrenceIndices_mem_iff
          sequence owner member.1).mp member.2⟩)

/-- Forgetting the pointwise nonemptiness witnesses recovers the established
ordered base-index list exactly. -/
theorem equation588OrderedNonemptyOccurrenceIndicesAttached_map_val :
    (equation588OrderedNonemptyOccurrenceIndicesAttached sequence owner).map
        Subtype.val =
      equation588OrderedNonemptyOccurrenceIndices sequence owner := by
  rw [equation588OrderedNonemptyOccurrenceIndicesAttached, List.map_map]
  change
    (equation588OrderedNonemptyOccurrenceIndices sequence owner).attach.map
        Subtype.val =
      equation588OrderedNonemptyOccurrenceIndices sequence owner
  exact List.attach_map_subtype_val _

/-- The attached nonempty-index list has no repetitions. -/
theorem equation588OrderedNonemptyOccurrenceIndicesAttached_nodup :
    (equation588OrderedNonemptyOccurrenceIndicesAttached sequence owner).Nodup := by
  apply List.Nodup.of_map Subtype.val
  rw [equation588OrderedNonemptyOccurrenceIndicesAttached_map_val]
  exact equation588OrderedNonemptyOccurrenceIndices_nodup sequence owner

/-- The attached nonempty indices retain the established strict order after
forgetting only their proof fields. -/
theorem equation588OrderedNonemptyOccurrenceIndicesAttached_pairwise_lt :
    (equation588OrderedNonemptyOccurrenceIndicesAttached sequence owner).Pairwise
      (fun first second => first.1 < second.1) := by
  have mapped :
      ((equation588OrderedNonemptyOccurrenceIndicesAttached sequence owner).map
        Subtype.val).Pairwise (fun first second => first < second) := by
    rw [equation588OrderedNonemptyOccurrenceIndicesAttached_map_val]
    exact equation588OrderedNonemptyOccurrenceIndices_pairwise_lt
      sequence owner
  simpa only [List.pairwise_map] using mapped

/-- The attached list is nonnil exactly when the pushout line has a nonempty
occurrence. -/
theorem equation588OrderedNonemptyOccurrenceIndicesAttached_ne_nil_iff :
    equation588OrderedNonemptyOccurrenceIndicesAttached sequence owner ≠ [] ↔
      Equation588PushoutLineHasNonemptyOccurrence sequence owner := by
  rw [← equation588OrderedNonemptyOccurrenceIndices_ne_nil_iff
    sequence owner]
  constructor
  · intro attachedNe rawNil
    apply attachedNe
    have mappedNil :
        (equation588OrderedNonemptyOccurrenceIndicesAttached sequence owner).map
            Subtype.val = [] := by
      rw [equation588OrderedNonemptyOccurrenceIndicesAttached_map_val, rawNil]
    simpa using mappedNil
  · intro rawNe attachedNil
    apply rawNe
    rw [← equation588OrderedNonemptyOccurrenceIndicesAttached_map_val,
      attachedNil]
    rfl

/-- Exact source traversal data and its candidate raw lift at one pointwise
nonempty occurrence index. -/
structure Equation588SourceSegmentData
    (index : Equation588NonemptyOccurrenceIndex sequence owner) where
  startAtom :
    (sequence.pieces
      (Equation588OccurrenceOfNonemptyIndex sequence owner index).1.1).1.data.incidence.Atom
  sourceWalk :
    (sequence.pieces
      (Equation588OccurrenceOfNonemptyIndex sequence owner index).1.1).1.data.incidence.LineTraversal
      (equation588PushoutLineOccurrenceBottomEdge
        (Equation588OccurrenceOfNonemptyIndex sequence owner index)).2
      startAtom
      (equation588PushoutLineOccurrenceTopEdge
        (Equation588OccurrenceOfNonemptyIndex sequence owner index)).2
  source_edges_nodup : sourceWalk.edges.Nodup
  source_atoms_nodup : sourceWalk.atoms.Nodup
  source_edges_exact : sourceWalk.edges.toFinset =
    (sequence.pieces
      (Equation588OccurrenceOfNonemptyIndex sequence owner index).1.1).1.data.incidence.edgesOfLine
      (Equation588OccurrenceOfNonemptyIndex sequence owner index).1.2
  rawSegment : Equation588CandidateRawTraversalSegment
    (Equation588OccurrenceOfNonemptyIndex sequence owner index).1.1 sourceWalk

/-- Every pointwise nonempty occurrence index supplies exact source segment
data. -/
theorem equation588SourceSegmentData_nonempty
    (index : Equation588NonemptyOccurrenceIndex sequence owner) :
    Nonempty (Equation588SourceSegmentData sequence owner index) := by
  have occurrenceNonempty :
      ¬ Equation588PushoutLineOccurrenceIsEmpty
        (Equation588OccurrenceOfNonemptyIndex sequence owner index) :=
    equation588OccurrenceOfIndex_nonempty
      sequence owner index.1 index.2
  rcases equation588CandidateRawTraversalSegment_exists_of_nonempty_occurrence
      (Equation588OccurrenceOfNonemptyIndex sequence owner index)
      occurrenceNonempty with
    ⟨startAtom, sourceWalk, edgesNodup, atomsNodup, edgesExact,
      ⟨rawSegment⟩⟩
  exact ⟨{
    startAtom := startAtom
    sourceWalk := sourceWalk
    source_edges_nodup := edgesNodup
    source_atoms_nodup := atomsNodup
    source_edges_exact := edgesExact
    rawSegment := rawSegment }⟩

/-- A fixed exact source segment choice at each nonempty occurrence index. -/
def equation588ChosenSourceSegmentData
    (index : Equation588NonemptyOccurrenceIndex sequence owner) :
    Equation588SourceSegmentData sequence owner index :=
  Classical.choice (equation588SourceSegmentData_nonempty sequence owner index)

/-- The incoming raw edge of the fixed chosen source segment. -/
abbrev Equation588ChosenSourceSegmentIncoming
    (index : Equation588NonemptyOccurrenceIndex sequence owner) :=
  equation588CandidateRawPortTargetEdge
    (Equation588OccurrenceOfNonemptyIndex sequence owner index).1.1
    (equation588ChosenSourceSegmentData sequence owner index).rawSegment.incomingPort

/-- The initial raw atom of the fixed chosen source segment. -/
abbrev Equation588ChosenSourceSegmentStartAtom
    (index : Equation588NonemptyOccurrenceIndex sequence owner) :=
  equation588CandidateRawAtom
    (Equation588OccurrenceOfNonemptyIndex sequence owner index).1.1
    (equation588ChosenSourceSegmentData sequence owner index).startAtom

/-- The final raw edge of the fixed chosen source segment. -/
abbrev Equation588ChosenSourceSegmentTop
    (index : Equation588NonemptyOccurrenceIndex sequence owner) :=
  equation588CandidateRawPortTargetEdge
    (Equation588OccurrenceOfNonemptyIndex sequence owner index).1.1
    (equation588ChosenSourceSegmentData sequence owner index).rawSegment.topPort

/-- The fixed chosen source segment as a raw traversal with its exact
dependent endpoints exposed. -/
def equation588ChosenSourceSegmentRawWalk
    (index : Equation588NonemptyOccurrenceIndex sequence owner) :
    (equation588CandidateRawIncidence sequence).LineTraversal
      (Equation588ChosenSourceSegmentIncoming sequence owner index)
      (Equation588ChosenSourceSegmentStartAtom sequence owner index)
      (Equation588ChosenSourceSegmentTop sequence owner index) :=
  (equation588ChosenSourceSegmentData sequence owner index).rawSegment.rawWalk

/-- Last element of a syntactically nonempty list, expressed without an
external nonnil proof so it can index the dependent fold below. -/
def equation588LastOfCons {alpha : Type*} (head : alpha) : List alpha → alpha
  | [] => head
  | next :: rest => equation588LastOfCons next rest

/-- An attached adjacent decomposition forgets pointwise proof fields to the
exact base-index decomposition expected by the compression-bond API. -/
theorem equation588AdjacentAttached_map_val
    (before after : List (Equation588NonemptyOccurrenceIndex sequence owner))
    (lower upper : Equation588NonemptyOccurrenceIndex sequence owner)
    (adjacentAttached :
      equation588OrderedNonemptyOccurrenceIndicesAttached sequence owner =
        before ++ lower :: upper :: after) :
    equation588OrderedNonemptyOccurrenceIndices sequence owner =
      before.map Subtype.val ++ lower.1 :: upper.1 ::
        after.map Subtype.val := by
  rw [← equation588OrderedNonemptyOccurrenceIndicesAttached_map_val
    sequence owner, adjacentAttached]
  simp

/-- An adjacent pair constructed from the same fixed source-segment choices
used by the global attached-index fold. -/
def equation588AdjacentSourceSegmentPairOfAttached
    (before after : List (Equation588NonemptyOccurrenceIndex sequence owner))
    (lower upper : Equation588NonemptyOccurrenceIndex sequence owner)
    (adjacentAttached :
      equation588OrderedNonemptyOccurrenceIndicesAttached sequence owner =
        before ++ lower :: upper :: after) :
    Equation588OrderedAdjacentSourceSegmentPair sequence owner
      (before.map Subtype.val) (after.map Subtype.val)
      lower.1 upper.1
      (equation588AdjacentAttached_map_val
        sequence owner before after lower upper adjacentAttached) := by
  let lowerData := equation588ChosenSourceSegmentData sequence owner lower
  let upperData := equation588ChosenSourceSegmentData sequence owner upper
  exact {
    lowerStart := lowerData.startAtom
    lowerWalk := lowerData.sourceWalk
    lower_edges_nodup := lowerData.source_edges_nodup
    lower_atoms_nodup := lowerData.source_atoms_nodup
    lower_edges_exact := lowerData.source_edges_exact
    lowerSegment := lowerData.rawSegment
    upperStart := upperData.startAtom
    upperWalk := upperData.sourceWalk
    upper_edges_nodup := upperData.source_edges_nodup
    upper_atoms_nodup := upperData.source_atoms_nodup
    upper_edges_exact := upperData.source_edges_exact
    upperSegment := upperData.rawSegment }

/-- Right-associated dependent splice fold over a nonempty suffix of the
attached ordered occurrence list.  The prefix equality retains the exact
adjacent decomposition used to name every compression bond. -/
def equation588OrderedRawTraversalFold
    (before : List (Equation588NonemptyOccurrenceIndex sequence owner))
    (head : Equation588NonemptyOccurrenceIndex sequence owner)
    (tail : List (Equation588NonemptyOccurrenceIndex sequence owner))
    (whole : equation588OrderedNonemptyOccurrenceIndicesAttached sequence owner =
      before ++ head :: tail) :
    (equation588CandidateRawIncidence sequence).LineTraversal
      (Equation588ChosenSourceSegmentIncoming sequence owner head)
      (Equation588ChosenSourceSegmentStartAtom sequence owner head)
      (Equation588ChosenSourceSegmentTop sequence owner
        (equation588LastOfCons head tail)) :=
  match tail with
  | [] => equation588ChosenSourceSegmentRawWalk sequence owner head
  | upper :: rest => by
      let adjacentBase := equation588AdjacentAttached_map_val
        sequence owner before rest head upper whole
      let pair := equation588AdjacentSourceSegmentPairOfAttached
        sequence owner before rest head upper whole
      have suffixWhole :
          equation588OrderedNonemptyOccurrenceIndicesAttached sequence owner =
            (before ++ [head]) ++ upper :: rest := by
        simpa [List.append_assoc] using whole
      let suffixWalk := equation588OrderedRawTraversalFold
        (before ++ [head]) upper rest suffixWhole
      exact RawIncidence.LineTraversal.splice
        (equation588ChosenSourceSegmentRawWalk sequence owner head)
        suffixWalk
        (equation588OrderedAdjacentCompressionBond_parentVia_segments
          sequence owner (before.map Subtype.val) (rest.map Subtype.val)
          head.1 upper.1 adjacentBase pair.lowerSegment pair.upperSegment)
        (equation588OrderedAdjacentCompressionBond_owner_eq_lowerTop
          sequence owner (before.map Subtype.val) (rest.map Subtype.val)
          head.1 upper.1 adjacentBase pair.lowerSegment)
        (equation588OrderedAdjacentCompressionBond_owner_eq_upperIncoming
          sequence owner (before.map Subtype.val) (rest.map Subtype.val)
          head.1 upper.1 adjacentBase pair.upperSegment)
termination_by tail.length
decreasing_by simp_wf

/-- The chosen lifted raw edge list is duplicate-free, pointwise from the
chosen source traversal certificate. -/
theorem Equation588SourceSegmentData.raw_edges_nodup
    {index : Equation588NonemptyOccurrenceIndex sequence owner}
    (data : Equation588SourceSegmentData sequence owner index) :
    data.rawSegment.rawWalk.edges.Nodup :=
  data.rawSegment.rawWalk_edges_nodup data.source_edges_nodup

/-- The chosen lifted raw atom list is duplicate-free, pointwise from the
chosen source traversal certificate. -/
theorem Equation588SourceSegmentData.raw_atoms_nodup
    {index : Equation588NonemptyOccurrenceIndex sequence owner}
    (data : Equation588SourceSegmentData sequence owner index) :
    data.rawSegment.rawWalk.atoms.Nodup :=
  data.rawSegment.rawWalk_atoms_nodup data.source_atoms_nodup

/-- Every chosen raw source-segment edge lies on the exact encoded owner
fiber. -/
theorem Equation588SourceSegmentData.raw_edge_mem_ownerFiber
    {index : Equation588NonemptyOccurrenceIndex sequence owner}
    (data : Equation588SourceSegmentData sequence owner index)
    (rawEdge : (equation588CandidateRawIncidence sequence).Edge)
    (member : rawEdge ∈ data.rawSegment.rawWalk.edges) :
    rawEdge ∈ (equation588CandidateRawIncidence sequence).edgesOfLine
      (equation588PushoutLineEquivIdentity sequence owner) := by
  exact data.rawSegment.rawWalk_edge_mem_ownerFiber
    (Equation588OccurrenceOfNonemptyIndex sequence owner index)
    rawEdge member

end

end Boltzmann.HardSphere
