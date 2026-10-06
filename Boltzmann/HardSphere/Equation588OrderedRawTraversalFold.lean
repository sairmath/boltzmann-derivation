module

public import Boltzmann.HardSphere.Equation588CandidateSourceEdgeOwner
public import Boltzmann.HardSphere.Equation588CandidateSourceAtomDisjointness
public import Boltzmann.HardSphere.Equation588OrderedAdjacentSourceTraversalSplice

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

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
namespace Section15StructuralEngine

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
variable
  (sequence : Section15StructuralSequence parameters ell H)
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

end Section15StructuralEngine

/-! Compatibility API: original regular types and computational entry points
are retained; their proofs and implementation reuse the structural engine. -/

open Boltzmann.Molecule

noncomputable abbrev equation588LastOfCons.{u_1} :=
  @Section15StructuralEngine.equation588LastOfCons.{u_1}

noncomputable abbrev Equation588NonemptyOccurrenceIndex :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          @Equation588PushoutLine parameters ell H
              sequence →
            Type :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.Equation588NonemptyOccurrenceIndex parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588ChosenSourceSegmentIncoming :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            @Equation588NonemptyOccurrenceIndex parameters ell H
                sequence owner →
              RawIncidence.Edge
                (@equation588CandidateRawIncidence parameters ell H
                  sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.Equation588ChosenSourceSegmentIncoming parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588ChosenSourceSegmentStartAtom :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            @Equation588NonemptyOccurrenceIndex parameters ell H
                sequence owner →
              RawIncidence.Atom
                (@equation588CandidateRawIncidence parameters ell H
                  sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.Equation588ChosenSourceSegmentStartAtom parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588ChosenSourceSegmentTop :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            @Equation588NonemptyOccurrenceIndex parameters ell H
                sequence owner →
              RawIncidence.Edge
                (@equation588CandidateRawIncidence parameters ell H
                  sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.Equation588ChosenSourceSegmentTop parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588ChosenSourceSegmentRawWalk :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            (index :
                @Equation588NonemptyOccurrenceIndex parameters ell H
                  sequence owner) →
              RawIncidence.LineTraversal
                (@equation588CandidateRawIncidence parameters ell H
                  sequence)
                (@Equation588ChosenSourceSegmentIncoming parameters ell H
                  sequence owner index)
                (@Equation588ChosenSourceSegmentStartAtom parameters ell H
                  sequence owner index)
                (@Equation588ChosenSourceSegmentTop parameters ell H
                  sequence owner index) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588ChosenSourceSegmentRawWalk parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588OccurrenceOfNonemptyIndex :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            @Equation588NonemptyOccurrenceIndex parameters ell H
                sequence owner →
              @Equation588PushoutLineOccurrence parameters ell H
                sequence owner :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.Equation588OccurrenceOfNonemptyIndex parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588OrderedNonemptyOccurrenceIndicesAttached :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            List.{0}
              (@Equation588NonemptyOccurrenceIndex parameters ell H
                sequence owner) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedNonemptyOccurrenceIndicesAttached parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588AdjacentAttached_map_val :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (before after :
      List.{0}
        (@Equation588NonemptyOccurrenceIndex parameters ell H
          sequence owner))
    (lower upper :
      @Equation588NonemptyOccurrenceIndex parameters ell H
        sequence owner),
    Eq.{1}
        (@equation588OrderedNonemptyOccurrenceIndicesAttached parameters ell H
          sequence owner)
        (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after))) →
      Eq.{1}
        (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
          sequence owner)
        (HAppend.hAppend.{0, 0, 0} (List.map.{0, 0} Subtype.val.{1} before)
          (List.cons.{0} (Subtype.val.{1} lower)
            (List.cons.{0} (Subtype.val.{1} upper) (List.map.{0, 0} Subtype.val.{1} after)))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588AdjacentAttached_map_val parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588AdjacentSourceSegmentPairOfAttached :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            (before after :
                List.{0}
                  (@Equation588NonemptyOccurrenceIndex parameters ell H
                    sequence owner)) →
              (lower upper :
                  @Equation588NonemptyOccurrenceIndex parameters ell H
                    sequence owner) →
                (adjacentAttached :
                    Eq.{1}
                      (@equation588OrderedNonemptyOccurrenceIndicesAttached parameters ell H
                        sequence owner)
                      (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after)))) →
                  @Equation588OrderedAdjacentSourceSegmentPair parameters ell H
                    sequence owner
                    (List.map.{0, 0} Subtype.val.{1} before) (List.map.{0, 0} Subtype.val.{1} after)
                    (Subtype.val.{1} lower) (Subtype.val.{1} upper)
                    (@equation588AdjacentAttached_map_val parameters ell H
                      sequence owner before
                      after lower upper adjacentAttached) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588AdjacentSourceSegmentPairOfAttached parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedNonemptyOccurrenceIndicesAttached_map_val :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence),
    Eq.{1}
      (List.map.{0, 0} Subtype.val.{1}
        (@equation588OrderedNonemptyOccurrenceIndicesAttached parameters ell H
          sequence owner))
      (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
        sequence owner) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedNonemptyOccurrenceIndicesAttached_map_val parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedNonemptyOccurrenceIndicesAttached_ne_nil_iff :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence),
    Ne.{1}
        (@equation588OrderedNonemptyOccurrenceIndicesAttached parameters ell H
          sequence owner)
        List.nil.{0} ↔
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedNonemptyOccurrenceIndicesAttached_ne_nil_iff parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedNonemptyOccurrenceIndicesAttached_nodup :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence),
    List.Nodup.{0}
      (@equation588OrderedNonemptyOccurrenceIndicesAttached parameters ell H
        sequence owner) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedNonemptyOccurrenceIndicesAttached_nodup parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedNonemptyOccurrenceIndicesAttached_pairwise_lt :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence),
    List.Pairwise.{0}
      (fun
          (first second :
            @Equation588NonemptyOccurrenceIndex parameters ell H
              sequence owner) =>
        LT.lt.{0} (Subtype.val.{1} first) (Subtype.val.{1} second))
      (@equation588OrderedNonemptyOccurrenceIndicesAttached parameters ell H
        sequence owner) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedNonemptyOccurrenceIndicesAttached_pairwise_lt parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588OrderedRawTraversalFold :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            (before :
                List.{0}
                  (@Equation588NonemptyOccurrenceIndex parameters ell H
                    sequence owner)) →
              (head :
                  @Equation588NonemptyOccurrenceIndex parameters ell H
                    sequence owner) →
                (tail :
                    List.{0}
                      (@Equation588NonemptyOccurrenceIndex parameters ell H
                        sequence owner)) →
                  Eq.{1}
                      (@equation588OrderedNonemptyOccurrenceIndicesAttached parameters ell H
                        sequence owner)
                      (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} head tail)) →
                    RawIncidence.LineTraversal
                      (@equation588CandidateRawIncidence parameters ell H
                        sequence)
                      (@Equation588ChosenSourceSegmentIncoming parameters ell H
                        sequence owner
                        head)
                      (@Equation588ChosenSourceSegmentStartAtom parameters ell H
                        sequence owner
                        head)
                      (@Equation588ChosenSourceSegmentTop parameters ell H
                        sequence owner
                        (@equation588LastOfCons.{0}
                          (@Equation588NonemptyOccurrenceIndex parameters ell H
                            sequence owner)
                          head tail)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedRawTraversalFold parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588SourceSegmentData :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            @Equation588NonemptyOccurrenceIndex parameters ell H
                sequence owner →
              Type :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.Equation588SourceSegmentData parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588ChosenSourceSegmentData :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            (index :
                @Equation588NonemptyOccurrenceIndex parameters ell H
                  sequence owner) →
              @Equation588SourceSegmentData parameters ell H
                sequence owner index :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588ChosenSourceSegmentData parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588SourceSegmentData_nonempty :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (index :
      @Equation588NonemptyOccurrenceIndex parameters ell H
        sequence owner),
    Nonempty.{1}
      (@Equation588SourceSegmentData parameters ell H
        sequence owner index) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588SourceSegmentData_nonempty parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[match_pattern] noncomputable abbrev Equation588SourceSegmentData.mk :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          {owner :
              @Equation588PushoutLine parameters ell H
                sequence} →
            {index :
                @Equation588NonemptyOccurrenceIndex parameters ell H
                  sequence owner} →
              (startAtom :
                  RawIncidence.Atom
                    (MoleculeData.incidence
                      (LabeledMolecule.data
                        (Subtype.val.{1}
                          (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                            sequence
                            (Sigma.fst.{0, 0}
                              (Subtype.val.{1}
                                (@Equation588OccurrenceOfNonemptyIndex parameters ell H
                                  sequence
                                  owner index)))))))) →
                (sourceWalk :
                    RawIncidence.LineTraversal
                      (MoleculeData.incidence
                        (LabeledMolecule.data
                          (Subtype.val.{1}
                            (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                              sequence
                              (Sigma.fst.{0, 0}
                                (Subtype.val.{1}
                                  (@Equation588OccurrenceOfNonemptyIndex parameters ell H
                                    sequence
                                    owner index)))))))
                      (Sigma.snd.{0, 0}
                        (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                          sequence owner
                          (@Equation588OccurrenceOfNonemptyIndex parameters ell H
                            sequence owner
                            index)))
                      startAtom
                      (Sigma.snd.{0, 0}
                        (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                          sequence owner
                          (@Equation588OccurrenceOfNonemptyIndex parameters ell H
                            sequence owner
                            index)))) →
                  List.Nodup.{0} (RawIncidence.LineTraversal.edges sourceWalk) →
                    List.Nodup.{0} (RawIncidence.LineTraversal.atoms sourceWalk) →
                      Eq.{1} (List.toFinset.{0} (RawIncidence.LineTraversal.edges sourceWalk))
                          (RawIncidence.edgesOfLine
                            (MoleculeData.incidence
                              (LabeledMolecule.data
                                (Subtype.val.{1}
                                  (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                                    sequence
                                    (Sigma.fst.{0, 0}
                                      (Subtype.val.{1}
                                        (@Equation588OccurrenceOfNonemptyIndex parameters ell H
                                          sequence
                                          owner index)))))))
                            (Sigma.snd.{0, 0}
                              (Subtype.val.{1}
                                (@Equation588OccurrenceOfNonemptyIndex parameters ell H
                                  sequence
                                  owner index)))) →
                        @Equation588CandidateRawTraversalSegment parameters ell H
                            sequence
                            (Sigma.fst.{0, 0}
                              (Subtype.val.{1}
                                (@Equation588OccurrenceOfNonemptyIndex parameters ell H
                                  sequence
                                  owner index)))
                            (Sigma.snd.{0, 0}
                              (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                                sequence
                                owner
                                (@Equation588OccurrenceOfNonemptyIndex parameters ell H
                                  sequence
                                  owner index)))
                            (Sigma.snd.{0, 0}
                              (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                                sequence
                                owner
                                (@Equation588OccurrenceOfNonemptyIndex parameters ell H
                                  sequence
                                  owner index)))
                            startAtom sourceWalk →
                          @Equation588SourceSegmentData parameters ell H
                            sequence owner
                            index :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588SourceSegmentData.mk parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588SourceSegmentData.startAtom :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          {owner :
              @Equation588PushoutLine parameters ell H
                sequence} →
            {index :
                @Equation588NonemptyOccurrenceIndex parameters ell H
                  sequence owner} →
              @Equation588SourceSegmentData parameters ell H
                  sequence owner index →
                RawIncidence.Atom
                  (MoleculeData.incidence
                    (LabeledMolecule.data
                      (Subtype.val.{1}
                        (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                          sequence
                          (Sigma.fst.{0, 0}
                            (Subtype.val.{1}
                              (@Equation588OccurrenceOfNonemptyIndex parameters ell H
                                sequence
                                owner index))))))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588SourceSegmentData.startAtom parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588SourceSegmentData.sourceWalk :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          {owner :
              @Equation588PushoutLine parameters ell H
                sequence} →
            {index :
                @Equation588NonemptyOccurrenceIndex parameters ell H
                  sequence owner} →
              (self :
                  @Equation588SourceSegmentData parameters ell H
                    sequence owner index) →
                RawIncidence.LineTraversal
                  (MoleculeData.incidence
                    (LabeledMolecule.data
                      (Subtype.val.{1}
                        (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                          sequence
                          (Sigma.fst.{0, 0}
                            (Subtype.val.{1}
                              (@Equation588OccurrenceOfNonemptyIndex parameters ell H
                                sequence
                                owner index)))))))
                  (Sigma.snd.{0, 0}
                    (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                      sequence owner
                      (@Equation588OccurrenceOfNonemptyIndex parameters ell H
                        sequence owner
                        index)))
                  (@Equation588SourceSegmentData.startAtom parameters ell H
                    sequence owner index
                    self)
                  (Sigma.snd.{0, 0}
                    (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                      sequence owner
                      (@Equation588OccurrenceOfNonemptyIndex parameters ell H
                        sequence owner
                        index))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588SourceSegmentData.sourceWalk parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588SourceSegmentData.rawSegment :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          {owner :
              @Equation588PushoutLine parameters ell H
                sequence} →
            {index :
                @Equation588NonemptyOccurrenceIndex parameters ell H
                  sequence owner} →
              (self :
                  @Equation588SourceSegmentData parameters ell H
                    sequence owner index) →
                @Equation588CandidateRawTraversalSegment parameters ell H
                  sequence
                  (Sigma.fst.{0, 0}
                    (Subtype.val.{1}
                      (@Equation588OccurrenceOfNonemptyIndex parameters ell H
                        sequence owner
                        index)))
                  (Sigma.snd.{0, 0}
                    (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                      sequence owner
                      (@Equation588OccurrenceOfNonemptyIndex parameters ell H
                        sequence owner
                        index)))
                  (Sigma.snd.{0, 0}
                    (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                      sequence owner
                      (@Equation588OccurrenceOfNonemptyIndex parameters ell H
                        sequence owner
                        index)))
                  (@Equation588SourceSegmentData.startAtom parameters ell H
                    sequence owner index
                    self)
                  (@Equation588SourceSegmentData.sourceWalk parameters ell H
                    sequence owner index
                    self) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588SourceSegmentData.rawSegment parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem Equation588SourceSegmentData.raw_atoms_nodup :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    {index :
      @Equation588NonemptyOccurrenceIndex parameters ell H
        sequence owner}
    (data :
      @Equation588SourceSegmentData parameters ell H
        sequence owner index),
    List.Nodup.{0}
      (RawIncidence.LineTraversal.atoms
        (@Equation588CandidateRawTraversalSegment.rawWalk parameters ell H
          sequence
          (Sigma.fst.{0, 0}
            (Subtype.val.{1}
              (@Equation588OccurrenceOfNonemptyIndex parameters ell H
                sequence owner index)))
          (Sigma.snd.{0, 0}
            (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
              sequence owner
              (@Equation588OccurrenceOfNonemptyIndex parameters ell H
                sequence owner index)))
          (Sigma.snd.{0, 0}
            (@equation588PushoutLineOccurrenceTopEdge parameters ell H
              sequence owner
              (@Equation588OccurrenceOfNonemptyIndex parameters ell H
                sequence owner index)))
          (@Equation588SourceSegmentData.startAtom parameters ell H
            sequence owner index data)
          (@Equation588SourceSegmentData.sourceWalk parameters ell H
            sequence owner index data)
          (@Equation588SourceSegmentData.rawSegment parameters ell H
            sequence owner index data))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.Equation588SourceSegmentData.raw_atoms_nodup parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem Equation588SourceSegmentData.raw_edge_mem_ownerFiber :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    {index :
      @Equation588NonemptyOccurrenceIndex parameters ell H
        sequence owner}
    (data :
      @Equation588SourceSegmentData parameters ell H
        sequence owner index)
    (rawEdge :
      RawIncidence.Edge
        (@equation588CandidateRawIncidence parameters ell H
          sequence)),
    Membership.mem.{0, 0}
        (RawIncidence.LineTraversal.edges
          (@Equation588CandidateRawTraversalSegment.rawWalk parameters ell H
            sequence
            (Sigma.fst.{0, 0}
              (Subtype.val.{1}
                (@Equation588OccurrenceOfNonemptyIndex parameters ell H
                  sequence owner index)))
            (Sigma.snd.{0, 0}
              (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                sequence owner
                (@Equation588OccurrenceOfNonemptyIndex parameters ell H
                  sequence owner index)))
            (Sigma.snd.{0, 0}
              (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                sequence owner
                (@Equation588OccurrenceOfNonemptyIndex parameters ell H
                  sequence owner index)))
            (@Equation588SourceSegmentData.startAtom parameters ell H
              sequence owner index data)
            (@Equation588SourceSegmentData.sourceWalk parameters ell H
              sequence owner index data)
            (@Equation588SourceSegmentData.rawSegment parameters ell H
              sequence owner index data)))
        rawEdge →
      Membership.mem.{0, 0}
        (RawIncidence.edgesOfLine
          (@equation588CandidateRawIncidence parameters ell H
            sequence)
          (DFunLike.coe.{1, 1, 1}
            (@equation588PushoutLineEquivIdentity parameters ell H
              sequence)
            owner))
        rawEdge :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.Equation588SourceSegmentData.raw_edge_mem_ownerFiber parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem Equation588SourceSegmentData.raw_edges_nodup :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    {index :
      @Equation588NonemptyOccurrenceIndex parameters ell H
        sequence owner}
    (data :
      @Equation588SourceSegmentData parameters ell H
        sequence owner index),
    List.Nodup.{0}
      (RawIncidence.LineTraversal.edges
        (@Equation588CandidateRawTraversalSegment.rawWalk parameters ell H
          sequence
          (Sigma.fst.{0, 0}
            (Subtype.val.{1}
              (@Equation588OccurrenceOfNonemptyIndex parameters ell H
                sequence owner index)))
          (Sigma.snd.{0, 0}
            (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
              sequence owner
              (@Equation588OccurrenceOfNonemptyIndex parameters ell H
                sequence owner index)))
          (Sigma.snd.{0, 0}
            (@equation588PushoutLineOccurrenceTopEdge parameters ell H
              sequence owner
              (@Equation588OccurrenceOfNonemptyIndex parameters ell H
                sequence owner index)))
          (@Equation588SourceSegmentData.startAtom parameters ell H
            sequence owner index data)
          (@Equation588SourceSegmentData.sourceWalk parameters ell H
            sequence owner index data)
          (@Equation588SourceSegmentData.rawSegment parameters ell H
            sequence owner index data))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.Equation588SourceSegmentData.raw_edges_nodup parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem Equation588SourceSegmentData.source_atoms_nodup :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {owner :
      @Equation588PushoutLine parameters ell H
        sequence}
    {index :
      @Equation588NonemptyOccurrenceIndex parameters ell H
        sequence owner}
    (self :
      @Equation588SourceSegmentData parameters ell H
        sequence owner index),
    List.Nodup.{0}
      (RawIncidence.LineTraversal.atoms
        (@Equation588SourceSegmentData.sourceWalk parameters ell H
          sequence owner index self)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588SourceSegmentData.source_atoms_nodup parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem Equation588SourceSegmentData.source_edges_exact :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {owner :
      @Equation588PushoutLine parameters ell H
        sequence}
    {index :
      @Equation588NonemptyOccurrenceIndex parameters ell H
        sequence owner}
    (self :
      @Equation588SourceSegmentData parameters ell H
        sequence owner index),
    Eq.{1}
      (List.toFinset.{0}
        (RawIncidence.LineTraversal.edges
          (@Equation588SourceSegmentData.sourceWalk parameters ell H
            sequence owner index self)))
      (RawIncidence.edgesOfLine
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence
                (Sigma.fst.{0, 0}
                  (Subtype.val.{1}
                    (@Equation588OccurrenceOfNonemptyIndex parameters ell H
                      sequence owner
                      index)))))))
        (Sigma.snd.{0, 0}
          (Subtype.val.{1}
            (@Equation588OccurrenceOfNonemptyIndex parameters ell H
              sequence owner index)))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588SourceSegmentData.source_edges_exact parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem Equation588SourceSegmentData.source_edges_nodup :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {owner :
      @Equation588PushoutLine parameters ell H
        sequence}
    {index :
      @Equation588NonemptyOccurrenceIndex parameters ell H
        sequence owner}
    (self :
      @Equation588SourceSegmentData parameters ell H
        sequence owner index),
    List.Nodup.{0}
      (RawIncidence.LineTraversal.edges
        (@Equation588SourceSegmentData.sourceWalk parameters ell H
          sequence owner index self)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588SourceSegmentData.source_edges_nodup parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

end Boltzmann.HardSphere
