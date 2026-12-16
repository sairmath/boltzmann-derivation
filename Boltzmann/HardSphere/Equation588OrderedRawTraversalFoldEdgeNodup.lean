module

public import Boltzmann.HardSphere.Equation588OrderedRawTraversalFoldEdgeSet
public import Boltzmann.HardSphere.Equation588OrderedRawTraversalFoldAtomNodup
public import Boltzmann.HardSphere.Equation588OrderedAdjacentSpliceNodup

/-!
# Equation (5.88): edge nodup for the ordered raw traversal fold

This module proves duplicate-freeness of the edge list in every exact suffix
of the right-associated ordered raw traversal fold.  The cross-segment input
is pointwise: the proper prefix of one chosen source segment is disjoint from
the complete chosen segment at any later attached occurrence index.

A hypothetical common raw edge is decoded through the two exact source
fibers.  The distinct-piece collision classifier retains one dependent
compression bond, both endpoint roles, both local edges, and both ports.
Three role pairs contradict the strict source-piece order.  In the remaining
lower-`leftTop`/later-`rightBottom` case, the complete lower tagged source line
identifies the bond with the exact adjacent bridge.  That bridge is the
removed final edge of the lower proper prefix.

The recursive nodup proof separately checks both bridge exclusions and the
residual edge-list disjointness required by the registered splice list law.
No conclusion is inferred from a list length, finset cardinality, or other
aggregate identity.  This module does not prove reverse owner-fiber coverage,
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

/-- The proper prefix of one chosen segment is disjoint from the complete
chosen segment at every later attached index.  The only order-compatible
cross-piece collision role is lower-`leftTop`/later-`rightBottom`; uniqueness
of the compression bond with the supplied lower source line identifies that
edge with the immediate adjacent bridge, which is the removed final edge of
the lower prefix. -/
theorem equation588ChosenSourceSegment_lowerPrefix_disjoint_later
    (before after :
      List (Equation588NonemptyOccurrenceIndex sequence owner))
    (lower upper : Equation588NonemptyOccurrenceIndex sequence owner)
    (adjacent :
      equation588OrderedNonemptyOccurrenceIndicesAttached sequence owner =
        before ++ lower :: upper :: after)
    (later : Equation588NonemptyOccurrenceIndex sequence owner)
    (laterMem : later ∈ upper :: after) :
    List.Disjoint
      (RawIncidence.LineTraversal.edgesBeforeTop
        (equation588ChosenSourceSegmentRawWalk sequence owner lower))
      (equation588ChosenSourceSegmentRawWalk
        sequence owner later).edges := by
  have attachedOrder :=
    equation588OrderedNonemptyOccurrenceIndicesAttached_pairwise_lt
      sequence owner
  rw [adjacent] at attachedOrder
  have lowerTailOrder :
      ∀ index ∈ upper :: after, lower.1 < index.1 :=
    (List.pairwise_cons.mp
      (List.pairwise_append.mp attachedOrder).2.1).1
  have lowerLtLater : lower.1 < later.1 :=
    lowerTailOrder later laterMem
  have pieceLt := equation588OccurrenceOfNonemptyIndex_piece_lt
    sequence owner lower later lowerLtLater
  have pieceNe := ne_of_lt pieceLt
  let lowerData := equation588ChosenSourceSegmentData sequence owner lower
  let laterData := equation588ChosenSourceSegmentData sequence owner later
  rw [List.disjoint_left]
  intro rawEdge lowerPrefixMem laterMem
  have lowerPrefixMem' : rawEdge ∈
      RawIncidence.LineTraversal.edgesBeforeTop
        lowerData.rawSegment.rawWalk := by
    simpa [lowerData, equation588ChosenSourceSegmentRawWalk]
      using lowerPrefixMem
  have lowerFullMem : rawEdge ∈ lowerData.rawSegment.rawWalk.edges := by
    rw [RawIncidence.LineTraversal.edges_eq_edgesBeforeTop_append_top]
    exact List.mem_append_left _ lowerPrefixMem'
  have laterFullMem : rawEdge ∈ laterData.rawSegment.rawWalk.edges := by
    simpa [laterData, equation588ChosenSourceSegmentRawWalk]
      using laterMem
  rcases
      (lowerData.rawSegment.rawWalk_edge_mem_iff_sourceFiber
        (Equation588OccurrenceOfNonemptyIndex sequence owner lower).1.2
        lowerData.source_edges_exact rawEdge).mp lowerFullMem with
    ⟨lowerLocalEdge, lowerLocalMem, lowerRepresents⟩
  rcases
      (laterData.rawSegment.rawWalk_edge_mem_iff_sourceFiber
        (Equation588OccurrenceOfNonemptyIndex sequence owner later).1.2
        laterData.source_edges_exact rawEdge).mp laterFullMem with
    ⟨laterLocalEdge, laterLocalMem, laterRepresents⟩
  rcases
      (equation588CandidateRawEdgeRepresentsLocal_eq_iff_sameCompressionBond_of_piece_ne
        pieceNe lowerLocalEdge laterLocalEdge rawEdge rawEdge
          lowerRepresents laterRepresents).mp rfl with
    ⟨lowerPort, laterPort, bond, lowerRole, laterRole,
      lowerPortEdge, lowerRawTarget, laterPortEdge, _laterRawTarget,
      lowerBoundary, laterBoundary⟩
  let run := equation588GlobalCompressionBondRun bond
  cases lowerRole <;> cases laterRole
  · have lowerPieceEqual := congrArg Sigma.fst lowerBoundary
    have laterPieceEqual := congrArg Sigma.fst laterBoundary
    change (Equation588OccurrenceOfNonemptyIndex
        sequence owner lower).1.1 = run.lower.1.1 at lowerPieceEqual
    change (Equation588OccurrenceOfNonemptyIndex
        sequence owner later).1.1 = run.lower.1.1 at laterPieceEqual
    exact pieceNe (lowerPieceEqual.trans laterPieceEqual.symm)
  · have lowerLineEqual := equation588SourceFiberPort_boundary_sourceLine
      sequence (Equation588OccurrenceOfNonemptyIndex sequence owner lower)
        lowerLocalEdge lowerLocalMem lowerPort lowerPortEdge bond .leftTop
          lowerBoundary
    let adjacentBase := equation588AdjacentAttached_map_val
      sequence owner before after lower upper adjacent
    let bridgeBond : Equation588GlobalCompressionBond sequence :=
      equation588OrderedAdjacentCompressionBond
        sequence owner (before.map Subtype.val) (after.map Subtype.val)
          lower.1 upper.1 adjacentBase
    have bridgeLowerOccurrence :=
      equation588OrderedAdjacentCompressionBond_run_lower_occurrence
        sequence owner (before.map Subtype.val) (after.map Subtype.val)
          lower.1 upper.1 adjacentBase
    have bondLowerLineEqual :
        (equation588GlobalCompressionBondRun bond).lower.1 =
          (equation588GlobalCompressionBondRun bridgeBond).lower.1 :=
      lowerLineEqual.symm.trans
        (congrArg Subtype.val bridgeLowerOccurrence).symm
    have bondEqual : bond = bridgeBond :=
      equation588GlobalCompressionBond_eq_of_lower_line_eq
        bond bridgeBond bondLowerLineEqual
    have lowerBoundaryEdge :=
      congrArg (equation588TaggedPortEdge sequence) lowerBoundary
    rw [equation588GlobalCompressionBoundaryPort_edge]
      at lowerBoundaryEdge
    have lowerTargetBond :=
      equation588CandidateRawPortTargetEdge_eq_compression_of_boundary
        (Equation588OccurrenceOfNonemptyIndex sequence owner lower).1.1
          lowerPort bond .leftTop lowerBoundaryEdge
    have rawEqualBridge : rawEdge =
        equation588CandidateRawCompressionBondEdge bridgeBond :=
      lowerRawTarget.trans (lowerTargetBond.trans
        (congrArg equation588CandidateRawCompressionBondEdge bondEqual))
    have lowerNodup := lowerData.raw_edges_nodup
    have lowerTopNotMem :=
      RawIncidence.LineTraversal.top_not_mem_edgesBeforeTop_of_nodup
        lowerData.rawSegment.rawWalk lowerNodup
    let lowerPrefix : List (equation588CandidateRawIncidence sequence).Edge :=
      RawIncidence.LineTraversal.edgesBeforeTop
        lowerData.rawSegment.rawWalk
    have lowerTopNotMem' :
        equation588CandidateRawPortTargetEdge
            (Equation588OccurrenceOfNonemptyIndex
              sequence owner lower).1.1 lowerData.rawSegment.topPort ∉
          lowerPrefix := by
      exact lowerTopNotMem
    have lowerTopEqual :=
      equation588OrderedAdjacentLowerSegment_top_target_eq_bridge
        sequence owner (before.map Subtype.val) (after.map Subtype.val)
          lower.1 upper.1 adjacentBase lowerData.rawSegment
    rw [lowerTopEqual] at lowerTopNotMem'
    apply lowerTopNotMem'
    simpa only [bridgeBond, lowerPrefix] using
      (rawEqualBridge ▸ lowerPrefixMem')
  · have lowerPieceEqual := congrArg Sigma.fst lowerBoundary
    have laterPieceEqual := congrArg Sigma.fst laterBoundary
    change (Equation588OccurrenceOfNonemptyIndex
        sequence owner lower).1.1 = run.upper.1.1 at lowerPieceEqual
    change (Equation588OccurrenceOfNonemptyIndex
        sequence owner later).1.1 = run.lower.1.1 at laterPieceEqual
    have reverseOrder :
        (Equation588OccurrenceOfNonemptyIndex
            sequence owner later).1.1.1 <
          (Equation588OccurrenceOfNonemptyIndex
            sequence owner lower).1.1.1 := by
      calc
        (Equation588OccurrenceOfNonemptyIndex
            sequence owner later).1.1.1 = run.lower.1.1.1 :=
          congrArg Subtype.val laterPieceEqual
        _ < run.upper.1.1.1 := run.lower_lt_upper
        _ = (Equation588OccurrenceOfNonemptyIndex
            sequence owner lower).1.1.1 :=
          (congrArg Subtype.val lowerPieceEqual).symm
    exact Nat.lt_asymm pieceLt reverseOrder
  · have lowerPieceEqual := congrArg Sigma.fst lowerBoundary
    have laterPieceEqual := congrArg Sigma.fst laterBoundary
    change (Equation588OccurrenceOfNonemptyIndex
        sequence owner lower).1.1 = run.upper.1.1 at lowerPieceEqual
    change (Equation588OccurrenceOfNonemptyIndex
        sequence owner later).1.1 = run.upper.1.1 at laterPieceEqual
    exact pieceNe (lowerPieceEqual.trans laterPieceEqual.symm)

/-- The lower chosen segment's proper prefix is disjoint from the complete
right-associated fold over every later attached segment.  Fold membership is
decoded pointwise through the exact edge-set theorem before applying the
earlier/later collision result above. -/
theorem equation588ChosenSourceSegment_lowerPrefix_disjoint_suffixFold
    (before after :
      List (Equation588NonemptyOccurrenceIndex sequence owner))
    (lower upper : Equation588NonemptyOccurrenceIndex sequence owner)
    (adjacent :
      equation588OrderedNonemptyOccurrenceIndicesAttached sequence owner =
        before ++ lower :: upper :: after) :
    List.Disjoint
      (RawIncidence.LineTraversal.edgesBeforeTop
        (equation588ChosenSourceSegmentRawWalk sequence owner lower))
      (equation588OrderedRawTraversalFold sequence owner
        (before ++ [lower]) upper after (by
          simpa [List.append_assoc] using adjacent)).edges := by
  let suffixWhole :
      equation588OrderedNonemptyOccurrenceIndicesAttached sequence owner =
        (before ++ [lower]) ++ upper :: after := by
    simpa [List.append_assoc] using adjacent
  rw [List.disjoint_left]
  intro rawEdge lowerPrefixMem suffixMem
  rcases
      (equation588OrderedRawTraversalFold_edge_mem_iff_exists_chosenSourceSegment
        sequence owner (before ++ [lower]) upper after suffixWhole rawEdge).mp
        (by simpa only [suffixWhole] using suffixMem) with
    ⟨later, laterMem, laterEdgeMem⟩
  have disjointLater :=
    equation588ChosenSourceSegment_lowerPrefix_disjoint_later
      sequence owner before after lower upper adjacent later laterMem
  rw [List.disjoint_left] at disjointLater
  exact disjointLater lowerPrefixMem laterEdgeMem

/-- Every exact suffix of the right-associated ordered traversal fold has a
duplicate-free edge list.  At each recursive splice, the bridge is excluded
from the lower proper prefix and the suffix tail by the exact endpoint
identities, while cross-list disjointness is supplied by the pointwise
earlier/later collision theorem. -/
theorem equation588OrderedRawTraversalFold_edges_nodup
    (before : List (Equation588NonemptyOccurrenceIndex sequence owner))
    (head : Equation588NonemptyOccurrenceIndex sequence owner)
    (tail : List (Equation588NonemptyOccurrenceIndex sequence owner))
    (whole :
      equation588OrderedNonemptyOccurrenceIndicesAttached sequence owner =
        before ++ head :: tail) :
    (equation588OrderedRawTraversalFold
      sequence owner before head tail whole).edges.Nodup := by
  induction tail generalizing before head with
  | nil =>
      rw [equation588OrderedRawTraversalFold]
      exact (equation588ChosenSourceSegmentData
        sequence owner head).raw_edges_nodup
  | cons upper rest ih =>
      let adjacentBase := equation588AdjacentAttached_map_val
        sequence owner before rest head upper whole
      let pair := equation588AdjacentSourceSegmentPairOfAttached
        sequence owner before rest head upper whole
      have suffixWhole :
          equation588OrderedNonemptyOccurrenceIndicesAttached sequence owner =
            (before ++ [head]) ++ upper :: rest := by
        simpa [List.append_assoc] using whole
      let lowerWalk :=
        equation588ChosenSourceSegmentRawWalk sequence owner head
      let suffixWalk := equation588OrderedRawTraversalFold
        sequence owner (before ++ [head]) upper rest suffixWhole
      let bridge := equation588CandidateRawCompressionBondEdge
        (equation588OrderedAdjacentCompressionBond sequence owner
          (before.map Subtype.val) (rest.map Subtype.val)
          head.1 upper.1 adjacentBase)
      have lowerEdgesNodup : lowerWalk.edges.Nodup := by
        exact (equation588ChosenSourceSegmentData
          sequence owner head).raw_edges_nodup
      have suffixEdgesNodup : suffixWalk.edges.Nodup := by
        exact ih (before ++ [head]) upper suffixWhole
      have lowerTopEq :
          Equation588ChosenSourceSegmentTop sequence owner head = bridge := by
        exact equation588OrderedAdjacentLowerSegment_top_target_eq_bridge
          sequence owner (before.map Subtype.val) (rest.map Subtype.val)
            head.1 upper.1 adjacentBase pair.lowerSegment
      have upperIncomingEq :
          Equation588ChosenSourceSegmentIncoming sequence owner upper =
            bridge := by
        exact equation588OrderedAdjacentUpperSegment_incoming_target_eq_bridge
          sequence owner (before.map Subtype.val) (rest.map Subtype.val)
            head.1 upper.1 adjacentBase pair.upperSegment
      let lowerPrefix : List
          (equation588CandidateRawIncidence sequence).Edge :=
        RawIncidence.LineTraversal.edgesBeforeTop lowerWalk
      let suffixTail : List
          (equation588CandidateRawIncidence sequence).Edge :=
        suffixWalk.edges.tail
      have lowerPrefixNodup : lowerPrefix.Nodup := by
        rw [RawIncidence.LineTraversal.edges_eq_edgesBeforeTop_append_top]
          at lowerEdgesNodup
        exact lowerEdgesNodup.of_append_left
      have suffixTailNodup : suffixTail.Nodup :=
        suffixEdgesNodup.tail
      have bridgeNotLower : bridge ∉ lowerPrefix := by
        have topNotMem :
            Equation588ChosenSourceSegmentTop sequence owner head ∉
              lowerPrefix := by
          exact
            RawIncidence.LineTraversal.top_not_mem_edgesBeforeTop_of_nodup
              lowerWalk lowerEdgesNodup
        rw [lowerTopEq] at topNotMem
        exact topNotMem
      have bridgeNotSuffix : bridge ∉ suffixTail := by
        have incomingNotMem :
            Equation588ChosenSourceSegmentIncoming sequence owner upper ∉
              suffixTail := by
          exact
            RawIncidence.LineTraversal.incoming_not_mem_edges_tail_of_nodup
              suffixWalk suffixEdgesNodup
        rw [upperIncomingEq] at incomingNotMem
        exact incomingNotMem
      have lowerPrefixDisjointSuffix :
          List.Disjoint lowerPrefix suffixWalk.edges := by
        simpa only [lowerPrefix, lowerWalk, suffixWalk, suffixWhole] using
          (equation588ChosenSourceSegment_lowerPrefix_disjoint_suffixFold
            sequence owner before rest head upper whole)
      have lowerPrefixDisjointSuffixTail :
          List.Disjoint lowerPrefix suffixTail := by
        rw [List.disjoint_left] at lowerPrefixDisjointSuffix ⊢
        intro rawEdge lowerMem suffixTailMem
        apply lowerPrefixDisjointSuffix lowerMem
        rw [RawIncidence.LineTraversal.edges_eq_incoming_cons_tail]
        exact List.mem_cons_of_mem _ suffixTailMem
      rw [equation588OrderedRawTraversalFold,
        RawIncidence.LineTraversal.splice_edges, List.nodup_append']
      exact ⟨lowerPrefixNodup,
        List.nodup_cons.mpr ⟨bridgeNotSuffix, suffixTailNodup⟩,
        (List.disjoint_cons_right.mpr
          ⟨bridgeNotLower, lowerPrefixDisjointSuffixTail⟩)⟩

end

end Section15StructuralEngine

/-! Compatibility API: original regular types and computational entry points
are retained; their proofs and implementation reuse the structural engine. -/

open Boltzmann.Molecule

theorem equation588ChosenSourceSegment_lowerPrefix_disjoint_later :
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
      ∀
        (later :
          @Equation588NonemptyOccurrenceIndex parameters ell H
            sequence owner),
        Membership.mem.{0, 0} (List.cons.{0} upper after) later →
          List.Disjoint.{0}
            (RawIncidence.LineTraversal.edgesBeforeTop
              (@equation588ChosenSourceSegmentRawWalk parameters ell H
                sequence owner lower))
            (RawIncidence.LineTraversal.edges
              (@equation588ChosenSourceSegmentRawWalk parameters ell H
                sequence owner later)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588ChosenSourceSegment_lowerPrefix_disjoint_later parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588ChosenSourceSegment_lowerPrefix_disjoint_suffixFold :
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
        sequence owner)
    (adjacent :
      Eq.{1}
        (@equation588OrderedNonemptyOccurrenceIndicesAttached parameters ell H
          sequence owner)
        (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after)))),
    List.Disjoint.{0}
      (RawIncidence.LineTraversal.edgesBeforeTop
        (@equation588ChosenSourceSegmentRawWalk parameters ell H
          sequence owner lower))
      (RawIncidence.LineTraversal.edges
        (@equation588OrderedRawTraversalFold parameters ell H
          sequence owner
          (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower List.nil.{0})) upper after
          (Eq.mpr.{0}
            (id.{0}
              (congrArg.{1, 1}
                (Eq.{1}
                  (@equation588OrderedNonemptyOccurrenceIndicesAttached parameters ell H
                    sequence owner))
                (List.append_assoc.{0} before (List.cons.{0} lower List.nil.{0}) (List.cons.{0} upper after))))
            adjacent))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588ChosenSourceSegment_lowerPrefix_disjoint_suffixFold parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedRawTraversalFold_edges_nodup :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (before :
      List.{0}
        (@Equation588NonemptyOccurrenceIndex parameters ell H
          sequence owner))
    (head :
      @Equation588NonemptyOccurrenceIndex parameters ell H
        sequence owner)
    (tail :
      List.{0}
        (@Equation588NonemptyOccurrenceIndex parameters ell H
          sequence owner))
    (whole :
      Eq.{1}
        (@equation588OrderedNonemptyOccurrenceIndicesAttached parameters ell H
          sequence owner)
        (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} head tail))),
    List.Nodup.{0}
      (RawIncidence.LineTraversal.edges
        (@equation588OrderedRawTraversalFold parameters ell H
          sequence owner before head tail
          whole)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedRawTraversalFold_edges_nodup parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

end Boltzmann.HardSphere
