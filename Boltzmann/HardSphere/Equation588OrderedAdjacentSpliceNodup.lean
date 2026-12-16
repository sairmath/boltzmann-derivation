module

public import Boltzmann.HardSphere.Equation588OrderedAdjacentSourceTraversalSplice
public import Boltzmann.HardSphere.Equation588CandidateSourceEdgeMembership
public import Boltzmann.HardSphere.Equation588CandidateSourceAtomDisjointness
public import Boltzmann.Molecule.LineTraversalEndpointPosition
public import Boltzmann.Molecule.LineTraversalSpliceNodup

/-!
# Equation (5.88): nodup for one ordered adjacent traversal splice

This module proves the exact edge- and atom-list hypotheses required to splice
two consecutive nonempty source occurrences of one pushout line.  Source
nodup is transported through the explicit candidate carrier relations, while
cross-piece atom disjointness follows from the dependent tagged-atom carrier.
The adjacent compression edge is excluded from the lower proper prefix and
upper tail by exact endpoint identities.

Residual edge disjointness is proved pointwise.  A hypothetical common raw
edge is decoded through source-fiber membership and the exact distinct-piece
collision classifier.  Three boundary-role combinations contradict the
strict occurrence order; the remaining lower-`leftTop`/upper-`rightBottom`
combination is identified with the supplied adjacent compression bond and is
excluded as the splice bridge.  No conclusion is inferred from a cardinality
identity.

The final theorem establishes edge and atom nodup for one canonical adjacent
splice only.  This module does not construct an iterated global traversal,
prove full raw edge-fiber coverage, establish `LinePathWellFormed`, construct
layer or molecule data, or prove equation (5.88).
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

/-- Adjacent nonempty occurrence indices recover source pieces in the same
strict order through the inverse occurrence/index equivalence. -/
theorem equation588OrderedAdjacentSourcePieces_lt
    (before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner))
    (lower upper : Equation588PushoutLineOccurrenceIndex sequence owner)
    (adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after) :
    (Equation588OccurrenceOfIndex sequence owner lower).1.1 <
      (Equation588OccurrenceOfIndex sequence owner upper).1.1 := by
  have lowerLtUpper :=
    (equation588OrderedNonemptyOccurrenceIndices_adjacent_spec
      sequence owner before after lower upper adjacent).2.2.1
  rw [equation588PushoutLineOccurrenceEquivIndex_symm_piece,
    equation588PushoutLineOccurrenceEquivIndex_symm_piece]
  exact lowerLtUpper

/-- In particular, adjacent recovered source pieces are literally distinct. -/
theorem equation588OrderedAdjacentSourcePieces_ne
    (before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner))
    (lower upper : Equation588PushoutLineOccurrenceIndex sequence owner)
    (adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after) :
    (Equation588OccurrenceOfIndex sequence owner lower).1.1 ≠
      (Equation588OccurrenceOfIndex sequence owner upper).1.1 :=
  ne_of_lt (equation588OrderedAdjacentSourcePieces_lt
    sequence owner before after lower upper adjacent)

/-- A represented local edge lying in one literal source-line fiber identifies
the exact source line selected by any compression-boundary equality of its
representing port.  The endpoint role is retained explicitly. -/
theorem equation588SourceFiberPort_boundary_sourceLine
    {owner' : Equation588PushoutLine sequence}
    (occurrence : Equation588PushoutLineOccurrence sequence owner')
    (localEdge :
      (sequence.pieces occurrence.1.1).1.data.incidence.Edge)
    (localMem : localEdge ∈
      (sequence.pieces occurrence.1.1).1.data.incidence.edgesOfLine
        occurrence.1.2)
    (port : (sequence.pieces occurrence.1.1).1.data.incidence.Port)
    (portEdge :
      (sequence.pieces occurrence.1.1).1.data.incidence.portEdge port =
        localEdge)
    (bond : Equation588GlobalCompressionBond sequence)
    (role : Equation588MatchedEndRoleTag)
    (boundary :
      (⟨occurrence.1.1, port⟩ : Equation588TaggedPort sequence) =
        equation588GlobalCompressionBoundaryPort (bond, role)) :
    occurrence.1 =
      match role with
      | .leftTop => (equation588GlobalCompressionBondRun bond).lower.1
      | .rightBottom =>
          (equation588GlobalCompressionBondRun bond).upper.1 := by
  have edgeEqual := congrArg (equation588TaggedPortEdge sequence) boundary
  rw [equation588GlobalCompressionBoundaryPort_edge] at edgeEqual
  have lineEqual := congrArg (equation588TaggedEdgeOwner sequence) edgeEqual
  have localOwner :
      (sequence.pieces occurrence.1.1).1.data.incidence.lineOfEdge localEdge =
        occurrence.1.2 :=
    ((sequence.pieces occurrence.1.1).1.data.incidence.mem_edgesOfLine
      occurrence.1.2 localEdge).mp localMem
  cases role with
  | leftTop =>
      simp only [equation588GlobalCompressionBoundaryEdgeByRole,
        equation588TaggedEdgeOwner_occurrenceTopEdge] at lineEqual
      change (⟨occurrence.1.1,
          (sequence.pieces occurrence.1.1).1.data.incidence.lineOfEdge
            ((sequence.pieces occurrence.1.1).1.data.incidence.portEdge
              port)⟩ : Equation588TaggedLine sequence) =
        (equation588GlobalCompressionBondRun bond).lower.1 at lineEqual
      rw [portEdge, localOwner] at lineEqual
      exact lineEqual
  | rightBottom =>
      simp only [equation588GlobalCompressionBoundaryEdgeByRole,
        equation588TaggedEdgeOwner_occurrenceBottomEdge] at lineEqual
      change (⟨occurrence.1.1,
          (sequence.pieces occurrence.1.1).1.data.incidence.lineOfEdge
            ((sequence.pieces occurrence.1.1).1.data.incidence.portEdge
              port)⟩ : Equation588TaggedLine sequence) =
        (equation588GlobalCompressionBondRun bond).upper.1 at lineEqual
      rw [portEdge, localOwner] at lineEqual
      exact lineEqual

/-- Both lifted raw segment edge lists inherit source edge nodup pointwise. -/
theorem equation588OrderedAdjacentSourceSegmentPair_raw_edges_nodup
    {before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner)}
    {lower upper : Equation588PushoutLineOccurrenceIndex sequence owner}
    {adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after}
    (pair : Equation588OrderedAdjacentSourceSegmentPair
      sequence owner before after lower upper adjacent) :
    pair.lowerSegment.rawWalk.edges.Nodup ∧
      pair.upperSegment.rawWalk.edges.Nodup :=
  ⟨pair.lowerSegment.rawWalk_edges_nodup pair.lower_edges_nodup,
    pair.upperSegment.rawWalk_edges_nodup pair.upper_edges_nodup⟩

/-- Both lifted raw segment atom lists inherit source atom nodup pointwise. -/
theorem equation588OrderedAdjacentSourceSegmentPair_raw_atoms_nodup
    {before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner)}
    {lower upper : Equation588PushoutLineOccurrenceIndex sequence owner}
    {adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after}
    (pair : Equation588OrderedAdjacentSourceSegmentPair
      sequence owner before after lower upper adjacent) :
    pair.lowerSegment.rawWalk.atoms.Nodup ∧
      pair.upperSegment.rawWalk.atoms.Nodup :=
  ⟨pair.lowerSegment.rawWalk_atoms_nodup pair.lower_atoms_nodup,
    pair.upperSegment.rawWalk_atoms_nodup pair.upper_atoms_nodup⟩

/-- The two lifted raw segment atom lists are disjoint because their recovered
source pieces are distinct. -/
theorem equation588OrderedAdjacentSourceSegmentPair_raw_atoms_disjoint
    {before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner)}
    {lower upper : Equation588PushoutLineOccurrenceIndex sequence owner}
    {adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after}
    (pair : Equation588OrderedAdjacentSourceSegmentPair
      sequence owner before after lower upper adjacent) :
    List.Disjoint pair.lowerSegment.rawWalk.atoms
      pair.upperSegment.rawWalk.atoms :=
  pair.lowerSegment.rawWalk_atoms_disjoint_of_piece_ne pair.upperSegment
    (equation588OrderedAdjacentSourcePieces_ne
      sequence owner before after lower upper adjacent)

/-- The adjacent compression bridge is absent from the lower raw traversal's
proper prefix because it is exactly that traversal's final indexed top edge. -/
theorem equation588OrderedAdjacentSourceSegmentPair_bridge_not_lowerPrefix
    {before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner)}
    {lower upper : Equation588PushoutLineOccurrenceIndex sequence owner}
    {adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after}
    (pair : Equation588OrderedAdjacentSourceSegmentPair
      sequence owner before after lower upper adjacent) :
    equation588CandidateRawCompressionBondEdge
        (equation588OrderedAdjacentCompressionBond
          sequence owner before after lower upper adjacent) ∉
      RawIncidence.LineTraversal.edgesBeforeTop
        pair.lowerSegment.rawWalk := by
  have rawNodup := pair.lowerSegment.rawWalk_edges_nodup
    pair.lower_edges_nodup
  have topNotMem :=
    RawIncidence.LineTraversal.top_not_mem_edgesBeforeTop_of_nodup
      pair.lowerSegment.rawWalk rawNodup
  let lowerPrefix :
      List (equation588CandidateRawIncidence sequence).Edge :=
    RawIncidence.LineTraversal.edgesBeforeTop pair.lowerSegment.rawWalk
  have topNotMem' :
      equation588CandidateRawPortTargetEdge
          (Equation588OccurrenceOfIndex sequence owner lower).1.1
          pair.lowerSegment.topPort ∉ lowerPrefix := by
    exact topNotMem
  have topEqual :=
    equation588OrderedAdjacentLowerSegment_top_target_eq_bridge
      sequence owner before after lower upper adjacent pair.lowerSegment
  rw [topEqual] at topNotMem'
  exact topNotMem'

/-- The adjacent compression bridge is absent from the upper raw traversal's
literal tail because it is exactly that traversal's indexed incoming edge. -/
theorem equation588OrderedAdjacentSourceSegmentPair_bridge_not_upperTail
    {before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner)}
    {lower upper : Equation588PushoutLineOccurrenceIndex sequence owner}
    {adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after}
    (pair : Equation588OrderedAdjacentSourceSegmentPair
      sequence owner before after lower upper adjacent) :
    equation588CandidateRawCompressionBondEdge
        (equation588OrderedAdjacentCompressionBond
          sequence owner before after lower upper adjacent) ∉
      pair.upperSegment.rawWalk.edges.tail := by
  have rawNodup := pair.upperSegment.rawWalk_edges_nodup
    pair.upper_edges_nodup
  have incomingNotMem :=
    RawIncidence.LineTraversal.incoming_not_mem_edges_tail_of_nodup
      pair.upperSegment.rawWalk rawNodup
  let upperTail : List (equation588CandidateRawIncidence sequence).Edge :=
    pair.upperSegment.rawWalk.edges.tail
  have incomingNotMem' :
      equation588CandidateRawPortTargetEdge
          (Equation588OccurrenceOfIndex sequence owner upper).1.1
          pair.upperSegment.incomingPort ∉ upperTail := by
    exact incomingNotMem
  have incomingEqual :=
    equation588OrderedAdjacentUpperSegment_incoming_target_eq_bridge
      sequence owner before after lower upper adjacent pair.upperSegment
  rw [incomingEqual] at incomingNotMem'
  exact incomingNotMem'

/-- After removing the lower final top and the upper incoming edge, the two
raw source-segment residual edge lists are disjoint.  Any hypothetical common
edge is decoded into one exact compression bond and two roles.  Three role
combinations contradict the strict source-piece order; the remaining
`.leftTop`/`.rightBottom` combination is the adjacent bridge itself and is
excluded from both residual lists. -/
theorem equation588OrderedAdjacentSourceSegmentPair_raw_residual_edges_disjoint
    {before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner)}
    {lower upper : Equation588PushoutLineOccurrenceIndex sequence owner}
    {adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after}
    (pair : Equation588OrderedAdjacentSourceSegmentPair
      sequence owner before after lower upper adjacent) :
    List.Disjoint
      (RawIncidence.LineTraversal.edgesBeforeTop
        pair.lowerSegment.rawWalk)
      pair.upperSegment.rawWalk.edges.tail := by
  rw [List.disjoint_left]
  intro rawEdge lowerResidualMem upperResidualMem
  have lowerFullMem : rawEdge ∈ pair.lowerSegment.rawWalk.edges := by
    rw [RawIncidence.LineTraversal.edges_eq_edgesBeforeTop_append_top]
    simp [lowerResidualMem]
  have upperFullMem : rawEdge ∈ pair.upperSegment.rawWalk.edges := by
    rw [RawIncidence.LineTraversal.edges_eq_incoming_cons_tail]
    simp [upperResidualMem]
  rcases
      (pair.lowerSegment.rawWalk_edge_mem_iff_sourceFiber
        (Equation588OccurrenceOfIndex sequence owner lower).1.2
        pair.lower_edges_exact rawEdge).mp lowerFullMem with
    ⟨lowerLocalEdge, lowerLocalMem, lowerRepresents⟩
  rcases
      (pair.upperSegment.rawWalk_edge_mem_iff_sourceFiber
        (Equation588OccurrenceOfIndex sequence owner upper).1.2
        pair.upper_edges_exact rawEdge).mp upperFullMem with
    ⟨upperLocalEdge, upperLocalMem, upperRepresents⟩
  have pieceNe := equation588OrderedAdjacentSourcePieces_ne
    sequence owner before after lower upper adjacent
  rcases
      (equation588CandidateRawEdgeRepresentsLocal_eq_iff_sameCompressionBond_of_piece_ne
        pieceNe lowerLocalEdge upperLocalEdge rawEdge rawEdge
          lowerRepresents upperRepresents).mp rfl with
    ⟨lowerPort, upperPort, bond, lowerRole, upperRole,
      lowerPortEdge, lowerRawTarget, upperPortEdge, upperRawTarget,
      lowerBoundary, upperBoundary⟩
  let run := equation588GlobalCompressionBondRun bond
  cases lowerRole <;> cases upperRole
  · have lowerPieceEqual := congrArg Sigma.fst lowerBoundary
    have upperPieceEqual := congrArg Sigma.fst upperBoundary
    change (Equation588OccurrenceOfIndex sequence owner lower).1.1 =
      run.lower.1.1 at lowerPieceEqual
    change (Equation588OccurrenceOfIndex sequence owner upper).1.1 =
      run.lower.1.1 at upperPieceEqual
    exact pieceNe (lowerPieceEqual.trans upperPieceEqual.symm)
  · have lowerLineEqual := equation588SourceFiberPort_boundary_sourceLine
      sequence (Equation588OccurrenceOfIndex sequence owner lower)
        lowerLocalEdge lowerLocalMem lowerPort lowerPortEdge bond .leftTop
          lowerBoundary
    let bridgeBond : Equation588GlobalCompressionBond sequence :=
      equation588OrderedAdjacentCompressionBond
        sequence owner before after lower upper adjacent
    have bridgeLowerOccurrence :=
      equation588OrderedAdjacentCompressionBond_run_lower_occurrence
        sequence owner before after lower upper adjacent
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
        (Equation588OccurrenceOfIndex sequence owner lower).1.1 lowerPort
          bond .leftTop lowerBoundaryEdge
    have rawEqualBridge : rawEdge =
        equation588CandidateRawCompressionBondEdge bridgeBond :=
      lowerRawTarget.trans (lowerTargetBond.trans
        (congrArg equation588CandidateRawCompressionBondEdge bondEqual))
    apply equation588OrderedAdjacentSourceSegmentPair_bridge_not_lowerPrefix
      sequence owner pair
    simpa only [bridgeBond] using (rawEqualBridge ▸ lowerResidualMem)
  · have lowerPieceEqual := congrArg Sigma.fst lowerBoundary
    have upperPieceEqual := congrArg Sigma.fst upperBoundary
    change (Equation588OccurrenceOfIndex sequence owner lower).1.1 =
      run.upper.1.1 at lowerPieceEqual
    change (Equation588OccurrenceOfIndex sequence owner upper).1.1 =
      run.lower.1.1 at upperPieceEqual
    have adjacentOrder := equation588OrderedAdjacentSourcePieces_lt
      sequence owner before after lower upper adjacent
    have reverseOrder :
        (Equation588OccurrenceOfIndex sequence owner upper).1.1.1 <
          (Equation588OccurrenceOfIndex sequence owner lower).1.1.1 := by
      calc
        (Equation588OccurrenceOfIndex sequence owner upper).1.1.1 =
            run.lower.1.1.1 := congrArg Subtype.val upperPieceEqual
        _ < run.upper.1.1.1 := run.lower_lt_upper
        _ = (Equation588OccurrenceOfIndex sequence owner lower).1.1.1 :=
          (congrArg Subtype.val lowerPieceEqual).symm
    have adjacentOrderValue :
        (Equation588OccurrenceOfIndex sequence owner lower).1.1.1 <
          (Equation588OccurrenceOfIndex sequence owner upper).1.1.1 :=
      adjacentOrder
    exact (Nat.lt_asymm adjacentOrderValue reverseOrder)
  · have lowerPieceEqual := congrArg Sigma.fst lowerBoundary
    have upperPieceEqual := congrArg Sigma.fst upperBoundary
    change (Equation588OccurrenceOfIndex sequence owner lower).1.1 =
      run.upper.1.1 at lowerPieceEqual
    change (Equation588OccurrenceOfIndex sequence owner upper).1.1 =
      run.upper.1.1 at upperPieceEqual
    exact pieceNe (lowerPieceEqual.trans upperPieceEqual.symm)

/-- The canonical one-bond splice of an ordered adjacent source-segment pair
has duplicate-free raw edge and atom lists.  Every domain-specific premise of
`LineTraversal.splice_nodup` is supplied by the preceding pointwise source,
endpoint, collision-role, and carrier-equivalence theorems. -/
theorem equation588OrderedAdjacentSourceSegmentPair_splicedWalk_nodup
    {before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner)}
    {lower upper : Equation588PushoutLineOccurrenceIndex sequence owner}
    {adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after}
    (pair : Equation588OrderedAdjacentSourceSegmentPair
      sequence owner before after lower upper adjacent) :
    pair.splicedWalk.edges.Nodup ∧ pair.splicedWalk.atoms.Nodup := by
  rcases equation588OrderedAdjacentSourceSegmentPair_raw_edges_nodup
      sequence owner pair with
    ⟨lowerEdgesNodup, upperEdgesNodup⟩
  rcases equation588OrderedAdjacentSourceSegmentPair_raw_atoms_nodup
      sequence owner pair with
    ⟨lowerAtomsNodup, upperAtomsNodup⟩
  exact RawIncidence.LineTraversal.splice_nodup
    pair.lowerSegment.rawWalk pair.upperSegment.rawWalk
    (equation588OrderedAdjacentCompressionBond_parentVia_segments
      sequence owner before after lower upper adjacent
        pair.lowerSegment pair.upperSegment)
    (equation588OrderedAdjacentCompressionBond_owner_eq_lowerTop
      sequence owner before after lower upper adjacent pair.lowerSegment)
    (equation588OrderedAdjacentCompressionBond_owner_eq_upperIncoming
      sequence owner before after lower upper adjacent pair.upperSegment)
    lowerEdgesNodup upperEdgesNodup lowerAtomsNodup upperAtomsNodup
    (equation588OrderedAdjacentSourceSegmentPair_bridge_not_lowerPrefix
      sequence owner pair)
    (equation588OrderedAdjacentSourceSegmentPair_bridge_not_upperTail
      sequence owner pair)
    (equation588OrderedAdjacentSourceSegmentPair_raw_residual_edges_disjoint
      sequence owner pair)
    (equation588OrderedAdjacentSourceSegmentPair_raw_atoms_disjoint
      sequence owner pair)

end

end Section15StructuralEngine

/-! Compatibility API: original regular types and computational entry points
are retained; their proofs and implementation reuse the structural engine. -/

open Boltzmann.Molecule

theorem equation588OrderedAdjacentSourcePieces_lt :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (before after :
      List.{0}
        (@Equation588PushoutLineOccurrenceIndex parameters ell H
          sequence owner))
    (lower upper :
      @Equation588PushoutLineOccurrenceIndex parameters ell H
        sequence owner),
    Eq.{1}
        (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
          sequence owner)
        (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after))) →
      LT.lt.{0}
        (Sigma.fst.{0, 0}
          (Subtype.val.{1}
            (@Equation588OccurrenceOfIndex parameters ell H
              sequence owner lower)))
        (Sigma.fst.{0, 0}
          (Subtype.val.{1}
            (@Equation588OccurrenceOfIndex parameters ell H
              sequence owner upper))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentSourcePieces_lt parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedAdjacentSourcePieces_ne :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (before after :
      List.{0}
        (@Equation588PushoutLineOccurrenceIndex parameters ell H
          sequence owner))
    (lower upper :
      @Equation588PushoutLineOccurrenceIndex parameters ell H
        sequence owner),
    Eq.{1}
        (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
          sequence owner)
        (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after))) →
      Ne.{1}
        (Sigma.fst.{0, 0}
          (Subtype.val.{1}
            (@Equation588OccurrenceOfIndex parameters ell H
              sequence owner lower)))
        (Sigma.fst.{0, 0}
          (Subtype.val.{1}
            (@Equation588OccurrenceOfIndex parameters ell H
              sequence owner upper))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentSourcePieces_ne parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedAdjacentSourceSegmentPair_bridge_not_lowerPrefix :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    {before after :
      List.{0}
        (@Equation588PushoutLineOccurrenceIndex parameters ell H
          sequence owner)}
    {lower upper :
      @Equation588PushoutLineOccurrenceIndex parameters ell H
        sequence owner}
    {adjacent :
      Eq.{1}
        (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
          sequence owner)
        (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after)))}
    (pair :
      @Equation588OrderedAdjacentSourceSegmentPair parameters ell H
        sequence owner before after lower
        upper adjacent),
    ¬Membership.mem.{0, 0}
        (RawIncidence.LineTraversal.edgesBeforeTop
          (@Equation588CandidateRawTraversalSegment.rawWalk parameters ell H
            sequence
            (Sigma.fst.{0, 0}
              (Subtype.val.{1}
                (@Equation588OccurrenceOfIndex parameters ell H
                  sequence owner lower)))
            (Sigma.snd.{0, 0}
              (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                sequence owner
                (@Equation588OccurrenceOfIndex parameters ell H
                  sequence owner lower)))
            (Sigma.snd.{0, 0}
              (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                sequence owner
                (@Equation588OccurrenceOfIndex parameters ell H
                  sequence owner lower)))
            (@Equation588OrderedAdjacentSourceSegmentPair.lowerStart parameters ell H
              sequence owner before after
              lower upper adjacent pair)
            (@Equation588OrderedAdjacentSourceSegmentPair.lowerWalk parameters ell H
              sequence owner before after
              lower upper adjacent pair)
            (@Equation588OrderedAdjacentSourceSegmentPair.lowerSegment parameters ell H
              sequence owner before after
              lower upper adjacent pair)))
        (@equation588CandidateRawCompressionBondEdge parameters ell H
          sequence
          (@equation588OrderedAdjacentCompressionBond parameters ell H
            sequence owner before after
            lower upper adjacent)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentSourceSegmentPair_bridge_not_lowerPrefix parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedAdjacentSourceSegmentPair_bridge_not_upperTail :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    {before after :
      List.{0}
        (@Equation588PushoutLineOccurrenceIndex parameters ell H
          sequence owner)}
    {lower upper :
      @Equation588PushoutLineOccurrenceIndex parameters ell H
        sequence owner}
    {adjacent :
      Eq.{1}
        (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
          sequence owner)
        (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after)))}
    (pair :
      @Equation588OrderedAdjacentSourceSegmentPair parameters ell H
        sequence owner before after lower
        upper adjacent),
    ¬Membership.mem.{0, 0}
        (List.tail.{0}
          (RawIncidence.LineTraversal.edges
            (@Equation588CandidateRawTraversalSegment.rawWalk parameters ell H
              sequence
              (Sigma.fst.{0, 0}
                (Subtype.val.{1}
                  (@Equation588OccurrenceOfIndex parameters ell H
                    sequence owner upper)))
              (Sigma.snd.{0, 0}
                (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                  sequence owner
                  (@Equation588OccurrenceOfIndex parameters ell H
                    sequence owner upper)))
              (Sigma.snd.{0, 0}
                (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                  sequence owner
                  (@Equation588OccurrenceOfIndex parameters ell H
                    sequence owner upper)))
              (@Equation588OrderedAdjacentSourceSegmentPair.upperStart parameters ell H
                sequence owner before after
                lower upper adjacent pair)
              (@Equation588OrderedAdjacentSourceSegmentPair.upperWalk parameters ell H
                sequence owner before after
                lower upper adjacent pair)
              (@Equation588OrderedAdjacentSourceSegmentPair.upperSegment parameters ell H
                sequence owner before after
                lower upper adjacent pair))))
        (@equation588CandidateRawCompressionBondEdge parameters ell H
          sequence
          (@equation588OrderedAdjacentCompressionBond parameters ell H
            sequence owner before after
            lower upper adjacent)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentSourceSegmentPair_bridge_not_upperTail parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedAdjacentSourceSegmentPair_raw_atoms_disjoint :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    {before after :
      List.{0}
        (@Equation588PushoutLineOccurrenceIndex parameters ell H
          sequence owner)}
    {lower upper :
      @Equation588PushoutLineOccurrenceIndex parameters ell H
        sequence owner}
    {adjacent :
      Eq.{1}
        (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
          sequence owner)
        (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after)))}
    (pair :
      @Equation588OrderedAdjacentSourceSegmentPair parameters ell H
        sequence owner before after lower
        upper adjacent),
    List.Disjoint.{0}
      (RawIncidence.LineTraversal.atoms
        (@Equation588CandidateRawTraversalSegment.rawWalk parameters ell H
          sequence
          (Sigma.fst.{0, 0}
            (Subtype.val.{1}
              (@Equation588OccurrenceOfIndex parameters ell H
                sequence owner lower)))
          (Sigma.snd.{0, 0}
            (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
              sequence owner
              (@Equation588OccurrenceOfIndex parameters ell H
                sequence owner lower)))
          (Sigma.snd.{0, 0}
            (@equation588PushoutLineOccurrenceTopEdge parameters ell H
              sequence owner
              (@Equation588OccurrenceOfIndex parameters ell H
                sequence owner lower)))
          (@Equation588OrderedAdjacentSourceSegmentPair.lowerStart parameters ell H
            sequence owner before after
            lower upper adjacent pair)
          (@Equation588OrderedAdjacentSourceSegmentPair.lowerWalk parameters ell H
            sequence owner before after
            lower upper adjacent pair)
          (@Equation588OrderedAdjacentSourceSegmentPair.lowerSegment parameters ell H
            sequence owner before after
            lower upper adjacent pair)))
      (RawIncidence.LineTraversal.atoms
        (@Equation588CandidateRawTraversalSegment.rawWalk parameters ell H
          sequence
          (Sigma.fst.{0, 0}
            (Subtype.val.{1}
              (@Equation588OccurrenceOfIndex parameters ell H
                sequence owner upper)))
          (Sigma.snd.{0, 0}
            (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
              sequence owner
              (@Equation588OccurrenceOfIndex parameters ell H
                sequence owner upper)))
          (Sigma.snd.{0, 0}
            (@equation588PushoutLineOccurrenceTopEdge parameters ell H
              sequence owner
              (@Equation588OccurrenceOfIndex parameters ell H
                sequence owner upper)))
          (@Equation588OrderedAdjacentSourceSegmentPair.upperStart parameters ell H
            sequence owner before after
            lower upper adjacent pair)
          (@Equation588OrderedAdjacentSourceSegmentPair.upperWalk parameters ell H
            sequence owner before after
            lower upper adjacent pair)
          (@Equation588OrderedAdjacentSourceSegmentPair.upperSegment parameters ell H
            sequence owner before after
            lower upper adjacent pair))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentSourceSegmentPair_raw_atoms_disjoint parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedAdjacentSourceSegmentPair_raw_atoms_nodup :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    {before after :
      List.{0}
        (@Equation588PushoutLineOccurrenceIndex parameters ell H
          sequence owner)}
    {lower upper :
      @Equation588PushoutLineOccurrenceIndex parameters ell H
        sequence owner}
    {adjacent :
      Eq.{1}
        (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
          sequence owner)
        (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after)))}
    (pair :
      @Equation588OrderedAdjacentSourceSegmentPair parameters ell H
        sequence owner before after lower
        upper adjacent),
    List.Nodup.{0}
        (RawIncidence.LineTraversal.atoms
          (@Equation588CandidateRawTraversalSegment.rawWalk parameters ell H
            sequence
            (Sigma.fst.{0, 0}
              (Subtype.val.{1}
                (@Equation588OccurrenceOfIndex parameters ell H
                  sequence owner lower)))
            (Sigma.snd.{0, 0}
              (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                sequence owner
                (@Equation588OccurrenceOfIndex parameters ell H
                  sequence owner lower)))
            (Sigma.snd.{0, 0}
              (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                sequence owner
                (@Equation588OccurrenceOfIndex parameters ell H
                  sequence owner lower)))
            (@Equation588OrderedAdjacentSourceSegmentPair.lowerStart parameters ell H
              sequence owner before after
              lower upper adjacent pair)
            (@Equation588OrderedAdjacentSourceSegmentPair.lowerWalk parameters ell H
              sequence owner before after
              lower upper adjacent pair)
            (@Equation588OrderedAdjacentSourceSegmentPair.lowerSegment parameters ell H
              sequence owner before after
              lower upper adjacent pair))) ∧
      List.Nodup.{0}
        (RawIncidence.LineTraversal.atoms
          (@Equation588CandidateRawTraversalSegment.rawWalk parameters ell H
            sequence
            (Sigma.fst.{0, 0}
              (Subtype.val.{1}
                (@Equation588OccurrenceOfIndex parameters ell H
                  sequence owner upper)))
            (Sigma.snd.{0, 0}
              (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                sequence owner
                (@Equation588OccurrenceOfIndex parameters ell H
                  sequence owner upper)))
            (Sigma.snd.{0, 0}
              (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                sequence owner
                (@Equation588OccurrenceOfIndex parameters ell H
                  sequence owner upper)))
            (@Equation588OrderedAdjacentSourceSegmentPair.upperStart parameters ell H
              sequence owner before after
              lower upper adjacent pair)
            (@Equation588OrderedAdjacentSourceSegmentPair.upperWalk parameters ell H
              sequence owner before after
              lower upper adjacent pair)
            (@Equation588OrderedAdjacentSourceSegmentPair.upperSegment parameters ell H
              sequence owner before after
              lower upper adjacent pair))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentSourceSegmentPair_raw_atoms_nodup parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedAdjacentSourceSegmentPair_raw_edges_nodup :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    {before after :
      List.{0}
        (@Equation588PushoutLineOccurrenceIndex parameters ell H
          sequence owner)}
    {lower upper :
      @Equation588PushoutLineOccurrenceIndex parameters ell H
        sequence owner}
    {adjacent :
      Eq.{1}
        (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
          sequence owner)
        (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after)))}
    (pair :
      @Equation588OrderedAdjacentSourceSegmentPair parameters ell H
        sequence owner before after lower
        upper adjacent),
    List.Nodup.{0}
        (RawIncidence.LineTraversal.edges
          (@Equation588CandidateRawTraversalSegment.rawWalk parameters ell H
            sequence
            (Sigma.fst.{0, 0}
              (Subtype.val.{1}
                (@Equation588OccurrenceOfIndex parameters ell H
                  sequence owner lower)))
            (Sigma.snd.{0, 0}
              (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                sequence owner
                (@Equation588OccurrenceOfIndex parameters ell H
                  sequence owner lower)))
            (Sigma.snd.{0, 0}
              (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                sequence owner
                (@Equation588OccurrenceOfIndex parameters ell H
                  sequence owner lower)))
            (@Equation588OrderedAdjacentSourceSegmentPair.lowerStart parameters ell H
              sequence owner before after
              lower upper adjacent pair)
            (@Equation588OrderedAdjacentSourceSegmentPair.lowerWalk parameters ell H
              sequence owner before after
              lower upper adjacent pair)
            (@Equation588OrderedAdjacentSourceSegmentPair.lowerSegment parameters ell H
              sequence owner before after
              lower upper adjacent pair))) ∧
      List.Nodup.{0}
        (RawIncidence.LineTraversal.edges
          (@Equation588CandidateRawTraversalSegment.rawWalk parameters ell H
            sequence
            (Sigma.fst.{0, 0}
              (Subtype.val.{1}
                (@Equation588OccurrenceOfIndex parameters ell H
                  sequence owner upper)))
            (Sigma.snd.{0, 0}
              (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                sequence owner
                (@Equation588OccurrenceOfIndex parameters ell H
                  sequence owner upper)))
            (Sigma.snd.{0, 0}
              (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                sequence owner
                (@Equation588OccurrenceOfIndex parameters ell H
                  sequence owner upper)))
            (@Equation588OrderedAdjacentSourceSegmentPair.upperStart parameters ell H
              sequence owner before after
              lower upper adjacent pair)
            (@Equation588OrderedAdjacentSourceSegmentPair.upperWalk parameters ell H
              sequence owner before after
              lower upper adjacent pair)
            (@Equation588OrderedAdjacentSourceSegmentPair.upperSegment parameters ell H
              sequence owner before after
              lower upper adjacent pair))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentSourceSegmentPair_raw_edges_nodup parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedAdjacentSourceSegmentPair_raw_residual_edges_disjoint :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    {before after :
      List.{0}
        (@Equation588PushoutLineOccurrenceIndex parameters ell H
          sequence owner)}
    {lower upper :
      @Equation588PushoutLineOccurrenceIndex parameters ell H
        sequence owner}
    {adjacent :
      Eq.{1}
        (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
          sequence owner)
        (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after)))}
    (pair :
      @Equation588OrderedAdjacentSourceSegmentPair parameters ell H
        sequence owner before after lower
        upper adjacent),
    List.Disjoint.{0}
      (RawIncidence.LineTraversal.edgesBeforeTop
        (@Equation588CandidateRawTraversalSegment.rawWalk parameters ell H
          sequence
          (Sigma.fst.{0, 0}
            (Subtype.val.{1}
              (@Equation588OccurrenceOfIndex parameters ell H
                sequence owner lower)))
          (Sigma.snd.{0, 0}
            (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
              sequence owner
              (@Equation588OccurrenceOfIndex parameters ell H
                sequence owner lower)))
          (Sigma.snd.{0, 0}
            (@equation588PushoutLineOccurrenceTopEdge parameters ell H
              sequence owner
              (@Equation588OccurrenceOfIndex parameters ell H
                sequence owner lower)))
          (@Equation588OrderedAdjacentSourceSegmentPair.lowerStart parameters ell H
            sequence owner before after
            lower upper adjacent pair)
          (@Equation588OrderedAdjacentSourceSegmentPair.lowerWalk parameters ell H
            sequence owner before after
            lower upper adjacent pair)
          (@Equation588OrderedAdjacentSourceSegmentPair.lowerSegment parameters ell H
            sequence owner before after
            lower upper adjacent pair)))
      (List.tail.{0}
        (RawIncidence.LineTraversal.edges
          (@Equation588CandidateRawTraversalSegment.rawWalk parameters ell H
            sequence
            (Sigma.fst.{0, 0}
              (Subtype.val.{1}
                (@Equation588OccurrenceOfIndex parameters ell H
                  sequence owner upper)))
            (Sigma.snd.{0, 0}
              (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                sequence owner
                (@Equation588OccurrenceOfIndex parameters ell H
                  sequence owner upper)))
            (Sigma.snd.{0, 0}
              (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                sequence owner
                (@Equation588OccurrenceOfIndex parameters ell H
                  sequence owner upper)))
            (@Equation588OrderedAdjacentSourceSegmentPair.upperStart parameters ell H
              sequence owner before after
              lower upper adjacent pair)
            (@Equation588OrderedAdjacentSourceSegmentPair.upperWalk parameters ell H
              sequence owner before after
              lower upper adjacent pair)
            (@Equation588OrderedAdjacentSourceSegmentPair.upperSegment parameters ell H
              sequence owner before after
              lower upper adjacent pair)))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentSourceSegmentPair_raw_residual_edges_disjoint parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedAdjacentSourceSegmentPair_splicedWalk_nodup :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    {before after :
      List.{0}
        (@Equation588PushoutLineOccurrenceIndex parameters ell H
          sequence owner)}
    {lower upper :
      @Equation588PushoutLineOccurrenceIndex parameters ell H
        sequence owner}
    {adjacent :
      Eq.{1}
        (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
          sequence owner)
        (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after)))}
    (pair :
      @Equation588OrderedAdjacentSourceSegmentPair parameters ell H
        sequence owner before after lower
        upper adjacent),
    List.Nodup.{0}
        (RawIncidence.LineTraversal.edges
          (@Equation588OrderedAdjacentSourceSegmentPair.splicedWalk parameters ell H
            sequence owner before after
            lower upper adjacent pair)) ∧
      List.Nodup.{0}
        (RawIncidence.LineTraversal.atoms
          (@Equation588OrderedAdjacentSourceSegmentPair.splicedWalk parameters ell H
            sequence owner before after
            lower upper adjacent pair)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentSourceSegmentPair_splicedWalk_nodup parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588SourceFiberPort_boundary_sourceLine
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    {owner' : Equation588PushoutLine sequence}
    (occurrence : Equation588PushoutLineOccurrence sequence owner')
    (localEdge :
      (sequence.pieces occurrence.1.1).1.data.incidence.Edge)
    (localMem : localEdge ∈
      (sequence.pieces occurrence.1.1).1.data.incidence.edgesOfLine
        occurrence.1.2)
    (port : (sequence.pieces occurrence.1.1).1.data.incidence.Port)
    (portEdge :
      (sequence.pieces occurrence.1.1).1.data.incidence.portEdge port =
        localEdge)
    (bond : Equation588GlobalCompressionBond sequence)
    (role : Equation588MatchedEndRoleTag)
    (boundary :
      (⟨occurrence.1.1, port⟩ : Equation588TaggedPort sequence) =
        equation588GlobalCompressionBoundaryPort (bond, role)) :
    occurrence.1 =
      match role with
      | .leftTop => (equation588GlobalCompressionBondRun bond).lower.1
      | .rightBottom =>
          (equation588GlobalCompressionBondRun bond).upper.1 := by
  cases role with
  | leftTop =>
      exact Section15StructuralEngine.equation588SourceFiberPort_boundary_sourceLine
        (Section15StructuralSequence.ofRegular sequence) occurrence localEdge localMem port portEdge
        bond .leftTop boundary
  | rightBottom =>
      exact Section15StructuralEngine.equation588SourceFiberPort_boundary_sourceLine
        (Section15StructuralSequence.ofRegular sequence) occurrence localEdge localMem port portEdge
        bond .rightBottom boundary

end Boltzmann.HardSphere
