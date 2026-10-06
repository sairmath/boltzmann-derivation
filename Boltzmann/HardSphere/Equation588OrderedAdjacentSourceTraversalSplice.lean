module

public import Boltzmann.HardSphere.Equation588CandidateSourceTraversalLift
public import Boltzmann.HardSphere.Equation588OrderedAdjacentCompressionBond

/-!
# Equation (5.88): ordered adjacent source-traversal splice

This module gives the exact local traversal splice attached to two consecutive
nonempty occurrence indices of one pushout line.  Both source occurrences are
recovered through the inverse of the established occurrence/index equivalence.
The adjacent-index compression bond is then identified pointwise with the
lower lifted segment's top target and the upper lifted segment's incoming
target, retaining the exact dependent owner throughout.

The lower top port and upper incoming port are identified with the bond's
`.leftTop` and `.rightBottom` boundary ports.  Consequently, the compression
bond is oriented from the upper segment's initial raw atom to the lower
segment's terminal raw atom.  These endpoint identities supply precisely the
`ParentVia` and two line-owner equalities required by
`RawIncidence.LineTraversal.splice`.  A dependent data carrier selects both
source traversals and their raw lifts while retaining each source traversal's
edge and atom nodup certificates and exact source edge-fiber equality.

Every occurrence/index conversion and candidate-carrier conversion remains
explicit; no cardinality identity is used to infer a pointwise fact.  This
module proves only the local two-segment splice.  It does not prove nodup or
full raw edge-fiber coverage for the spliced traversal,
`LinePathWellFormed`, layer or link data, a molecule or representative, or
equation (5.88).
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

/-- The literal source occurrence recovered from an exact occurrence index
through the inverse of the established carrier equivalence. -/
abbrev Equation588OccurrenceOfIndex
    (index : Equation588PushoutLineOccurrenceIndex sequence owner) :
    Equation588PushoutLineOccurrence sequence owner :=
  (equation588PushoutLineOccurrenceEquivIndex sequence owner).symm index

/-- Mapping a recovered occurrence back to its index returns the supplied
index exactly. -/
@[simp] theorem equation588OccurrenceOfIndex_index
    (index : Equation588PushoutLineOccurrenceIndex sequence owner) :
    equation588PushoutLineOccurrenceEquivIndex sequence owner
        (Equation588OccurrenceOfIndex sequence owner index) = index :=
  (equation588PushoutLineOccurrenceEquivIndex sequence owner).apply_symm_apply
    index

/-- Index nonemptiness is exactly literal nonemptiness of the recovered
source occurrence. -/
theorem equation588OccurrenceOfIndex_nonempty
    (index : Equation588PushoutLineOccurrenceIndex sequence owner)
    (nonempty :
      Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner index) :
    ¬ Equation588PushoutLineOccurrenceIsEmpty
      (Equation588OccurrenceOfIndex sequence owner index) :=
  nonempty

/-- The lower occurrence of the adjacent compression run is exactly the
occurrence recovered from the supplied lower index. -/
theorem equation588OrderedAdjacentCompressionBond_run_lower_occurrence
    (before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner))
    (lower upper : Equation588PushoutLineOccurrenceIndex sequence owner)
    (adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after) :
    (equation588GlobalCompressionBondRun
      (equation588OrderedAdjacentCompressionBond
        sequence owner before after lower upper adjacent)).lower =
      Equation588OccurrenceOfIndex sequence owner lower := by
  apply (equation588PushoutLineOccurrenceEquivIndex sequence owner).injective
  simp

/-- The upper occurrence of the adjacent compression run is exactly the
occurrence recovered from the supplied upper index. -/
theorem equation588OrderedAdjacentCompressionBond_run_upper_occurrence
    (before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner))
    (lower upper : Equation588PushoutLineOccurrenceIndex sequence owner)
    (adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after) :
    (equation588GlobalCompressionBondRun
      (equation588OrderedAdjacentCompressionBond
        sequence owner before after lower upper adjacent)).upper =
      Equation588OccurrenceOfIndex sequence owner upper := by
  apply (equation588PushoutLineOccurrenceEquivIndex sequence owner).injective
  simp

/-- The left-top boundary edge of the adjacent compression bond is exactly
the recovered lower occurrence's top edge. -/
theorem equation588OrderedAdjacentCompressionBond_leftTop_boundary
    (before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner))
    (lower upper : Equation588PushoutLineOccurrenceIndex sequence owner)
    (adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after) :
    equation588GlobalCompressionBoundaryEdgeByRole
        (equation588OrderedAdjacentCompressionBond
          sequence owner before after lower upper adjacent) .leftTop =
      equation588PushoutLineOccurrenceTopEdge
        (Equation588OccurrenceOfIndex sequence owner lower) := by
  rw [equation588GlobalCompressionBoundaryEdgeByRole]
  exact congrArg equation588PushoutLineOccurrenceTopEdge
    (equation588OrderedAdjacentCompressionBond_run_lower_occurrence
      sequence owner before after lower upper adjacent)

/-- The right-bottom boundary edge of the adjacent compression bond is
exactly the recovered upper occurrence's bottom edge. -/
theorem equation588OrderedAdjacentCompressionBond_rightBottom_boundary
    (before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner))
    (lower upper : Equation588PushoutLineOccurrenceIndex sequence owner)
    (adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after) :
    equation588GlobalCompressionBoundaryEdgeByRole
        (equation588OrderedAdjacentCompressionBond
          sequence owner before after lower upper adjacent) .rightBottom =
      equation588PushoutLineOccurrenceBottomEdge
        (Equation588OccurrenceOfIndex sequence owner upper) := by
  rw [equation588GlobalCompressionBoundaryEdgeByRole]
  exact congrArg equation588PushoutLineOccurrenceBottomEdge
    (equation588OrderedAdjacentCompressionBond_run_upper_occurrence
      sequence owner before after lower upper adjacent)

/-- The lifted lower source segment's top target is exactly the implemented
raw edge of the adjacent compression bond. -/
theorem equation588OrderedAdjacentLowerSegment_top_target_eq_bridge
    (before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner))
    (lower upper : Equation588PushoutLineOccurrenceIndex sequence owner)
    (adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after)
    {startAtom :
      (sequence.pieces
        (Equation588OccurrenceOfIndex sequence owner lower).1.1).1.data.incidence.Atom}
    {walk :
      (sequence.pieces
        (Equation588OccurrenceOfIndex sequence owner lower).1.1).1.data.incidence.LineTraversal
        (equation588PushoutLineOccurrenceBottomEdge
          (Equation588OccurrenceOfIndex sequence owner lower)).2
        startAtom
        (equation588PushoutLineOccurrenceTopEdge
          (Equation588OccurrenceOfIndex sequence owner lower)).2}
    (segment : Equation588CandidateRawTraversalSegment
      (Equation588OccurrenceOfIndex sequence owner lower).1.1 walk) :
    equation588CandidateRawPortTargetEdge
        (Equation588OccurrenceOfIndex sequence owner lower).1.1 segment.topPort =
      equation588CandidateRawCompressionBondEdge
        (equation588OrderedAdjacentCompressionBond
          sequence owner before after lower upper adjacent) := by
  apply equation588CandidateRawPortTargetEdge_eq_compression_of_boundary
    (Equation588OccurrenceOfIndex sequence owner lower).1.1 segment.topPort
      (equation588OrderedAdjacentCompressionBond
        sequence owner before after lower upper adjacent) .leftTop
  exact segment.top_taggedPortEdge.trans
    (equation588OrderedAdjacentCompressionBond_leftTop_boundary
      sequence owner before after lower upper adjacent).symm

/-- The lifted upper source segment's incoming target is exactly the
implemented raw edge of the adjacent compression bond. -/
theorem equation588OrderedAdjacentUpperSegment_incoming_target_eq_bridge
    (before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner))
    (lower upper : Equation588PushoutLineOccurrenceIndex sequence owner)
    (adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after)
    {startAtom :
      (sequence.pieces
        (Equation588OccurrenceOfIndex sequence owner upper).1.1).1.data.incidence.Atom}
    {walk :
      (sequence.pieces
        (Equation588OccurrenceOfIndex sequence owner upper).1.1).1.data.incidence.LineTraversal
        (equation588PushoutLineOccurrenceBottomEdge
          (Equation588OccurrenceOfIndex sequence owner upper)).2
        startAtom
        (equation588PushoutLineOccurrenceTopEdge
          (Equation588OccurrenceOfIndex sequence owner upper)).2}
    (segment : Equation588CandidateRawTraversalSegment
      (Equation588OccurrenceOfIndex sequence owner upper).1.1 walk) :
    equation588CandidateRawPortTargetEdge
        (Equation588OccurrenceOfIndex sequence owner upper).1.1
          segment.incomingPort =
      equation588CandidateRawCompressionBondEdge
        (equation588OrderedAdjacentCompressionBond
          sequence owner before after lower upper adjacent) := by
  apply equation588CandidateRawPortTargetEdge_eq_compression_of_boundary
    (Equation588OccurrenceOfIndex sequence owner upper).1.1
      segment.incomingPort
      (equation588OrderedAdjacentCompressionBond
        sequence owner before after lower upper adjacent) .rightBottom
  exact segment.incoming_taggedPortEdge.trans
    (equation588OrderedAdjacentCompressionBond_rightBottom_boundary
      sequence owner before after lower upper adjacent).symm

/-- The lower segment's explicit top port is the adjacent bond's exact
left-top boundary port. -/
theorem equation588OrderedAdjacentLowerSegment_topPort_eq_leftTopBoundary
    (before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner))
    (lower upper : Equation588PushoutLineOccurrenceIndex sequence owner)
    (adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after)
    {startAtom :
      (sequence.pieces
        (Equation588OccurrenceOfIndex sequence owner lower).1.1).1.data.incidence.Atom}
    {walk :
      (sequence.pieces
        (Equation588OccurrenceOfIndex sequence owner lower).1.1).1.data.incidence.LineTraversal
        (equation588PushoutLineOccurrenceBottomEdge
          (Equation588OccurrenceOfIndex sequence owner lower)).2
        startAtom
        (equation588PushoutLineOccurrenceTopEdge
          (Equation588OccurrenceOfIndex sequence owner lower)).2}
    (segment : Equation588CandidateRawTraversalSegment
      (Equation588OccurrenceOfIndex sequence owner lower).1.1 walk) :
    (⟨(Equation588OccurrenceOfIndex sequence owner lower).1.1,
        segment.topPort⟩ : Equation588TaggedPort sequence) =
      equation588GlobalCompressionBoundaryPort
        (equation588OrderedAdjacentCompressionBond
            sequence owner before after lower upper adjacent,
          .leftTop) := by
  apply equation588TaggedPort_eq_globalCompressionBoundaryPort_of_edge_eq
  exact segment.top_taggedPortEdge.trans
    (equation588OrderedAdjacentCompressionBond_leftTop_boundary
      sequence owner before after lower upper adjacent).symm

/-- The upper segment's explicit incoming port is the adjacent bond's exact
right-bottom boundary port. -/
theorem equation588OrderedAdjacentUpperSegment_incomingPort_eq_rightBottomBoundary
    (before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner))
    (lower upper : Equation588PushoutLineOccurrenceIndex sequence owner)
    (adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after)
    {startAtom :
      (sequence.pieces
        (Equation588OccurrenceOfIndex sequence owner upper).1.1).1.data.incidence.Atom}
    {walk :
      (sequence.pieces
        (Equation588OccurrenceOfIndex sequence owner upper).1.1).1.data.incidence.LineTraversal
        (equation588PushoutLineOccurrenceBottomEdge
          (Equation588OccurrenceOfIndex sequence owner upper)).2
        startAtom
        (equation588PushoutLineOccurrenceTopEdge
          (Equation588OccurrenceOfIndex sequence owner upper)).2}
    (segment : Equation588CandidateRawTraversalSegment
      (Equation588OccurrenceOfIndex sequence owner upper).1.1 walk) :
    (⟨(Equation588OccurrenceOfIndex sequence owner upper).1.1,
        segment.incomingPort⟩ : Equation588TaggedPort sequence) =
      equation588GlobalCompressionBoundaryPort
        (equation588OrderedAdjacentCompressionBond
            sequence owner before after lower upper adjacent,
          .rightBottom) := by
  apply equation588TaggedPort_eq_globalCompressionBoundaryPort_of_edge_eq
  exact segment.incoming_taggedPortEdge.trans
    (equation588OrderedAdjacentCompressionBond_rightBottom_boundary
      sequence owner before after lower upper adjacent).symm

/-- The parent atom of the adjacent compression bond is exactly the encoded
initial atom of the upper source segment. -/
theorem equation588OrderedAdjacentCompressionBond_parentAtom_eq_upperStart
    (before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner))
    (lower upper : Equation588PushoutLineOccurrenceIndex sequence owner)
    (adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after)
    {upperStart :
      (sequence.pieces
        (Equation588OccurrenceOfIndex sequence owner upper).1.1).1.data.incidence.Atom}
    {upperWalk :
      (sequence.pieces
        (Equation588OccurrenceOfIndex sequence owner upper).1.1).1.data.incidence.LineTraversal
        (equation588PushoutLineOccurrenceBottomEdge
          (Equation588OccurrenceOfIndex sequence owner upper)).2
        upperStart
        (equation588PushoutLineOccurrenceTopEdge
          (Equation588OccurrenceOfIndex sequence owner upper)).2}
    (upperSegment : Equation588CandidateRawTraversalSegment
      (Equation588OccurrenceOfIndex sequence owner upper).1.1 upperWalk) :
    equation588CandidateRawCompressionBondParentAtom
        (equation588OrderedAdjacentCompressionBond
          sequence owner before after lower upper adjacent) =
      equation588CandidateRawAtom
        (Equation588OccurrenceOfIndex sequence owner upper).1.1 upperStart := by
  have portEqual :=
    equation588OrderedAdjacentUpperSegment_incomingPort_eq_rightBottomBoundary
      sequence owner before after lower upper adjacent upperSegment
  rw [equation588CandidateRawCompressionBondParentAtom, ← portEqual,
    equation588CandidateRawAtom]
  apply congrArg (equation588TaggedAtomEquivIdentity sequence)
  apply Sigma.ext
  · rfl
  · exact heq_of_eq upperSegment.incomingPort_atom

/-- The child atom of the adjacent compression bond is exactly the terminal
atom of the lifted lower source segment. -/
theorem equation588OrderedAdjacentCompressionBond_childAtom_eq_lowerTerminal
    (before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner))
    (lower upper : Equation588PushoutLineOccurrenceIndex sequence owner)
    (adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after)
    {lowerStart :
      (sequence.pieces
        (Equation588OccurrenceOfIndex sequence owner lower).1.1).1.data.incidence.Atom}
    {lowerWalk :
      (sequence.pieces
        (Equation588OccurrenceOfIndex sequence owner lower).1.1).1.data.incidence.LineTraversal
        (equation588PushoutLineOccurrenceBottomEdge
          (Equation588OccurrenceOfIndex sequence owner lower)).2
        lowerStart
        (equation588PushoutLineOccurrenceTopEdge
          (Equation588OccurrenceOfIndex sequence owner lower)).2}
    (lowerSegment : Equation588CandidateRawTraversalSegment
      (Equation588OccurrenceOfIndex sequence owner lower).1.1 lowerWalk) :
    equation588CandidateRawCompressionBondChildAtom
        (equation588OrderedAdjacentCompressionBond
          sequence owner before after lower upper adjacent) =
      RawIncidence.LineTraversal.terminalAtom lowerSegment.rawWalk := by
  calc
    equation588CandidateRawCompressionBondChildAtom
        (equation588OrderedAdjacentCompressionBond
          sequence owner before after lower upper adjacent) =
        equation588CandidateRawAtom
          (Equation588OccurrenceOfIndex sequence owner lower).1.1
          (RawIncidence.LineTraversal.terminalAtom lowerWalk) := by
      have portEqual :=
        equation588OrderedAdjacentLowerSegment_topPort_eq_leftTopBoundary
          sequence owner before after lower upper adjacent lowerSegment
      rw [equation588CandidateRawCompressionBondChildAtom, ← portEqual,
        equation588CandidateRawAtom]
      apply congrArg (equation588TaggedAtomEquivIdentity sequence)
      apply Sigma.ext
      · rfl
      · exact heq_of_eq lowerSegment.topPort_atom
    _ = RawIncidence.LineTraversal.terminalAtom lowerSegment.rawWalk :=
      lowerSegment.terminal_atom_exact.symm

/-- The adjacent compression edge gives the exact splice orientation: the
upper segment starts at the parent and the lower segment ends at the child. -/
theorem equation588OrderedAdjacentCompressionBond_parentVia_segments
    (before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner))
    (lower upper : Equation588PushoutLineOccurrenceIndex sequence owner)
    (adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after)
    {lowerStart :
      (sequence.pieces
        (Equation588OccurrenceOfIndex sequence owner lower).1.1).1.data.incidence.Atom}
    {lowerWalk :
      (sequence.pieces
        (Equation588OccurrenceOfIndex sequence owner lower).1.1).1.data.incidence.LineTraversal
        (equation588PushoutLineOccurrenceBottomEdge
          (Equation588OccurrenceOfIndex sequence owner lower)).2
        lowerStart
        (equation588PushoutLineOccurrenceTopEdge
          (Equation588OccurrenceOfIndex sequence owner lower)).2}
    (lowerSegment : Equation588CandidateRawTraversalSegment
      (Equation588OccurrenceOfIndex sequence owner lower).1.1 lowerWalk)
    {upperStart :
      (sequence.pieces
        (Equation588OccurrenceOfIndex sequence owner upper).1.1).1.data.incidence.Atom}
    {upperWalk :
      (sequence.pieces
        (Equation588OccurrenceOfIndex sequence owner upper).1.1).1.data.incidence.LineTraversal
        (equation588PushoutLineOccurrenceBottomEdge
          (Equation588OccurrenceOfIndex sequence owner upper)).2
        upperStart
        (equation588PushoutLineOccurrenceTopEdge
          (Equation588OccurrenceOfIndex sequence owner upper)).2}
    (upperSegment : Equation588CandidateRawTraversalSegment
      (Equation588OccurrenceOfIndex sequence owner upper).1.1 upperWalk) :
    (equation588CandidateRawIncidence sequence).ParentVia
      (equation588CandidateRawCompressionBondEdge
        (equation588OrderedAdjacentCompressionBond
          sequence owner before after lower upper adjacent))
      (equation588CandidateRawAtom
        (Equation588OccurrenceOfIndex sequence owner upper).1.1 upperStart)
      (RawIncidence.LineTraversal.terminalAtom lowerSegment.rawWalk) := by
  have parentEqual :=
    equation588OrderedAdjacentCompressionBond_parentAtom_eq_upperStart
      sequence owner before after lower upper adjacent upperSegment
  have childEqual :=
    equation588OrderedAdjacentCompressionBond_childAtom_eq_lowerTerminal
      sequence owner before after lower upper adjacent lowerSegment
  have parentVia := equation588CandidateRawCompressionBond_parentVia
    (equation588OrderedAdjacentCompressionBond
      sequence owner before after lower upper adjacent)
  rw [parentEqual, childEqual] at parentVia
  exact parentVia

/-- The adjacent compression edge and the lower segment's top target have the
same raw line owner, as required by traversal splicing. -/
theorem equation588OrderedAdjacentCompressionBond_owner_eq_lowerTop
    (before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner))
    (lower upper : Equation588PushoutLineOccurrenceIndex sequence owner)
    (adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after)
    {startAtom :
      (sequence.pieces
        (Equation588OccurrenceOfIndex sequence owner lower).1.1).1.data.incidence.Atom}
    {walk :
      (sequence.pieces
        (Equation588OccurrenceOfIndex sequence owner lower).1.1).1.data.incidence.LineTraversal
        (equation588PushoutLineOccurrenceBottomEdge
          (Equation588OccurrenceOfIndex sequence owner lower)).2
        startAtom
        (equation588PushoutLineOccurrenceTopEdge
          (Equation588OccurrenceOfIndex sequence owner lower)).2}
    (segment : Equation588CandidateRawTraversalSegment
      (Equation588OccurrenceOfIndex sequence owner lower).1.1 walk) :
    (equation588CandidateRawIncidence sequence).lineOfEdge
        (equation588CandidateRawCompressionBondEdge
          (equation588OrderedAdjacentCompressionBond
            sequence owner before after lower upper adjacent)) =
      (equation588CandidateRawIncidence sequence).lineOfEdge
        (equation588CandidateRawPortTargetEdge
          (Equation588OccurrenceOfIndex sequence owner lower).1.1
          segment.topPort) :=
  congrArg (equation588CandidateRawIncidence sequence).lineOfEdge
    (equation588OrderedAdjacentLowerSegment_top_target_eq_bridge
      sequence owner before after lower upper adjacent segment).symm

/-- The adjacent compression edge and the upper segment's incoming target
have the same raw line owner, as required by traversal splicing. -/
theorem equation588OrderedAdjacentCompressionBond_owner_eq_upperIncoming
    (before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner))
    (lower upper : Equation588PushoutLineOccurrenceIndex sequence owner)
    (adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after)
    {startAtom :
      (sequence.pieces
        (Equation588OccurrenceOfIndex sequence owner upper).1.1).1.data.incidence.Atom}
    {walk :
      (sequence.pieces
        (Equation588OccurrenceOfIndex sequence owner upper).1.1).1.data.incidence.LineTraversal
        (equation588PushoutLineOccurrenceBottomEdge
          (Equation588OccurrenceOfIndex sequence owner upper)).2
        startAtom
        (equation588PushoutLineOccurrenceTopEdge
          (Equation588OccurrenceOfIndex sequence owner upper)).2}
    (segment : Equation588CandidateRawTraversalSegment
      (Equation588OccurrenceOfIndex sequence owner upper).1.1 walk) :
    (equation588CandidateRawIncidence sequence).lineOfEdge
        (equation588CandidateRawCompressionBondEdge
          (equation588OrderedAdjacentCompressionBond
            sequence owner before after lower upper adjacent)) =
      (equation588CandidateRawIncidence sequence).lineOfEdge
        (equation588CandidateRawPortTargetEdge
          (Equation588OccurrenceOfIndex sequence owner upper).1.1
          segment.incomingPort) :=
  congrArg (equation588CandidateRawIncidence sequence).lineOfEdge
    (equation588OrderedAdjacentUpperSegment_incoming_target_eq_bridge
      sequence owner before after lower upper adjacent segment).symm

/-- Splice two lifted adjacent source traversals through their exact
compression edge, using the pointwise orientation and owner certificates. -/
def equation588OrderedAdjacentRawTraversalSplice
    (before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner))
    (lower upper : Equation588PushoutLineOccurrenceIndex sequence owner)
    (adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after)
    {lowerStart :
      (sequence.pieces
        (Equation588OccurrenceOfIndex sequence owner lower).1.1).1.data.incidence.Atom}
    {lowerWalk :
      (sequence.pieces
        (Equation588OccurrenceOfIndex sequence owner lower).1.1).1.data.incidence.LineTraversal
        (equation588PushoutLineOccurrenceBottomEdge
          (Equation588OccurrenceOfIndex sequence owner lower)).2
        lowerStart
        (equation588PushoutLineOccurrenceTopEdge
          (Equation588OccurrenceOfIndex sequence owner lower)).2}
    (lowerSegment : Equation588CandidateRawTraversalSegment
      (Equation588OccurrenceOfIndex sequence owner lower).1.1 lowerWalk)
    {upperStart :
      (sequence.pieces
        (Equation588OccurrenceOfIndex sequence owner upper).1.1).1.data.incidence.Atom}
    {upperWalk :
      (sequence.pieces
        (Equation588OccurrenceOfIndex sequence owner upper).1.1).1.data.incidence.LineTraversal
        (equation588PushoutLineOccurrenceBottomEdge
          (Equation588OccurrenceOfIndex sequence owner upper)).2
        upperStart
        (equation588PushoutLineOccurrenceTopEdge
          (Equation588OccurrenceOfIndex sequence owner upper)).2}
    (upperSegment : Equation588CandidateRawTraversalSegment
      (Equation588OccurrenceOfIndex sequence owner upper).1.1 upperWalk) :
    (equation588CandidateRawIncidence sequence).LineTraversal
      (equation588CandidateRawPortTargetEdge
        (Equation588OccurrenceOfIndex sequence owner lower).1.1
        lowerSegment.incomingPort)
      (equation588CandidateRawAtom
        (Equation588OccurrenceOfIndex sequence owner lower).1.1 lowerStart)
      (equation588CandidateRawPortTargetEdge
        (Equation588OccurrenceOfIndex sequence owner upper).1.1
        upperSegment.topPort) :=
  RawIncidence.LineTraversal.splice lowerSegment.rawWalk upperSegment.rawWalk
    (equation588OrderedAdjacentCompressionBond_parentVia_segments
      sequence owner before after lower upper adjacent
        lowerSegment upperSegment)
    (equation588OrderedAdjacentCompressionBond_owner_eq_lowerTop
      sequence owner before after lower upper adjacent lowerSegment)
    (equation588OrderedAdjacentCompressionBond_owner_eq_upperIncoming
      sequence owner before after lower upper adjacent upperSegment)

/-- Dependent source and raw-segment data for one explicit adjacent pair.
Both source traversals retain their own nodup and exact edge-fiber facts. -/
structure Equation588OrderedAdjacentSourceSegmentPair
    (before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner))
    (lower upper : Equation588PushoutLineOccurrenceIndex sequence owner)
    (adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after) where
  lowerStart :
    (sequence.pieces
      (Equation588OccurrenceOfIndex sequence owner lower).1.1).1.data.incidence.Atom
  lowerWalk :
    (sequence.pieces
      (Equation588OccurrenceOfIndex sequence owner lower).1.1).1.data.incidence.LineTraversal
      (equation588PushoutLineOccurrenceBottomEdge
        (Equation588OccurrenceOfIndex sequence owner lower)).2
      lowerStart
      (equation588PushoutLineOccurrenceTopEdge
        (Equation588OccurrenceOfIndex sequence owner lower)).2
  lower_edges_nodup : lowerWalk.edges.Nodup
  lower_atoms_nodup : lowerWalk.atoms.Nodup
  lower_edges_exact : lowerWalk.edges.toFinset =
    (sequence.pieces
      (Equation588OccurrenceOfIndex sequence owner lower).1.1).1.data.incidence.edgesOfLine
      (Equation588OccurrenceOfIndex sequence owner lower).1.2
  lowerSegment : Equation588CandidateRawTraversalSegment
    (Equation588OccurrenceOfIndex sequence owner lower).1.1 lowerWalk
  upperStart :
    (sequence.pieces
      (Equation588OccurrenceOfIndex sequence owner upper).1.1).1.data.incidence.Atom
  upperWalk :
    (sequence.pieces
      (Equation588OccurrenceOfIndex sequence owner upper).1.1).1.data.incidence.LineTraversal
      (equation588PushoutLineOccurrenceBottomEdge
        (Equation588OccurrenceOfIndex sequence owner upper)).2
      upperStart
      (equation588PushoutLineOccurrenceTopEdge
        (Equation588OccurrenceOfIndex sequence owner upper)).2
  upper_edges_nodup : upperWalk.edges.Nodup
  upper_atoms_nodup : upperWalk.atoms.Nodup
  upper_edges_exact : upperWalk.edges.toFinset =
    (sequence.pieces
      (Equation588OccurrenceOfIndex sequence owner upper).1.1).1.data.incidence.edgesOfLine
      (Equation588OccurrenceOfIndex sequence owner upper).1.2
  upperSegment : Equation588CandidateRawTraversalSegment
    (Equation588OccurrenceOfIndex sequence owner upper).1.1 upperWalk

/-- Every explicit adjacent pair supplies dependent source traversals and
their exact lifted raw segments. -/
theorem equation588OrderedAdjacentSourceSegmentPair_nonempty
    (before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner))
    (lower upper : Equation588PushoutLineOccurrenceIndex sequence owner)
    (adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after) :
    Nonempty (Equation588OrderedAdjacentSourceSegmentPair
      sequence owner before after lower upper adjacent) := by
  have spec := equation588OrderedNonemptyOccurrenceIndices_adjacent_spec
    sequence owner before after lower upper adjacent
  have lowerNonempty :
      ¬ Equation588PushoutLineOccurrenceIsEmpty
        (Equation588OccurrenceOfIndex sequence owner lower) :=
    equation588OccurrenceOfIndex_nonempty sequence owner lower spec.1
  have upperNonempty :
      ¬ Equation588PushoutLineOccurrenceIsEmpty
        (Equation588OccurrenceOfIndex sequence owner upper) :=
    equation588OccurrenceOfIndex_nonempty sequence owner upper spec.2.1
  rcases equation588CandidateRawTraversalSegment_exists_of_nonempty_occurrence
      (Equation588OccurrenceOfIndex sequence owner lower) lowerNonempty with
    ⟨lowerStart, lowerWalk, lowerEdgesNodup, lowerAtomsNodup,
      lowerEdgesExact, ⟨lowerSegment⟩⟩
  rcases equation588CandidateRawTraversalSegment_exists_of_nonempty_occurrence
      (Equation588OccurrenceOfIndex sequence owner upper) upperNonempty with
    ⟨upperStart, upperWalk, upperEdgesNodup, upperAtomsNodup,
      upperEdgesExact, ⟨upperSegment⟩⟩
  exact ⟨{
    lowerStart := lowerStart
    lowerWalk := lowerWalk
    lower_edges_nodup := lowerEdgesNodup
    lower_atoms_nodup := lowerAtomsNodup
    lower_edges_exact := lowerEdgesExact
    lowerSegment := lowerSegment
    upperStart := upperStart
    upperWalk := upperWalk
    upper_edges_nodup := upperEdgesNodup
    upper_atoms_nodup := upperAtomsNodup
    upper_edges_exact := upperEdgesExact
    upperSegment := upperSegment }⟩

/-- The canonical raw traversal obtained by splicing the two lifted segments
stored in an adjacent source-segment pair. -/
def Equation588OrderedAdjacentSourceSegmentPair.splicedWalk
    {before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner)}
    {lower upper : Equation588PushoutLineOccurrenceIndex sequence owner}
    {adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after}
    (pair : Equation588OrderedAdjacentSourceSegmentPair
      sequence owner before after lower upper adjacent) :
    (equation588CandidateRawIncidence sequence).LineTraversal
      (equation588CandidateRawPortTargetEdge
        (Equation588OccurrenceOfIndex sequence owner lower).1.1
        pair.lowerSegment.incomingPort)
      (equation588CandidateRawAtom
        (Equation588OccurrenceOfIndex sequence owner lower).1.1 pair.lowerStart)
      (equation588CandidateRawPortTargetEdge
        (Equation588OccurrenceOfIndex sequence owner upper).1.1
        pair.upperSegment.topPort) :=
  equation588OrderedAdjacentRawTraversalSplice
    sequence owner before after lower upper adjacent
      pair.lowerSegment pair.upperSegment

end

end Section15StructuralEngine

/-! Compatibility API: original regular types and computational entry points
are retained; their proofs and implementation reuse the structural engine. -/

open Boltzmann.Molecule

noncomputable abbrev Equation588OccurrenceOfIndex :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            @Equation588PushoutLineOccurrenceIndex parameters ell H
                sequence owner →
              @Equation588PushoutLineOccurrence parameters ell H
                sequence owner :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.Equation588OccurrenceOfIndex parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588OccurrenceOfIndex_index :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (index :
      @Equation588PushoutLineOccurrenceIndex parameters ell H
        sequence owner),
    Eq.{1}
      (DFunLike.coe.{1, 1, 1}
        (@equation588PushoutLineOccurrenceEquivIndex parameters ell H
          sequence owner)
        (@Equation588OccurrenceOfIndex parameters ell H
          sequence owner index))
      index :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OccurrenceOfIndex_index parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OccurrenceOfIndex_nonempty :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (index :
      @Equation588PushoutLineOccurrenceIndex parameters ell H
        sequence owner),
    @Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
        sequence owner index →
      ¬@Equation588PushoutLineOccurrenceIsEmpty parameters ell H
          sequence owner
          (@Equation588OccurrenceOfIndex parameters ell H
            sequence owner index) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OccurrenceOfIndex_nonempty parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedAdjacentCompressionBond_childAtom_eq_lowerTerminal :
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
        sequence owner)
    (adjacent :
      Eq.{1}
        (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
          sequence owner)
        (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after))))
    {lowerStart :
      RawIncidence.Atom
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence
                (Sigma.fst.{0, 0}
                  (Subtype.val.{1}
                    (@Equation588OccurrenceOfIndex parameters ell H
                      sequence owner
                      lower)))))))}
    {lowerWalk :
      RawIncidence.LineTraversal
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence
                (Sigma.fst.{0, 0}
                  (Subtype.val.{1}
                    (@Equation588OccurrenceOfIndex parameters ell H
                      sequence owner
                      lower)))))))
        (Sigma.snd.{0, 0}
          (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
            sequence owner
            (@Equation588OccurrenceOfIndex parameters ell H
              sequence owner lower)))
        lowerStart
        (Sigma.snd.{0, 0}
          (@equation588PushoutLineOccurrenceTopEdge parameters ell H
            sequence owner
            (@Equation588OccurrenceOfIndex parameters ell H
              sequence owner lower)))}
    (lowerSegment :
      @Equation588CandidateRawTraversalSegment parameters ell H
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
        lowerStart lowerWalk),
    Eq.{1}
      (@equation588CandidateRawCompressionBondChildAtom parameters ell H
        sequence
        (@equation588OrderedAdjacentCompressionBond parameters ell H
          sequence owner before after lower
          upper adjacent))
      (RawIncidence.LineTraversal.terminalAtom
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
          lowerStart lowerWalk lowerSegment)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentCompressionBond_childAtom_eq_lowerTerminal parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedAdjacentCompressionBond_leftTop_boundary :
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
        sequence owner)
    (adjacent :
      Eq.{1}
        (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
          sequence owner)
        (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after)))),
    Eq.{1}
      (@equation588GlobalCompressionBoundaryEdgeByRole parameters ell H
        sequence
        (@equation588OrderedAdjacentCompressionBond parameters ell H
          sequence owner before after lower
          upper adjacent)
        Equation588MatchedEndRoleTag.leftTop)
      (@equation588PushoutLineOccurrenceTopEdge parameters ell H
        sequence owner
        (@Equation588OccurrenceOfIndex parameters ell H
          sequence owner lower)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentCompressionBond_leftTop_boundary parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedAdjacentCompressionBond_owner_eq_lowerTop :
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
        sequence owner)
    (adjacent :
      Eq.{1}
        (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
          sequence owner)
        (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after))))
    {startAtom :
      RawIncidence.Atom
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence
                (Sigma.fst.{0, 0}
                  (Subtype.val.{1}
                    (@Equation588OccurrenceOfIndex parameters ell H
                      sequence owner
                      lower)))))))}
    {walk :
      RawIncidence.LineTraversal
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence
                (Sigma.fst.{0, 0}
                  (Subtype.val.{1}
                    (@Equation588OccurrenceOfIndex parameters ell H
                      sequence owner
                      lower)))))))
        (Sigma.snd.{0, 0}
          (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
            sequence owner
            (@Equation588OccurrenceOfIndex parameters ell H
              sequence owner lower)))
        startAtom
        (Sigma.snd.{0, 0}
          (@equation588PushoutLineOccurrenceTopEdge parameters ell H
            sequence owner
            (@Equation588OccurrenceOfIndex parameters ell H
              sequence owner lower)))}
    (segment :
      @Equation588CandidateRawTraversalSegment parameters ell H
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
        startAtom walk),
    Eq.{1}
      (RawIncidence.lineOfEdge
        (@equation588CandidateRawIncidence parameters ell H
          sequence)
        (@equation588CandidateRawCompressionBondEdge parameters ell H
          sequence
          (@equation588OrderedAdjacentCompressionBond parameters ell H
            sequence owner before after
            lower upper adjacent)))
      (RawIncidence.lineOfEdge
        (@equation588CandidateRawIncidence parameters ell H
          sequence)
        (@equation588CandidateRawPortTargetEdge parameters ell H
          sequence
          (Sigma.fst.{0, 0}
            (Subtype.val.{1}
              (@Equation588OccurrenceOfIndex parameters ell H
                sequence owner lower)))
          (@Equation588CandidateRawTraversalSegment.topPort parameters ell H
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
            startAtom walk segment))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentCompressionBond_owner_eq_lowerTop parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedAdjacentCompressionBond_owner_eq_upperIncoming :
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
        sequence owner)
    (adjacent :
      Eq.{1}
        (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
          sequence owner)
        (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after))))
    {startAtom :
      RawIncidence.Atom
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence
                (Sigma.fst.{0, 0}
                  (Subtype.val.{1}
                    (@Equation588OccurrenceOfIndex parameters ell H
                      sequence owner
                      upper)))))))}
    {walk :
      RawIncidence.LineTraversal
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence
                (Sigma.fst.{0, 0}
                  (Subtype.val.{1}
                    (@Equation588OccurrenceOfIndex parameters ell H
                      sequence owner
                      upper)))))))
        (Sigma.snd.{0, 0}
          (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
            sequence owner
            (@Equation588OccurrenceOfIndex parameters ell H
              sequence owner upper)))
        startAtom
        (Sigma.snd.{0, 0}
          (@equation588PushoutLineOccurrenceTopEdge parameters ell H
            sequence owner
            (@Equation588OccurrenceOfIndex parameters ell H
              sequence owner upper)))}
    (segment :
      @Equation588CandidateRawTraversalSegment parameters ell H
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
        startAtom walk),
    Eq.{1}
      (RawIncidence.lineOfEdge
        (@equation588CandidateRawIncidence parameters ell H
          sequence)
        (@equation588CandidateRawCompressionBondEdge parameters ell H
          sequence
          (@equation588OrderedAdjacentCompressionBond parameters ell H
            sequence owner before after
            lower upper adjacent)))
      (RawIncidence.lineOfEdge
        (@equation588CandidateRawIncidence parameters ell H
          sequence)
        (@equation588CandidateRawPortTargetEdge parameters ell H
          sequence
          (Sigma.fst.{0, 0}
            (Subtype.val.{1}
              (@Equation588OccurrenceOfIndex parameters ell H
                sequence owner upper)))
          (@Equation588CandidateRawTraversalSegment.incomingPort parameters ell H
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
            startAtom walk segment))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentCompressionBond_owner_eq_upperIncoming parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedAdjacentCompressionBond_parentAtom_eq_upperStart
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner : Equation588PushoutLine sequence)
    (before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner))
    (lower upper : Equation588PushoutLineOccurrenceIndex sequence owner)
    (adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after)
    {upperStart :
      (sequence.pieces
        (Equation588OccurrenceOfIndex sequence owner upper).1.1).1.data.incidence.Atom}
    {upperWalk :
      (sequence.pieces
        (Equation588OccurrenceOfIndex sequence owner upper).1.1).1.data.incidence.LineTraversal
        (equation588PushoutLineOccurrenceBottomEdge
          (Equation588OccurrenceOfIndex sequence owner upper)).2
        upperStart
        (equation588PushoutLineOccurrenceTopEdge
          (Equation588OccurrenceOfIndex sequence owner upper)).2}
    (upperSegment : Equation588CandidateRawTraversalSegment
      (Equation588OccurrenceOfIndex sequence owner upper).1.1 upperWalk) :
    equation588CandidateRawCompressionBondParentAtom
        (equation588OrderedAdjacentCompressionBond
          sequence owner before after lower upper adjacent) =
      equation588CandidateRawAtom
        (Equation588OccurrenceOfIndex sequence owner upper).1.1 upperStart := by
  exact Section15StructuralEngine.equation588OrderedAdjacentCompressionBond_parentAtom_eq_upperStart
    (Section15StructuralSequence.ofRegular sequence) owner before after lower upper adjacent
    upperSegment

theorem equation588OrderedAdjacentCompressionBond_parentVia_segments
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner : Equation588PushoutLine sequence)
    (before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner))
    (lower upper : Equation588PushoutLineOccurrenceIndex sequence owner)
    (adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after)
    {lowerStart :
      (sequence.pieces
        (Equation588OccurrenceOfIndex sequence owner lower).1.1).1.data.incidence.Atom}
    {lowerWalk :
      (sequence.pieces
        (Equation588OccurrenceOfIndex sequence owner lower).1.1).1.data.incidence.LineTraversal
        (equation588PushoutLineOccurrenceBottomEdge
          (Equation588OccurrenceOfIndex sequence owner lower)).2
        lowerStart
        (equation588PushoutLineOccurrenceTopEdge
          (Equation588OccurrenceOfIndex sequence owner lower)).2}
    (lowerSegment : Equation588CandidateRawTraversalSegment
      (Equation588OccurrenceOfIndex sequence owner lower).1.1 lowerWalk)
    {upperStart :
      (sequence.pieces
        (Equation588OccurrenceOfIndex sequence owner upper).1.1).1.data.incidence.Atom}
    {upperWalk :
      (sequence.pieces
        (Equation588OccurrenceOfIndex sequence owner upper).1.1).1.data.incidence.LineTraversal
        (equation588PushoutLineOccurrenceBottomEdge
          (Equation588OccurrenceOfIndex sequence owner upper)).2
        upperStart
        (equation588PushoutLineOccurrenceTopEdge
          (Equation588OccurrenceOfIndex sequence owner upper)).2}
    (upperSegment : Equation588CandidateRawTraversalSegment
      (Equation588OccurrenceOfIndex sequence owner upper).1.1 upperWalk) :
    (equation588CandidateRawIncidence sequence).ParentVia
      (equation588CandidateRawCompressionBondEdge
        (equation588OrderedAdjacentCompressionBond
          sequence owner before after lower upper adjacent))
      (equation588CandidateRawAtom
        (Equation588OccurrenceOfIndex sequence owner upper).1.1 upperStart)
      (RawIncidence.LineTraversal.terminalAtom lowerSegment.rawWalk) := by
  exact Section15StructuralEngine.equation588OrderedAdjacentCompressionBond_parentVia_segments
    (Section15StructuralSequence.ofRegular sequence) owner before after lower upper adjacent
    lowerSegment upperSegment

theorem equation588OrderedAdjacentCompressionBond_rightBottom_boundary :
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
        sequence owner)
    (adjacent :
      Eq.{1}
        (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
          sequence owner)
        (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after)))),
    Eq.{1}
      (@equation588GlobalCompressionBoundaryEdgeByRole parameters ell H
        sequence
        (@equation588OrderedAdjacentCompressionBond parameters ell H
          sequence owner before after lower
          upper adjacent)
        Equation588MatchedEndRoleTag.rightBottom)
      (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
        sequence owner
        (@Equation588OccurrenceOfIndex parameters ell H
          sequence owner upper)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentCompressionBond_rightBottom_boundary parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedAdjacentCompressionBond_run_lower_occurrence :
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
        sequence owner)
    (adjacent :
      Eq.{1}
        (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
          sequence owner)
        (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after)))),
    Eq.{1}
      (@Equation588MaximalEmptyRunCompression.lower parameters ell H
        sequence
        (Sigma.fst.{0, 0}
          (@equation588OrderedAdjacentCompressionBond parameters ell H
            sequence owner before after
            lower upper adjacent))
        (@equation588GlobalCompressionBondRun parameters ell H
          sequence
          (@equation588OrderedAdjacentCompressionBond parameters ell H
            sequence owner before after
            lower upper adjacent)))
      (@Equation588OccurrenceOfIndex parameters ell H
        sequence owner lower) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentCompressionBond_run_lower_occurrence parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedAdjacentCompressionBond_run_upper_occurrence :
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
        sequence owner)
    (adjacent :
      Eq.{1}
        (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
          sequence owner)
        (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after)))),
    Eq.{1}
      (@Equation588MaximalEmptyRunCompression.upper parameters ell H
        sequence
        (Sigma.fst.{0, 0}
          (@equation588OrderedAdjacentCompressionBond parameters ell H
            sequence owner before after
            lower upper adjacent))
        (@equation588GlobalCompressionBondRun parameters ell H
          sequence
          (@equation588OrderedAdjacentCompressionBond parameters ell H
            sequence owner before after
            lower upper adjacent)))
      (@Equation588OccurrenceOfIndex parameters ell H
        sequence owner upper) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentCompressionBond_run_upper_occurrence parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedAdjacentLowerSegment_top_target_eq_bridge :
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
        sequence owner)
    (adjacent :
      Eq.{1}
        (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
          sequence owner)
        (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after))))
    {startAtom :
      RawIncidence.Atom
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence
                (Sigma.fst.{0, 0}
                  (Subtype.val.{1}
                    (@Equation588OccurrenceOfIndex parameters ell H
                      sequence owner
                      lower)))))))}
    {walk :
      RawIncidence.LineTraversal
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence
                (Sigma.fst.{0, 0}
                  (Subtype.val.{1}
                    (@Equation588OccurrenceOfIndex parameters ell H
                      sequence owner
                      lower)))))))
        (Sigma.snd.{0, 0}
          (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
            sequence owner
            (@Equation588OccurrenceOfIndex parameters ell H
              sequence owner lower)))
        startAtom
        (Sigma.snd.{0, 0}
          (@equation588PushoutLineOccurrenceTopEdge parameters ell H
            sequence owner
            (@Equation588OccurrenceOfIndex parameters ell H
              sequence owner lower)))}
    (segment :
      @Equation588CandidateRawTraversalSegment parameters ell H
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
        startAtom walk),
    Eq.{1}
      (@equation588CandidateRawPortTargetEdge parameters ell H
        sequence
        (Sigma.fst.{0, 0}
          (Subtype.val.{1}
            (@Equation588OccurrenceOfIndex parameters ell H
              sequence owner lower)))
        (@Equation588CandidateRawTraversalSegment.topPort parameters ell H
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
          startAtom walk segment))
      (@equation588CandidateRawCompressionBondEdge parameters ell H
        sequence
        (@equation588OrderedAdjacentCompressionBond parameters ell H
          sequence owner before after lower
          upper adjacent)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentLowerSegment_top_target_eq_bridge parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedAdjacentLowerSegment_topPort_eq_leftTopBoundary :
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
        sequence owner)
    (adjacent :
      Eq.{1}
        (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
          sequence owner)
        (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after))))
    {startAtom :
      RawIncidence.Atom
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence
                (Sigma.fst.{0, 0}
                  (Subtype.val.{1}
                    (@Equation588OccurrenceOfIndex parameters ell H
                      sequence owner
                      lower)))))))}
    {walk :
      RawIncidence.LineTraversal
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence
                (Sigma.fst.{0, 0}
                  (Subtype.val.{1}
                    (@Equation588OccurrenceOfIndex parameters ell H
                      sequence owner
                      lower)))))))
        (Sigma.snd.{0, 0}
          (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
            sequence owner
            (@Equation588OccurrenceOfIndex parameters ell H
              sequence owner lower)))
        startAtom
        (Sigma.snd.{0, 0}
          (@equation588PushoutLineOccurrenceTopEdge parameters ell H
            sequence owner
            (@Equation588OccurrenceOfIndex parameters ell H
              sequence owner lower)))}
    (segment :
      @Equation588CandidateRawTraversalSegment parameters ell H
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
        startAtom walk),
    Eq.{1}
      (Sigma.mk.{0, 0}
        (Sigma.fst.{0, 0}
          (Subtype.val.{1}
            (@Equation588OccurrenceOfIndex parameters ell H
              sequence owner lower)))
        (@Equation588CandidateRawTraversalSegment.topPort parameters ell H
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
          startAtom walk segment))
      (@equation588GlobalCompressionBoundaryPort parameters ell H
        sequence
        (Prod.mk.{0, 0}
          (@equation588OrderedAdjacentCompressionBond parameters ell H
            sequence owner before after
            lower upper adjacent)
          Equation588MatchedEndRoleTag.leftTop)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentLowerSegment_topPort_eq_leftTopBoundary parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588OrderedAdjacentRawTraversalSplice :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            (before after :
                List.{0}
                  (@Equation588PushoutLineOccurrenceIndex parameters ell H
                    sequence owner)) →
              (lower upper :
                  @Equation588PushoutLineOccurrenceIndex parameters ell H
                    sequence owner) →
                Eq.{1}
                    (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
                      sequence owner)
                    (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after))) →
                  {lowerStart :
                      RawIncidence.Atom
                        (MoleculeData.incidence
                          (LabeledMolecule.data
                            (Subtype.val.{1}
                              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                                sequence
                                (Sigma.fst.{0, 0}
                                  (Subtype.val.{1}
                                    (@Equation588OccurrenceOfIndex parameters ell H
                                      sequence
                                      owner lower)))))))} →
                    {lowerWalk :
                        RawIncidence.LineTraversal
                          (MoleculeData.incidence
                            (LabeledMolecule.data
                              (Subtype.val.{1}
                                (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                                  sequence
                                  (Sigma.fst.{0, 0}
                                    (Subtype.val.{1}
                                      (@Equation588OccurrenceOfIndex parameters ell H
                                        sequence
                                        owner lower)))))))
                          (Sigma.snd.{0, 0}
                            (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                              sequence
                              owner
                              (@Equation588OccurrenceOfIndex parameters ell H
                                sequence
                                owner lower)))
                          lowerStart
                          (Sigma.snd.{0, 0}
                            (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                              sequence
                              owner
                              (@Equation588OccurrenceOfIndex parameters ell H
                                sequence
                                owner lower)))} →
                      (lowerSegment :
                          @Equation588CandidateRawTraversalSegment parameters ell H
                            sequence
                            (Sigma.fst.{0, 0}
                              (Subtype.val.{1}
                                (@Equation588OccurrenceOfIndex parameters ell H
                                  sequence
                                  owner lower)))
                            (Sigma.snd.{0, 0}
                              (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                                sequence
                                owner
                                (@Equation588OccurrenceOfIndex parameters ell H
                                  sequence
                                  owner lower)))
                            (Sigma.snd.{0, 0}
                              (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                                sequence
                                owner
                                (@Equation588OccurrenceOfIndex parameters ell H
                                  sequence
                                  owner lower)))
                            lowerStart lowerWalk) →
                        {upperStart :
                            RawIncidence.Atom
                              (MoleculeData.incidence
                                (LabeledMolecule.data
                                  (Subtype.val.{1}
                                    (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                                      sequence
                                      (Sigma.fst.{0, 0}
                                        (Subtype.val.{1}
                                          (@Equation588OccurrenceOfIndex parameters ell H
                                            sequence
                                            owner upper)))))))} →
                          {upperWalk :
                              RawIncidence.LineTraversal
                                (MoleculeData.incidence
                                  (LabeledMolecule.data
                                    (Subtype.val.{1}
                                      (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                                        sequence
                                        (Sigma.fst.{0, 0}
                                          (Subtype.val.{1}
                                            (@Equation588OccurrenceOfIndex parameters ell H
                                              sequence
                                              owner upper)))))))
                                (Sigma.snd.{0, 0}
                                  (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                                    sequence
                                    owner
                                    (@Equation588OccurrenceOfIndex parameters ell H
                                      sequence
                                      owner upper)))
                                upperStart
                                (Sigma.snd.{0, 0}
                                  (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                                    sequence
                                    owner
                                    (@Equation588OccurrenceOfIndex parameters ell H
                                      sequence
                                      owner upper)))} →
                            (upperSegment :
                                @Equation588CandidateRawTraversalSegment parameters ell H
                                  sequence
                                  (Sigma.fst.{0, 0}
                                    (Subtype.val.{1}
                                      (@Equation588OccurrenceOfIndex parameters ell H
                                        sequence
                                        owner upper)))
                                  (Sigma.snd.{0, 0}
                                    (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                                      sequence
                                      owner
                                      (@Equation588OccurrenceOfIndex parameters ell H
                                        sequence
                                        owner upper)))
                                  (Sigma.snd.{0, 0}
                                    (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                                      sequence
                                      owner
                                      (@Equation588OccurrenceOfIndex parameters ell H
                                        sequence
                                        owner upper)))
                                  upperStart upperWalk) →
                              RawIncidence.LineTraversal
                                (@equation588CandidateRawIncidence parameters ell H
                                  sequence)
                                (@equation588CandidateRawPortTargetEdge parameters ell H
                                  sequence
                                  (Sigma.fst.{0, 0}
                                    (Subtype.val.{1}
                                      (@Equation588OccurrenceOfIndex parameters ell H
                                        sequence
                                        owner lower)))
                                  (@Equation588CandidateRawTraversalSegment.incomingPort parameters
                                    ell H
                                    sequence
                                    (Sigma.fst.{0, 0}
                                      (Subtype.val.{1}
                                        (@Equation588OccurrenceOfIndex parameters ell H
                                          sequence
                                          owner lower)))
                                    (Sigma.snd.{0, 0}
                                      (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                                        sequence
                                        owner
                                        (@Equation588OccurrenceOfIndex parameters ell H
                                          sequence
                                          owner lower)))
                                    (Sigma.snd.{0, 0}
                                      (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                                        sequence
                                        owner
                                        (@Equation588OccurrenceOfIndex parameters ell H
                                          sequence
                                          owner lower)))
                                    lowerStart lowerWalk lowerSegment))
                                (@equation588CandidateRawAtom parameters ell H
                                  sequence
                                  (Sigma.fst.{0, 0}
                                    (Subtype.val.{1}
                                      (@Equation588OccurrenceOfIndex parameters ell H
                                        sequence
                                        owner lower)))
                                  lowerStart)
                                (@equation588CandidateRawPortTargetEdge parameters ell H
                                  sequence
                                  (Sigma.fst.{0, 0}
                                    (Subtype.val.{1}
                                      (@Equation588OccurrenceOfIndex parameters ell H
                                        sequence
                                        owner upper)))
                                  (@Equation588CandidateRawTraversalSegment.topPort parameters ell H
                                    sequence
                                    (Sigma.fst.{0, 0}
                                      (Subtype.val.{1}
                                        (@Equation588OccurrenceOfIndex parameters ell H
                                          sequence
                                          owner upper)))
                                    (Sigma.snd.{0, 0}
                                      (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                                        sequence
                                        owner
                                        (@Equation588OccurrenceOfIndex parameters ell H
                                          sequence
                                          owner upper)))
                                    (Sigma.snd.{0, 0}
                                      (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                                        sequence
                                        owner
                                        (@Equation588OccurrenceOfIndex parameters ell H
                                          sequence
                                          owner upper)))
                                    upperStart upperWalk upperSegment)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentRawTraversalSplice parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588OrderedAdjacentSourceSegmentPair :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            (before after :
                List.{0}
                  (@Equation588PushoutLineOccurrenceIndex parameters ell H
                    sequence owner)) →
              (lower upper :
                  @Equation588PushoutLineOccurrenceIndex parameters ell H
                    sequence owner) →
                Eq.{1}
                    (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
                      sequence owner)
                    (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after))) →
                  Type :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.Equation588OrderedAdjacentSourceSegmentPair parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedAdjacentSourceSegmentPair_nonempty :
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
        sequence owner)
    (adjacent :
      Eq.{1}
        (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
          sequence owner)
        (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after)))),
    Nonempty.{1}
      (@Equation588OrderedAdjacentSourceSegmentPair parameters ell H
        sequence owner before after lower
        upper adjacent) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentSourceSegmentPair_nonempty parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588OrderedAdjacentSourceSegmentPair.lowerStart :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          {owner :
              @Equation588PushoutLine parameters ell H
                sequence} →
            {before after :
                List.{0}
                  (@Equation588PushoutLineOccurrenceIndex parameters ell H
                    sequence owner)} →
              {lower upper :
                  @Equation588PushoutLineOccurrenceIndex parameters ell H
                    sequence owner} →
                {adjacent :
                    Eq.{1}
                      (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
                        sequence owner)
                      (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after)))} →
                  @Equation588OrderedAdjacentSourceSegmentPair parameters ell H
                      sequence owner before
                      after lower upper adjacent →
                    RawIncidence.Atom
                      (MoleculeData.incidence
                        (LabeledMolecule.data
                          (Subtype.val.{1}
                            (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                              sequence
                              (Sigma.fst.{0, 0}
                                (Subtype.val.{1}
                                  (@Equation588OccurrenceOfIndex parameters ell H
                                    sequence
                                    owner lower))))))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588OrderedAdjacentSourceSegmentPair.lowerStart parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588OrderedAdjacentSourceSegmentPair.lowerWalk :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          {owner :
              @Equation588PushoutLine parameters ell H
                sequence} →
            {before after :
                List.{0}
                  (@Equation588PushoutLineOccurrenceIndex parameters ell H
                    sequence owner)} →
              {lower upper :
                  @Equation588PushoutLineOccurrenceIndex parameters ell H
                    sequence owner} →
                {adjacent :
                    Eq.{1}
                      (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
                        sequence owner)
                      (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after)))} →
                  (self :
                      @Equation588OrderedAdjacentSourceSegmentPair parameters ell H
                        sequence owner
                        before after lower upper adjacent) →
                    RawIncidence.LineTraversal
                      (MoleculeData.incidence
                        (LabeledMolecule.data
                          (Subtype.val.{1}
                            (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                              sequence
                              (Sigma.fst.{0, 0}
                                (Subtype.val.{1}
                                  (@Equation588OccurrenceOfIndex parameters ell H
                                    sequence
                                    owner lower)))))))
                      (Sigma.snd.{0, 0}
                        (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                          sequence owner
                          (@Equation588OccurrenceOfIndex parameters ell H
                            sequence owner
                            lower)))
                      (@Equation588OrderedAdjacentSourceSegmentPair.lowerStart parameters ell H
                        sequence owner
                        before after lower upper adjacent self)
                      (Sigma.snd.{0, 0}
                        (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                          sequence owner
                          (@Equation588OccurrenceOfIndex parameters ell H
                            sequence owner
                            lower))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588OrderedAdjacentSourceSegmentPair.lowerWalk parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem Equation588OrderedAdjacentSourceSegmentPair.lower_atoms_nodup :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {owner :
      @Equation588PushoutLine parameters ell H
        sequence}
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
    (self :
      @Equation588OrderedAdjacentSourceSegmentPair parameters ell H
        sequence owner before after lower
        upper adjacent),
    List.Nodup.{0}
      (RawIncidence.LineTraversal.atoms
        (@Equation588OrderedAdjacentSourceSegmentPair.lowerWalk parameters ell H
          sequence owner before after lower
          upper adjacent self)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588OrderedAdjacentSourceSegmentPair.lower_atoms_nodup parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem Equation588OrderedAdjacentSourceSegmentPair.lower_edges_exact :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {owner :
      @Equation588PushoutLine parameters ell H
        sequence}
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
    (self :
      @Equation588OrderedAdjacentSourceSegmentPair parameters ell H
        sequence owner before after lower
        upper adjacent),
    Eq.{1}
      (List.toFinset.{0}
        (RawIncidence.LineTraversal.edges
          (@Equation588OrderedAdjacentSourceSegmentPair.lowerWalk parameters ell H
            sequence owner before after
            lower upper adjacent self)))
      (RawIncidence.edgesOfLine
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence
                (Sigma.fst.{0, 0}
                  (Subtype.val.{1}
                    (@Equation588OccurrenceOfIndex parameters ell H
                      sequence owner
                      lower)))))))
        (Sigma.snd.{0, 0}
          (Subtype.val.{1}
            (@Equation588OccurrenceOfIndex parameters ell H
              sequence owner lower)))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588OrderedAdjacentSourceSegmentPair.lower_edges_exact parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem Equation588OrderedAdjacentSourceSegmentPair.lower_edges_nodup :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {owner :
      @Equation588PushoutLine parameters ell H
        sequence}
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
    (self :
      @Equation588OrderedAdjacentSourceSegmentPair parameters ell H
        sequence owner before after lower
        upper adjacent),
    List.Nodup.{0}
      (RawIncidence.LineTraversal.edges
        (@Equation588OrderedAdjacentSourceSegmentPair.lowerWalk parameters ell H
          sequence owner before after lower
          upper adjacent self)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588OrderedAdjacentSourceSegmentPair.lower_edges_nodup parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588OrderedAdjacentSourceSegmentPair.lowerSegment :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          {owner :
              @Equation588PushoutLine parameters ell H
                sequence} →
            {before after :
                List.{0}
                  (@Equation588PushoutLineOccurrenceIndex parameters ell H
                    sequence owner)} →
              {lower upper :
                  @Equation588PushoutLineOccurrenceIndex parameters ell H
                    sequence owner} →
                {adjacent :
                    Eq.{1}
                      (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
                        sequence owner)
                      (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after)))} →
                  (self :
                      @Equation588OrderedAdjacentSourceSegmentPair parameters ell H
                        sequence owner
                        before after lower upper adjacent) →
                    @Equation588CandidateRawTraversalSegment parameters ell H
                      sequence
                      (Sigma.fst.{0, 0}
                        (Subtype.val.{1}
                          (@Equation588OccurrenceOfIndex parameters ell H
                            sequence owner
                            lower)))
                      (Sigma.snd.{0, 0}
                        (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                          sequence owner
                          (@Equation588OccurrenceOfIndex parameters ell H
                            sequence owner
                            lower)))
                      (Sigma.snd.{0, 0}
                        (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                          sequence owner
                          (@Equation588OccurrenceOfIndex parameters ell H
                            sequence owner
                            lower)))
                      (@Equation588OrderedAdjacentSourceSegmentPair.lowerStart parameters ell H
                        sequence owner
                        before after lower upper adjacent self)
                      (@Equation588OrderedAdjacentSourceSegmentPair.lowerWalk parameters ell H
                        sequence owner
                        before after lower upper adjacent self) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588OrderedAdjacentSourceSegmentPair.lowerSegment parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[match_pattern] noncomputable abbrev Equation588OrderedAdjacentSourceSegmentPair.mk :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          {owner :
              @Equation588PushoutLine parameters ell H
                sequence} →
            {before after :
                List.{0}
                  (@Equation588PushoutLineOccurrenceIndex parameters ell H
                    sequence owner)} →
              {lower upper :
                  @Equation588PushoutLineOccurrenceIndex parameters ell H
                    sequence owner} →
                {adjacent :
                    Eq.{1}
                      (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
                        sequence owner)
                      (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after)))} →
                  (lowerStart :
                      RawIncidence.Atom
                        (MoleculeData.incidence
                          (LabeledMolecule.data
                            (Subtype.val.{1}
                              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                                sequence
                                (Sigma.fst.{0, 0}
                                  (Subtype.val.{1}
                                    (@Equation588OccurrenceOfIndex parameters ell H
                                      sequence
                                      owner lower)))))))) →
                    (lowerWalk :
                        RawIncidence.LineTraversal
                          (MoleculeData.incidence
                            (LabeledMolecule.data
                              (Subtype.val.{1}
                                (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                                  sequence
                                  (Sigma.fst.{0, 0}
                                    (Subtype.val.{1}
                                      (@Equation588OccurrenceOfIndex parameters ell H
                                        sequence
                                        owner lower)))))))
                          (Sigma.snd.{0, 0}
                            (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                              sequence
                              owner
                              (@Equation588OccurrenceOfIndex parameters ell H
                                sequence
                                owner lower)))
                          lowerStart
                          (Sigma.snd.{0, 0}
                            (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                              sequence
                              owner
                              (@Equation588OccurrenceOfIndex parameters ell H
                                sequence
                                owner lower)))) →
                      List.Nodup.{0} (RawIncidence.LineTraversal.edges lowerWalk) →
                        List.Nodup.{0} (RawIncidence.LineTraversal.atoms lowerWalk) →
                          Eq.{1} (List.toFinset.{0} (RawIncidence.LineTraversal.edges lowerWalk))
                              (RawIncidence.edgesOfLine
                                (MoleculeData.incidence
                                  (LabeledMolecule.data
                                    (Subtype.val.{1}
                                      (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                                        sequence
                                        (Sigma.fst.{0, 0}
                                          (Subtype.val.{1}
                                            (@Equation588OccurrenceOfIndex parameters ell H
                                              sequence
                                              owner lower)))))))
                                (Sigma.snd.{0, 0}
                                  (Subtype.val.{1}
                                    (@Equation588OccurrenceOfIndex parameters ell H
                                      sequence
                                      owner lower)))) →
                            @Equation588CandidateRawTraversalSegment parameters ell H
                                sequence
                                (Sigma.fst.{0, 0}
                                  (Subtype.val.{1}
                                    (@Equation588OccurrenceOfIndex parameters ell H
                                      sequence
                                      owner lower)))
                                (Sigma.snd.{0, 0}
                                  (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                                    sequence
                                    owner
                                    (@Equation588OccurrenceOfIndex parameters ell H
                                      sequence
                                      owner lower)))
                                (Sigma.snd.{0, 0}
                                  (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                                    sequence
                                    owner
                                    (@Equation588OccurrenceOfIndex parameters ell H
                                      sequence
                                      owner lower)))
                                lowerStart lowerWalk →
                              (upperStart :
                                  RawIncidence.Atom
                                    (MoleculeData.incidence
                                      (LabeledMolecule.data
                                        (Subtype.val.{1}
                                          (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                                            sequence
                                            (Sigma.fst.{0, 0}
                                              (Subtype.val.{1}
                                                (@Equation588OccurrenceOfIndex parameters ell H
                                                  sequence
                                                  owner upper)))))))) →
                                (upperWalk :
                                    RawIncidence.LineTraversal
                                      (MoleculeData.incidence
                                        (LabeledMolecule.data
                                          (Subtype.val.{1}
                                            (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                                              sequence
                                              (Sigma.fst.{0, 0}
                                                (Subtype.val.{1}
                                                  (@Equation588OccurrenceOfIndex parameters ell H
                                                    sequence
                                                    owner upper)))))))
                                      (Sigma.snd.{0, 0}
                                        (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                                          sequence
                                          owner
                                          (@Equation588OccurrenceOfIndex parameters ell H
                                            sequence
                                            owner upper)))
                                      upperStart
                                      (Sigma.snd.{0, 0}
                                        (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                                          sequence
                                          owner
                                          (@Equation588OccurrenceOfIndex parameters ell H
                                            sequence
                                            owner upper)))) →
                                  List.Nodup.{0} (RawIncidence.LineTraversal.edges upperWalk) →
                                    List.Nodup.{0} (RawIncidence.LineTraversal.atoms upperWalk) →
                                      Eq.{1}
                                          (List.toFinset.{0}
                                            (RawIncidence.LineTraversal.edges upperWalk))
                                          (RawIncidence.edgesOfLine
                                            (MoleculeData.incidence
                                              (LabeledMolecule.data
                                                (Subtype.val.{1}
                                                  (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell
                                                    H
                                                    sequence
                                                    (Sigma.fst.{0, 0}
                                                      (Subtype.val.{1}
                                                        (@Equation588OccurrenceOfIndex parameters ell
                                                          H
                                                          sequence
                                                          owner upper)))))))
                                            (Sigma.snd.{0, 0}
                                              (Subtype.val.{1}
                                                (@Equation588OccurrenceOfIndex parameters ell H
                                                  sequence
                                                  owner upper)))) →
                                        @Equation588CandidateRawTraversalSegment parameters ell H
                                            sequence
                                            (Sigma.fst.{0, 0}
                                              (Subtype.val.{1}
                                                (@Equation588OccurrenceOfIndex parameters ell H
                                                  sequence
                                                  owner upper)))
                                            (Sigma.snd.{0, 0}
                                              (@equation588PushoutLineOccurrenceBottomEdge parameters
                                                ell H
                                                sequence
                                                owner
                                                (@Equation588OccurrenceOfIndex parameters ell H
                                                  sequence
                                                  owner upper)))
                                            (Sigma.snd.{0, 0}
                                              (@equation588PushoutLineOccurrenceTopEdge parameters
                                                ell H
                                                sequence
                                                owner
                                                (@Equation588OccurrenceOfIndex parameters ell H
                                                  sequence
                                                  owner upper)))
                                            upperStart upperWalk →
                                          @Equation588OrderedAdjacentSourceSegmentPair parameters ell
                                            H
                                            sequence
                                            owner before after lower upper adjacent :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588OrderedAdjacentSourceSegmentPair.mk parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588OrderedAdjacentSourceSegmentPair.upperStart :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          {owner :
              @Equation588PushoutLine parameters ell H
                sequence} →
            {before after :
                List.{0}
                  (@Equation588PushoutLineOccurrenceIndex parameters ell H
                    sequence owner)} →
              {lower upper :
                  @Equation588PushoutLineOccurrenceIndex parameters ell H
                    sequence owner} →
                {adjacent :
                    Eq.{1}
                      (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
                        sequence owner)
                      (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after)))} →
                  @Equation588OrderedAdjacentSourceSegmentPair parameters ell H
                      sequence owner before
                      after lower upper adjacent →
                    RawIncidence.Atom
                      (MoleculeData.incidence
                        (LabeledMolecule.data
                          (Subtype.val.{1}
                            (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                              sequence
                              (Sigma.fst.{0, 0}
                                (Subtype.val.{1}
                                  (@Equation588OccurrenceOfIndex parameters ell H
                                    sequence
                                    owner upper))))))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588OrderedAdjacentSourceSegmentPair.upperStart parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588OrderedAdjacentSourceSegmentPair.upperWalk :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          {owner :
              @Equation588PushoutLine parameters ell H
                sequence} →
            {before after :
                List.{0}
                  (@Equation588PushoutLineOccurrenceIndex parameters ell H
                    sequence owner)} →
              {lower upper :
                  @Equation588PushoutLineOccurrenceIndex parameters ell H
                    sequence owner} →
                {adjacent :
                    Eq.{1}
                      (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
                        sequence owner)
                      (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after)))} →
                  (self :
                      @Equation588OrderedAdjacentSourceSegmentPair parameters ell H
                        sequence owner
                        before after lower upper adjacent) →
                    RawIncidence.LineTraversal
                      (MoleculeData.incidence
                        (LabeledMolecule.data
                          (Subtype.val.{1}
                            (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                              sequence
                              (Sigma.fst.{0, 0}
                                (Subtype.val.{1}
                                  (@Equation588OccurrenceOfIndex parameters ell H
                                    sequence
                                    owner upper)))))))
                      (Sigma.snd.{0, 0}
                        (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                          sequence owner
                          (@Equation588OccurrenceOfIndex parameters ell H
                            sequence owner
                            upper)))
                      (@Equation588OrderedAdjacentSourceSegmentPair.upperStart parameters ell H
                        sequence owner
                        before after lower upper adjacent self)
                      (Sigma.snd.{0, 0}
                        (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                          sequence owner
                          (@Equation588OccurrenceOfIndex parameters ell H
                            sequence owner
                            upper))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588OrderedAdjacentSourceSegmentPair.upperWalk parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem Equation588OrderedAdjacentSourceSegmentPair.upper_atoms_nodup :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {owner :
      @Equation588PushoutLine parameters ell H
        sequence}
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
    (self :
      @Equation588OrderedAdjacentSourceSegmentPair parameters ell H
        sequence owner before after lower
        upper adjacent),
    List.Nodup.{0}
      (RawIncidence.LineTraversal.atoms
        (@Equation588OrderedAdjacentSourceSegmentPair.upperWalk parameters ell H
          sequence owner before after lower
          upper adjacent self)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588OrderedAdjacentSourceSegmentPair.upper_atoms_nodup parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem Equation588OrderedAdjacentSourceSegmentPair.upper_edges_exact :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {owner :
      @Equation588PushoutLine parameters ell H
        sequence}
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
    (self :
      @Equation588OrderedAdjacentSourceSegmentPair parameters ell H
        sequence owner before after lower
        upper adjacent),
    Eq.{1}
      (List.toFinset.{0}
        (RawIncidence.LineTraversal.edges
          (@Equation588OrderedAdjacentSourceSegmentPair.upperWalk parameters ell H
            sequence owner before after
            lower upper adjacent self)))
      (RawIncidence.edgesOfLine
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence
                (Sigma.fst.{0, 0}
                  (Subtype.val.{1}
                    (@Equation588OccurrenceOfIndex parameters ell H
                      sequence owner
                      upper)))))))
        (Sigma.snd.{0, 0}
          (Subtype.val.{1}
            (@Equation588OccurrenceOfIndex parameters ell H
              sequence owner upper)))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588OrderedAdjacentSourceSegmentPair.upper_edges_exact parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem Equation588OrderedAdjacentSourceSegmentPair.upper_edges_nodup :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {owner :
      @Equation588PushoutLine parameters ell H
        sequence}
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
    (self :
      @Equation588OrderedAdjacentSourceSegmentPair parameters ell H
        sequence owner before after lower
        upper adjacent),
    List.Nodup.{0}
      (RawIncidence.LineTraversal.edges
        (@Equation588OrderedAdjacentSourceSegmentPair.upperWalk parameters ell H
          sequence owner before after lower
          upper adjacent self)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588OrderedAdjacentSourceSegmentPair.upper_edges_nodup parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588OrderedAdjacentSourceSegmentPair.upperSegment :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          {owner :
              @Equation588PushoutLine parameters ell H
                sequence} →
            {before after :
                List.{0}
                  (@Equation588PushoutLineOccurrenceIndex parameters ell H
                    sequence owner)} →
              {lower upper :
                  @Equation588PushoutLineOccurrenceIndex parameters ell H
                    sequence owner} →
                {adjacent :
                    Eq.{1}
                      (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
                        sequence owner)
                      (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after)))} →
                  (self :
                      @Equation588OrderedAdjacentSourceSegmentPair parameters ell H
                        sequence owner
                        before after lower upper adjacent) →
                    @Equation588CandidateRawTraversalSegment parameters ell H
                      sequence
                      (Sigma.fst.{0, 0}
                        (Subtype.val.{1}
                          (@Equation588OccurrenceOfIndex parameters ell H
                            sequence owner
                            upper)))
                      (Sigma.snd.{0, 0}
                        (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                          sequence owner
                          (@Equation588OccurrenceOfIndex parameters ell H
                            sequence owner
                            upper)))
                      (Sigma.snd.{0, 0}
                        (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                          sequence owner
                          (@Equation588OccurrenceOfIndex parameters ell H
                            sequence owner
                            upper)))
                      (@Equation588OrderedAdjacentSourceSegmentPair.upperStart parameters ell H
                        sequence owner
                        before after lower upper adjacent self)
                      (@Equation588OrderedAdjacentSourceSegmentPair.upperWalk parameters ell H
                        sequence owner
                        before after lower upper adjacent self) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588OrderedAdjacentSourceSegmentPair.upperSegment parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588OrderedAdjacentSourceSegmentPair.splicedWalk :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            {before after :
                List.{0}
                  (@Equation588PushoutLineOccurrenceIndex parameters ell H
                    sequence owner)} →
              {lower upper :
                  @Equation588PushoutLineOccurrenceIndex parameters ell H
                    sequence owner} →
                {adjacent :
                    Eq.{1}
                      (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
                        sequence owner)
                      (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after)))} →
                  (pair :
                      @Equation588OrderedAdjacentSourceSegmentPair parameters ell H
                        sequence owner
                        before after lower upper adjacent) →
                    RawIncidence.LineTraversal
                      (@equation588CandidateRawIncidence parameters ell H
                        sequence)
                      (@equation588CandidateRawPortTargetEdge parameters ell H
                        sequence
                        (Sigma.fst.{0, 0}
                          (Subtype.val.{1}
                            (@Equation588OccurrenceOfIndex parameters ell H
                              sequence
                              owner lower)))
                        (@Equation588CandidateRawTraversalSegment.incomingPort parameters ell H
                          sequence
                          (Sigma.fst.{0, 0}
                            (Subtype.val.{1}
                              (@Equation588OccurrenceOfIndex parameters ell H
                                sequence
                                owner lower)))
                          (Sigma.snd.{0, 0}
                            (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                              sequence
                              owner
                              (@Equation588OccurrenceOfIndex parameters ell H
                                sequence
                                owner lower)))
                          (Sigma.snd.{0, 0}
                            (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                              sequence
                              owner
                              (@Equation588OccurrenceOfIndex parameters ell H
                                sequence
                                owner lower)))
                          (@Equation588OrderedAdjacentSourceSegmentPair.lowerStart parameters ell H
                            sequence owner
                            before after lower upper adjacent pair)
                          (@Equation588OrderedAdjacentSourceSegmentPair.lowerWalk parameters ell H
                            sequence owner
                            before after lower upper adjacent pair)
                          (@Equation588OrderedAdjacentSourceSegmentPair.lowerSegment parameters ell H
                            sequence owner
                            before after lower upper adjacent pair)))
                      (@equation588CandidateRawAtom parameters ell H
                        sequence
                        (Sigma.fst.{0, 0}
                          (Subtype.val.{1}
                            (@Equation588OccurrenceOfIndex parameters ell H
                              sequence
                              owner lower)))
                        (@Equation588OrderedAdjacentSourceSegmentPair.lowerStart parameters ell H
                          sequence owner
                          before after lower upper adjacent pair))
                      (@equation588CandidateRawPortTargetEdge parameters ell H
                        sequence
                        (Sigma.fst.{0, 0}
                          (Subtype.val.{1}
                            (@Equation588OccurrenceOfIndex parameters ell H
                              sequence
                              owner upper)))
                        (@Equation588CandidateRawTraversalSegment.topPort parameters ell H
                          sequence
                          (Sigma.fst.{0, 0}
                            (Subtype.val.{1}
                              (@Equation588OccurrenceOfIndex parameters ell H
                                sequence
                                owner upper)))
                          (Sigma.snd.{0, 0}
                            (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                              sequence
                              owner
                              (@Equation588OccurrenceOfIndex parameters ell H
                                sequence
                                owner upper)))
                          (Sigma.snd.{0, 0}
                            (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                              sequence
                              owner
                              (@Equation588OccurrenceOfIndex parameters ell H
                                sequence
                                owner upper)))
                          (@Equation588OrderedAdjacentSourceSegmentPair.upperStart parameters ell H
                            sequence owner
                            before after lower upper adjacent pair)
                          (@Equation588OrderedAdjacentSourceSegmentPair.upperWalk parameters ell H
                            sequence owner
                            before after lower upper adjacent pair)
                          (@Equation588OrderedAdjacentSourceSegmentPair.upperSegment parameters ell H
                            sequence owner
                            before after lower upper adjacent pair))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.Equation588OrderedAdjacentSourceSegmentPair.splicedWalk parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedAdjacentUpperSegment_incoming_target_eq_bridge :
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
        sequence owner)
    (adjacent :
      Eq.{1}
        (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
          sequence owner)
        (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after))))
    {startAtom :
      RawIncidence.Atom
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence
                (Sigma.fst.{0, 0}
                  (Subtype.val.{1}
                    (@Equation588OccurrenceOfIndex parameters ell H
                      sequence owner
                      upper)))))))}
    {walk :
      RawIncidence.LineTraversal
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence
                (Sigma.fst.{0, 0}
                  (Subtype.val.{1}
                    (@Equation588OccurrenceOfIndex parameters ell H
                      sequence owner
                      upper)))))))
        (Sigma.snd.{0, 0}
          (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
            sequence owner
            (@Equation588OccurrenceOfIndex parameters ell H
              sequence owner upper)))
        startAtom
        (Sigma.snd.{0, 0}
          (@equation588PushoutLineOccurrenceTopEdge parameters ell H
            sequence owner
            (@Equation588OccurrenceOfIndex parameters ell H
              sequence owner upper)))}
    (segment :
      @Equation588CandidateRawTraversalSegment parameters ell H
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
        startAtom walk),
    Eq.{1}
      (@equation588CandidateRawPortTargetEdge parameters ell H
        sequence
        (Sigma.fst.{0, 0}
          (Subtype.val.{1}
            (@Equation588OccurrenceOfIndex parameters ell H
              sequence owner upper)))
        (@Equation588CandidateRawTraversalSegment.incomingPort parameters ell H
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
          startAtom walk segment))
      (@equation588CandidateRawCompressionBondEdge parameters ell H
        sequence
        (@equation588OrderedAdjacentCompressionBond parameters ell H
          sequence owner before after lower
          upper adjacent)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentUpperSegment_incoming_target_eq_bridge parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedAdjacentUpperSegment_incomingPort_eq_rightBottomBoundary :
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
        sequence owner)
    (adjacent :
      Eq.{1}
        (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
          sequence owner)
        (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after))))
    {startAtom :
      RawIncidence.Atom
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence
                (Sigma.fst.{0, 0}
                  (Subtype.val.{1}
                    (@Equation588OccurrenceOfIndex parameters ell H
                      sequence owner
                      upper)))))))}
    {walk :
      RawIncidence.LineTraversal
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence
                (Sigma.fst.{0, 0}
                  (Subtype.val.{1}
                    (@Equation588OccurrenceOfIndex parameters ell H
                      sequence owner
                      upper)))))))
        (Sigma.snd.{0, 0}
          (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
            sequence owner
            (@Equation588OccurrenceOfIndex parameters ell H
              sequence owner upper)))
        startAtom
        (Sigma.snd.{0, 0}
          (@equation588PushoutLineOccurrenceTopEdge parameters ell H
            sequence owner
            (@Equation588OccurrenceOfIndex parameters ell H
              sequence owner upper)))}
    (segment :
      @Equation588CandidateRawTraversalSegment parameters ell H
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
        startAtom walk),
    Eq.{1}
      (Sigma.mk.{0, 0}
        (Sigma.fst.{0, 0}
          (Subtype.val.{1}
            (@Equation588OccurrenceOfIndex parameters ell H
              sequence owner upper)))
        (@Equation588CandidateRawTraversalSegment.incomingPort parameters ell H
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
          startAtom walk segment))
      (@equation588GlobalCompressionBoundaryPort parameters ell H
        sequence
        (Prod.mk.{0, 0}
          (@equation588OrderedAdjacentCompressionBond parameters ell H
            sequence owner before after
            lower upper adjacent)
          Equation588MatchedEndRoleTag.rightBottom)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentUpperSegment_incomingPort_eq_rightBottomBoundary parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

end Boltzmann.HardSphere
