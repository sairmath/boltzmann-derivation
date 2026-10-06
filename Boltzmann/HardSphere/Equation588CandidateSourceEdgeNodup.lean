module

public import Boltzmann.HardSphere.Equation588CandidateSourceTraversalLift
public import Boltzmann.HardSphere.Equation588GlobalPortTargetCollision

/-!
# Equation (5.88): candidate source-segment edge nodup

This module proves that port redirection is injective on literal
edge identities inside one fixed source piece.  It then packages the exact
local-edge/raw-edge representation relation as bi-unique and transports
source traversal edge nodup to the lifted candidate raw traversal segment.

The result is local to one source piece.  It does not assert cross-piece edge
disjointness, splice nodup, edge-fiber coverage, `LinePathWellFormed`, or
equation (5.88).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
namespace Section15StructuralEngine

open Boltzmann.Molecule

noncomputable section

/-- Inside one fixed source piece, two explicit ports have equal final raw
targets exactly when they lie on the same literal local edge. -/
theorem equation588CandidateRawPortTargetEdge_eq_iff_localPortEdge_eq
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (piece : PositiveCumulantLayerIndex ell.1)
    (firstPort secondPort :
      (sequence.pieces piece).1.data.incidence.Port) :
    equation588CandidateRawPortTargetEdge piece firstPort =
        equation588CandidateRawPortTargetEdge piece secondPort ↔
      (sequence.pieces piece).1.data.incidence.portEdge firstPort =
        (sequence.pieces piece).1.data.incidence.portEdge secondPort := by
  let firstTagged : Equation588TaggedPort sequence := ⟨piece, firstPort⟩
  let secondTagged : Equation588TaggedPort sequence := ⟨piece, secondPort⟩
  constructor
  · intro targetEqual
    have encodedEqual := targetEqual
    change equation588GlobalEdgeSlotEquivIdentity sequence
          (equation588GlobalPortEdge firstTagged) =
        equation588GlobalEdgeSlotEquivIdentity sequence
          (equation588GlobalPortEdge secondTagged) at encodedEqual
    rcases
        (equation588CandidateRawPortTargetEdge_eq_iff_targetCollision
          firstTagged secondTagged).mp encodedEqual with
      source | compression
    · have taggedEdgeEqual := source.2.2
      change (⟨piece,
          (sequence.pieces piece).1.data.incidence.portEdge firstPort⟩ :
            Equation588TaggedEdge sequence) =
        (⟨piece,
          (sequence.pieces piece).1.data.incidence.portEdge secondPort⟩ :
            Equation588TaggedEdge sequence) at taggedEdgeEqual
      exact eq_of_heq (Sigma.mk.inj_iff.mp taggedEdgeEqual).2
    · rcases compression with
        ⟨bond, firstRole, secondRole, firstEqual, secondEqual⟩
      let run := equation588GlobalCompressionBondRun bond
      cases firstRole <;> cases secondRole
      · have taggedEqual : firstTagged = secondTagged :=
          firstEqual.trans secondEqual.symm
        change (⟨piece, firstPort⟩ : Equation588TaggedPort sequence) =
          ⟨piece, secondPort⟩ at taggedEqual
        have portEqual : firstPort = secondPort :=
          eq_of_heq (Sigma.mk.inj_iff.mp taggedEqual).2
        exact congrArg
          (sequence.pieces piece).1.data.incidence.portEdge portEqual
      · have firstPieceEqual := congrArg Sigma.fst firstEqual
        have secondPieceEqual := congrArg Sigma.fst secondEqual
        change piece = run.lower.1.1 at firstPieceEqual
        change piece = run.upper.1.1 at secondPieceEqual
        have piecesEqual : run.lower.1.1 = run.upper.1.1 :=
          firstPieceEqual.symm.trans secondPieceEqual
        have valuesEqual := congrArg Subtype.val piecesEqual
        exact False.elim ((Nat.ne_of_lt run.lower_lt_upper) valuesEqual)
      · have firstPieceEqual := congrArg Sigma.fst firstEqual
        have secondPieceEqual := congrArg Sigma.fst secondEqual
        change piece = run.upper.1.1 at firstPieceEqual
        change piece = run.lower.1.1 at secondPieceEqual
        have piecesEqual : run.lower.1.1 = run.upper.1.1 :=
          secondPieceEqual.symm.trans firstPieceEqual
        have valuesEqual := congrArg Subtype.val piecesEqual
        exact False.elim ((Nat.ne_of_lt run.lower_lt_upper) valuesEqual)
      · have taggedEqual : firstTagged = secondTagged :=
          firstEqual.trans secondEqual.symm
        change (⟨piece, firstPort⟩ : Equation588TaggedPort sequence) =
          ⟨piece, secondPort⟩ at taggedEqual
        have portEqual : firstPort = secondPort :=
          eq_of_heq (Sigma.mk.inj_iff.mp taggedEqual).2
        exact congrArg
          (sequence.pieces piece).1.data.incidence.portEdge portEqual
  · intro edgeEqual
    exact equation588CandidateRawPortTargetEdge_eq_of_localPortEdge_eq
      piece firstPort secondPort edgeEqual

/-- For a fixed source piece, the exact local-edge/raw-edge representation
relation is bi-unique. -/
theorem equation588CandidateRawEdgeRepresentsLocal_biUnique
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (piece : PositiveCumulantLayerIndex ell.1) :
    Relator.BiUnique
      (Equation588CandidateRawEdgeRepresentsLocal (sequence := sequence)
        piece) := by
  constructor
  · intro firstLocal secondLocal rawEdge firstRep secondRep
    rcases firstRep with ⟨firstPort, firstPortEdge, firstRawTarget⟩
    rcases secondRep with ⟨secondPort, secondPortEdge, secondRawTarget⟩
    have targetEqual :
        equation588CandidateRawPortTargetEdge piece firstPort =
          equation588CandidateRawPortTargetEdge piece secondPort :=
      firstRawTarget.symm.trans secondRawTarget
    exact firstPortEdge.symm.trans
      (((equation588CandidateRawPortTargetEdge_eq_iff_localPortEdge_eq
        piece firstPort secondPort).mp targetEqual).trans secondPortEdge)
  · intro localEdge firstRaw secondRaw firstRep secondRep
    rcases firstRep with ⟨firstPort, firstPortEdge, firstRawTarget⟩
    rcases secondRep with ⟨secondPort, secondPortEdge, secondRawTarget⟩
    have localPortEdgeEqual :
        (sequence.pieces piece).1.data.incidence.portEdge firstPort =
          (sequence.pieces piece).1.data.incidence.portEdge secondPort :=
      firstPortEdge.trans secondPortEdge.symm
    have targetEqual :=
      (equation588CandidateRawPortTargetEdge_eq_iff_localPortEdge_eq
        piece firstPort secondPort).mpr localPortEdgeEqual
    exact firstRawTarget.trans (targetEqual.trans secondRawTarget.symm)

/-- The raw edge list of one lifted source traversal is duplicate-free exactly
when its literal source edge list is duplicate-free. -/
theorem Equation588CandidateRawTraversalSegment.rawWalk_edges_nodup_iff
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {piece : PositiveCumulantLayerIndex ell.1}
    {incoming top : (sequence.pieces piece).1.data.incidence.Edge}
    {atom : (sequence.pieces piece).1.data.incidence.Atom}
    {walk : (sequence.pieces piece).1.data.incidence.LineTraversal
      incoming atom top}
    (segment : Equation588CandidateRawTraversalSegment piece walk) :
    segment.rawWalk.edges.Nodup ↔ walk.edges.Nodup := by
  exact (List.rel_nodup
    (equation588CandidateRawEdgeRepresentsLocal_biUnique piece)
    segment.edges_exact).symm

/-- Source traversal edge nodup therefore transfers pointwise to its exact
candidate raw traversal segment. -/
theorem Equation588CandidateRawTraversalSegment.rawWalk_edges_nodup
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {piece : PositiveCumulantLayerIndex ell.1}
    {incoming top : (sequence.pieces piece).1.data.incidence.Edge}
    {atom : (sequence.pieces piece).1.data.incidence.Atom}
    {walk : (sequence.pieces piece).1.data.incidence.LineTraversal
      incoming atom top}
    (segment : Equation588CandidateRawTraversalSegment piece walk)
    (sourceNodup : walk.edges.Nodup) :
    segment.rawWalk.edges.Nodup :=
  (segment.rawWalk_edges_nodup_iff).mpr
    sourceNodup

end

end Section15StructuralEngine

/-! Compatibility API: original regular types and computational entry points
are retained; their proofs and implementation reuse the structural engine. -/

open Boltzmann.Molecule

theorem equation588CandidateRawEdgeRepresentsLocal_biUnique :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)),
    Relator.BiUnique.{1, 1}
      (@Equation588CandidateRawEdgeRepresentsLocal parameters ell H
        sequence piece) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawEdgeRepresentsLocal_biUnique parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRawPortTargetEdge_eq_iff_localPortEdge_eq :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell))
    (firstPort secondPort :
      RawIncidence.Port
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))),
    Eq.{1}
        (@equation588CandidateRawPortTargetEdge parameters ell H
          sequence piece firstPort)
        (@equation588CandidateRawPortTargetEdge parameters ell H
          sequence piece secondPort) ↔
      Eq.{1}
        (RawIncidence.portEdge
          (MoleculeData.incidence
            (LabeledMolecule.data
              (Subtype.val.{1}
                (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                  sequence piece))))
          firstPort)
        (RawIncidence.portEdge
          (MoleculeData.incidence
            (LabeledMolecule.data
              (Subtype.val.{1}
                (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                  sequence piece))))
          secondPort) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawPortTargetEdge_eq_iff_localPortEdge_eq parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem Equation588CandidateRawTraversalSegment.rawWalk_edges_nodup :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)}
    {incoming top :
      RawIncidence.Edge
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))}
    {atom :
      RawIncidence.Atom
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))}
    {walk :
      RawIncidence.LineTraversal
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))
        incoming atom top}
    (segment :
      @Equation588CandidateRawTraversalSegment parameters ell H
        sequence piece incoming top atom
        walk),
    List.Nodup.{0} (RawIncidence.LineTraversal.edges walk) →
      List.Nodup.{0}
        (RawIncidence.LineTraversal.edges
          (@Equation588CandidateRawTraversalSegment.rawWalk parameters ell H
            sequence piece incoming top
            atom walk segment)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588CandidateRawTraversalSegment.rawWalk_edges_nodup parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem Equation588CandidateRawTraversalSegment.rawWalk_edges_nodup_iff :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)}
    {incoming top :
      RawIncidence.Edge
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))}
    {atom :
      RawIncidence.Atom
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))}
    {walk :
      RawIncidence.LineTraversal
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))
        incoming atom top}
    (segment :
      @Equation588CandidateRawTraversalSegment parameters ell H
        sequence piece incoming top atom
        walk),
    List.Nodup.{0}
        (RawIncidence.LineTraversal.edges
          (@Equation588CandidateRawTraversalSegment.rawWalk parameters ell H
            sequence piece incoming top
            atom walk segment)) ↔
      List.Nodup.{0} (RawIncidence.LineTraversal.edges walk) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588CandidateRawTraversalSegment.rawWalk_edges_nodup_iff parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

end Boltzmann.HardSphere
