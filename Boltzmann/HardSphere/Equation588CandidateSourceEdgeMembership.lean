module

public import Boltzmann.HardSphere.Equation588CandidateSourceEdgeCollision
public import Boltzmann.HardSphere.Equation588CandidateSourceEdgeNodup

/-!
# Equation (5.88): exact candidate source-segment edge membership

This module transports membership in both directions through the
pointwise `Forall₂` edge certificate of one lifted source traversal.  It then
rewrites the literal source traversal list by its exact source edge-fiber
finset equality.  All conclusions retain a local edge and its explicit raw
representation witness.

No finset cardinality is used.  This file does not prove cross-piece
disjointness, splice nodup, final owner-fiber coverage, `LinePathWellFormed`,
or equation (5.88).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
namespace Section15StructuralEngine

open Boltzmann.Molecule

noncomputable section

/-- A left-list member of a pointwise `Forall₂` relation has an exact related
member on the right. -/
theorem equation588ListForall₂_left_mem_exists_right
    {α β : Type*} {relation : α → β → Prop}
    {left : List α} {right : List β}
    (related : List.Forall₂ relation left right)
    {leftValue : α} (leftMem : leftValue ∈ left) :
    ∃ rightValue : β, rightValue ∈ right ∧ relation leftValue rightValue := by
  induction related with
  | nil => simp at leftMem
  | @cons leftHead rightHead leftTail rightTail headRelated tailRelated ih =>
      simp only [List.mem_cons] at leftMem
      rcases leftMem with leftEqual | leftMem
      · subst leftEqual
        exact ⟨rightHead, by simp, headRelated⟩
      · rcases ih leftMem with ⟨rightValue, rightMem, valueRelated⟩
        exact ⟨rightValue, by simp [rightMem], valueRelated⟩

/-- Membership in one lifted raw edge list is exactly membership of an
explicit represented local edge in the literal source traversal list. -/
theorem Equation588CandidateRawTraversalSegment.rawWalk_edge_mem_iff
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
    (rawEdge : (equation588CandidateRawIncidence sequence).Edge) :
    rawEdge ∈ segment.rawWalk.edges ↔
      ∃ localEdge : (sequence.pieces piece).1.data.incidence.Edge,
        localEdge ∈ walk.edges ∧
          Equation588CandidateRawEdgeRepresentsLocal
            piece localEdge rawEdge := by
  constructor
  · intro rawMem
    rcases equation588ListForall₂_right_mem_exists_left
        segment.edges_exact rawMem with
      ⟨localEdge, localMem, represents⟩
    exact ⟨localEdge, localMem, represents⟩
  · rintro ⟨localEdge, localMem, represents⟩
    rcases equation588ListForall₂_left_mem_exists_right
        segment.edges_exact localMem with
      ⟨representedRaw, representedMem, represented⟩
    have rawEqual : representedRaw = rawEdge :=
      (equation588CandidateRawEdgeRepresentsLocal_biUnique piece).2
        represented represents
    simpa [rawEqual] using representedMem

/-- The list membership characterization is unchanged when stated through
the list's exact `toFinset`. -/
theorem Equation588CandidateRawTraversalSegment.rawWalk_edge_toFinset_mem_iff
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
    (rawEdge : (equation588CandidateRawIncidence sequence).Edge) :
    rawEdge ∈ segment.rawWalk.edges.toFinset ↔
      ∃ localEdge : (sequence.pieces piece).1.data.incidence.Edge,
        localEdge ∈ walk.edges.toFinset ∧
          Equation588CandidateRawEdgeRepresentsLocal
            piece localEdge rawEdge := by
  simpa using
    segment.rawWalk_edge_mem_iff rawEdge

/-- If the source traversal list is exactly its literal line edge fiber, raw
segment membership is exactly representation of a member of that fiber. -/
theorem Equation588CandidateRawTraversalSegment.rawWalk_edge_mem_iff_sourceFiber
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
    (line : (sequence.pieces piece).1.data.incidence.Line)
    (sourceEdgesExact : walk.edges.toFinset =
      (sequence.pieces piece).1.data.incidence.edgesOfLine line)
    (rawEdge : (equation588CandidateRawIncidence sequence).Edge) :
    rawEdge ∈ segment.rawWalk.edges ↔
      ∃ localEdge : (sequence.pieces piece).1.data.incidence.Edge,
        localEdge ∈
            (sequence.pieces piece).1.data.incidence.edgesOfLine line ∧
          Equation588CandidateRawEdgeRepresentsLocal
            piece localEdge rawEdge := by
  rw [segment.rawWalk_edge_mem_iff]
  constructor
  · rintro ⟨localEdge, localMem, represents⟩
    have localFinsetMem : localEdge ∈ walk.edges.toFinset := by
      simpa using localMem
    have sourceFiberMem : localEdge ∈
        (sequence.pieces piece).1.data.incidence.edgesOfLine line := by
      rw [← sourceEdgesExact]
      exact localFinsetMem
    exact ⟨localEdge, sourceFiberMem, represents⟩
  · rintro ⟨localEdge, localMem, represents⟩
    have localFinsetMem : localEdge ∈ walk.edges.toFinset := by
      rw [sourceEdgesExact]
      exact localMem
    have localListMem : localEdge ∈ walk.edges := by
      simpa using localFinsetMem
    exact ⟨localEdge, localListMem, represents⟩

end

end Section15StructuralEngine

/-! Compatibility API: original regular types and computational entry points
are retained; their proofs and implementation reuse the structural engine. -/

open Boltzmann.Molecule

theorem Equation588CandidateRawTraversalSegment.rawWalk_edge_mem_iff :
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
        walk)
    (rawEdge :
      RawIncidence.Edge
        (@equation588CandidateRawIncidence parameters ell H
          sequence)),
    Membership.mem.{0, 0}
        (RawIncidence.LineTraversal.edges
          (@Equation588CandidateRawTraversalSegment.rawWalk parameters ell H
            sequence piece incoming top
            atom walk segment))
        rawEdge ↔
      Exists.{1}
        fun
          (localEdge :
            RawIncidence.Edge
              (MoleculeData.incidence
                (LabeledMolecule.data
                  (Subtype.val.{1}
                    (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                      sequence
                      piece))))) =>
        Membership.mem.{0, 0} (RawIncidence.LineTraversal.edges walk) localEdge ∧
          @Equation588CandidateRawEdgeRepresentsLocal parameters ell H
            sequence piece localEdge
            rawEdge :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588CandidateRawTraversalSegment.rawWalk_edge_mem_iff parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem Equation588CandidateRawTraversalSegment.rawWalk_edge_mem_iff_sourceFiber :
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
        walk)
    (line :
      RawIncidence.Line
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))),
    Eq.{1} (List.toFinset.{0} (RawIncidence.LineTraversal.edges walk))
        (RawIncidence.edgesOfLine
          (MoleculeData.incidence
            (LabeledMolecule.data
              (Subtype.val.{1}
                (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                  sequence piece))))
          line) →
      ∀
        (rawEdge :
          RawIncidence.Edge
            (@equation588CandidateRawIncidence parameters ell H
              sequence)),
        Membership.mem.{0, 0}
            (RawIncidence.LineTraversal.edges
              (@Equation588CandidateRawTraversalSegment.rawWalk parameters ell H
                sequence piece incoming top
                atom walk segment))
            rawEdge ↔
          Exists.{1}
            fun
              (localEdge :
                RawIncidence.Edge
                  (MoleculeData.incidence
                    (LabeledMolecule.data
                      (Subtype.val.{1}
                        (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                          sequence
                          piece))))) =>
            Membership.mem.{0, 0}
                (RawIncidence.edgesOfLine
                  (MoleculeData.incidence
                    (LabeledMolecule.data
                      (Subtype.val.{1}
                        (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                          sequence
                          piece))))
                  line)
                localEdge ∧
              @Equation588CandidateRawEdgeRepresentsLocal parameters ell H
                sequence piece localEdge
                rawEdge :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588CandidateRawTraversalSegment.rawWalk_edge_mem_iff_sourceFiber parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem Equation588CandidateRawTraversalSegment.rawWalk_edge_toFinset_mem_iff :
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
        walk)
    (rawEdge :
      RawIncidence.Edge
        (@equation588CandidateRawIncidence parameters ell H
          sequence)),
    Membership.mem.{0, 0}
        (List.toFinset.{0}
          (RawIncidence.LineTraversal.edges
            (@Equation588CandidateRawTraversalSegment.rawWalk parameters ell H
              sequence piece incoming top
              atom walk segment)))
        rawEdge ↔
      Exists.{1}
        fun
          (localEdge :
            RawIncidence.Edge
              (MoleculeData.incidence
                (LabeledMolecule.data
                  (Subtype.val.{1}
                    (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                      sequence
                      piece))))) =>
        Membership.mem.{0, 0} (List.toFinset.{0} (RawIncidence.LineTraversal.edges walk)) localEdge ∧
          @Equation588CandidateRawEdgeRepresentsLocal parameters ell H
            sequence piece localEdge
            rawEdge :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588CandidateRawTraversalSegment.rawWalk_edge_toFinset_mem_iff parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

end Boltzmann.HardSphere
