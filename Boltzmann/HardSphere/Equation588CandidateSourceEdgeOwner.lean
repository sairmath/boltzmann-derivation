module

public import Boltzmann.HardSphere.Equation588CandidateSourceEdgeMembership

/-!
# Equation (5.88): candidate source-segment edge owners

This module propagates the exact encoded line owner along one lifted candidate
raw traversal.  For a literal pushout-line occurrence it then places every raw
segment edge in the exact implemented owner fiber.  The occurrence owner is
recovered pointwise from the source bottom-end selector and the established
pushout-line equivalence.

This is only the inclusion from one source segment into its final owner fiber.
It does not prove reverse coverage, cross-piece disjointness, splice nodup,
`LinePathWellFormed`, a molecule, or equation (5.88).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
namespace Section15StructuralEngine

open Boltzmann.Molecule

noncomputable section

theorem Equation588CandidateRawTraversalSegment.rawWalk_edge_owner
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
    (rawEdge : (equation588CandidateRawIncidence sequence).Edge)
    (rawMem : rawEdge ∈ segment.rawWalk.edges) :
    (equation588CandidateRawIncidence sequence).lineOfEdge rawEdge =
      equation588PushoutLineEquivIdentity sequence
        (equation588PushoutLineMk sequence
          ⟨piece,
            (sequence.pieces piece).1.data.incidence.lineOfEdge incoming⟩) := by
  exact segment.rawWalk.lineOfEdge_eq_of_mem_edges
    segment.incoming_target_owner rawMem

theorem Equation588CandidateRawTraversalSegment.rawWalk_edge_mem_ownerFiber
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {owner : Equation588PushoutLine sequence}
    (occurrence : Equation588PushoutLineOccurrence sequence owner)
    {atom : (sequence.pieces occurrence.1.1).1.data.incidence.Atom}
    {walk : (sequence.pieces occurrence.1.1).1.data.incidence.LineTraversal
      (equation588PushoutLineOccurrenceBottomEdge occurrence).2 atom
      (equation588PushoutLineOccurrenceTopEdge occurrence).2}
    (segment : Equation588CandidateRawTraversalSegment occurrence.1.1 walk)
    (rawEdge : (equation588CandidateRawIncidence sequence).Edge)
    (rawMem : rawEdge ∈ segment.rawWalk.edges) :
    rawEdge ∈ (equation588CandidateRawIncidence sequence).edgesOfLine
      (equation588PushoutLineEquivIdentity sequence owner) := by
  rw [(equation588CandidateRawIncidence sequence).mem_edgesOfLine]
  have rawOwner := segment.rawWalk_edge_owner rawEdge rawMem
  rw [rawOwner]
  apply congrArg (equation588PushoutLineEquivIdentity sequence)
  calc
    equation588PushoutLineMk sequence
        ⟨occurrence.1.1,
          (sequence.pieces occurrence.1.1).1.data.incidence.lineOfEdge
            (equation588PushoutLineOccurrenceBottomEdge occurrence).2⟩ =
        equation588PushoutLineMk sequence occurrence.1 := by
      apply congrArg (equation588PushoutLineMk sequence)
      apply Sigma.ext
      · rfl
      · exact heq_of_eq
          ((sequence.pieces occurrence.1.1).1.wellFormed.lineEndWellFormed
            |>.lineOfEdge_bottomEndOf occurrence.1.2)
    _ = owner := occurrence.2

end

end Section15StructuralEngine

/-! Compatibility API: original regular types and computational entry points
are retained; their proofs and implementation reuse the structural engine. -/

open Boltzmann.Molecule

theorem Equation588CandidateRawTraversalSegment.rawWalk_edge_mem_ownerFiber :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {owner :
      @Equation588PushoutLine parameters ell H
        sequence}
    (occurrence :
      @Equation588PushoutLineOccurrence parameters ell H
        sequence owner)
    {atom :
      RawIncidence.Atom
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence
                (Sigma.fst.{0, 0} (Subtype.val.{1} occurrence))))))}
    {walk :
      RawIncidence.LineTraversal
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence
                (Sigma.fst.{0, 0} (Subtype.val.{1} occurrence))))))
        (Sigma.snd.{0, 0}
          (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
            sequence owner occurrence))
        atom
        (Sigma.snd.{0, 0}
          (@equation588PushoutLineOccurrenceTopEdge parameters ell H
            sequence owner occurrence))}
    (segment :
      @Equation588CandidateRawTraversalSegment parameters ell H
        sequence
        (Sigma.fst.{0, 0} (Subtype.val.{1} occurrence))
        (Sigma.snd.{0, 0}
          (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
            sequence owner occurrence))
        (Sigma.snd.{0, 0}
          (@equation588PushoutLineOccurrenceTopEdge parameters ell H
            sequence owner occurrence))
        atom walk)
    (rawEdge :
      RawIncidence.Edge
        (@equation588CandidateRawIncidence parameters ell H
          sequence)),
    Membership.mem.{0, 0}
        (RawIncidence.LineTraversal.edges
          (@Equation588CandidateRawTraversalSegment.rawWalk parameters ell H
            sequence
            (Sigma.fst.{0, 0} (Subtype.val.{1} occurrence))
            (Sigma.snd.{0, 0}
              (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                sequence owner occurrence))
            (Sigma.snd.{0, 0}
              (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                sequence owner occurrence))
            atom walk segment))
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
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588CandidateRawTraversalSegment.rawWalk_edge_mem_ownerFiber parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem Equation588CandidateRawTraversalSegment.rawWalk_edge_owner :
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
        rawEdge →
      Eq.{1}
        (RawIncidence.lineOfEdge
          (@equation588CandidateRawIncidence parameters ell H
            sequence)
          rawEdge)
        (DFunLike.coe.{1, 1, 1}
          (@equation588PushoutLineEquivIdentity parameters ell H
            sequence)
          (@equation588PushoutLineMk parameters ell H
            sequence
            (Sigma.mk.{0, 0} piece
              (RawIncidence.lineOfEdge
                (MoleculeData.incidence
                  (LabeledMolecule.data
                    (Subtype.val.{1}
                      (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                        sequence piece))))
                incoming)))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588CandidateRawTraversalSegment.rawWalk_edge_owner parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

end Boltzmann.HardSphere
