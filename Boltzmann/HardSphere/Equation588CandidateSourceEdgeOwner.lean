import Boltzmann.HardSphere.Equation588CandidateSourceEdgeMembership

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

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

theorem Equation588CandidateRawTraversalSegment.rawWalk_edge_owner
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H}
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
      Equation587ExactRegularRepresentativeSequence parameters ell H}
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

end Boltzmann.HardSphere
