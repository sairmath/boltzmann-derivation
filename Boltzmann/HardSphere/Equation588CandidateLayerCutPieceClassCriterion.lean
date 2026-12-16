module

public import Boltzmann.HardSphere.Equation588FixedEndPieceClassObstruction
public import Boltzmann.HardSphere.Equation588CandidateLayerCutIsoCriterion

/-!
# Exact ordinary-cut recovery of a selected Definition-5.11 class

The actual candidate is supplied with its explicit inherited-label kernel
and corrected F qualification. The existing complete root-label transport
and source-exact cutting theorem then place its selected ordinary cut in
the SAME literal arbitrary-root Definition-5.11 carrier as the source
piece, without assuming consumed-free ends or a desired class equality.

Equality of these two genuine classes is equivalent to coarse labeled
equivalence, and therefore to the exact local condition that every consumed
source endpoint is free. Necessity uses the complete fixed-edge carrier
loss obstruction against EVERY raw isomorphism; sufficiency uses the
explicit canonical full physical isomorphism. No blanket fullness is added.

Source: Definitions 3.1--3.3, printed pages 25--27; Definition 5.7,
pages 40--42; the Definition-5.11 quotient and Remark 5.13, pages 47--48;
the construction before (5.88), pages 57--58; and the ordinary submolecule
rule in Definition 8.1(3), pages 67--68 of the locked arXiv:2408.07818v3.
This concerns one selected source piece and this actual candidate. It does
not descend gluing to a source-product quotient, prove a weighted sum
identity, or identify the ordinary submolecule with Definition-8.3 cutting.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- For a genuinely qualified candidate, ordinary cutting recovers the
selected coarse Definition-5.11 class EXACTLY when all endpoints consumed
from that selected source piece were free. The cut qualification and its
literal root set are derived before forming the displayed class. -/
theorem equation588CandidateLayerCut_pieceClass_eq_iff_consumedFree
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (hkernel : Equation588InheritedLabelKernelExact sequence)
    (candidateExactF : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell)
      (equation588CandidateLabeledMolecule sequence hkernel)) :
    definition511FAtRootClass
      (parameters.definition57ParametersAt (equation587AmbientPositiveLayer ell piece))
      piece.1 (sequence.roots (equation587CurrentRootIndex piece))
      (equation588CandidateLayerCutExactFAtRootOfCandidateExactF
        sequence piece hkernel candidateExactF) = sequence.pieceClass piece ↔
      ∀ edge : (sequence.pieces piece).1.data.incidence.Edge,
        Equation588TaggedEdgeConsumed (sequence := sequence) ⟨piece, edge⟩ →
          (sequence.pieces piece).1.data.incidence.edgeForm edge = .nonemptyEnd .free := by
  rw [Equation587ExactRegularRepresentativeSequence.pieceClass,
    definition511FAtRootClass_eq_iff]
  exact (equation588CandidateLayerCut_consumedFree_iff_labeledEquivalent
    sequence piece hkernel).symm

end

end Boltzmann.HardSphere
