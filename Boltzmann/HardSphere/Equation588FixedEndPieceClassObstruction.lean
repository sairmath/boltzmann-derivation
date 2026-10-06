module

public import Boltzmann.HardSphere.Equation588CandidateLayerCutLayersLabels
public import Boltzmann.HardSphere.LayerCutFQualification
public import Boltzmann.HardSphere.Equation588FixedEndQualifiedCounterexample

/-!
# Fixed-end loss separates the actual Definition-5.11 piece classes

The complete cut-to-piece line equivalence preserves exactly the root-label
set even when consumed fixed ends obstruct any structural isomorphism.
If the actual candidate is a corrected F representative, its ordinary cut
is qualified by the already proved source-exact cutting theorem, not by a
free-end or isomorphism premise. Both classes therefore inhabit the SAME
literal arbitrary-root Definition-5.11 quotient. Equality in that quotient
would give a complete labeled isomorphism and hence an actual raw incidence
isomorphism, contradicting the full fixed-edge-carrier loss theorem.

The concrete consumer derives candidate qualification and the label kernel
from the actual one-collision source sequence. Its only numerical condition
is the displayed strict Lambda bound; adjacent indices exhibit the consumed
fixed endpoint. This disproves that ordinary-cut recovery for this sequence,
not the weighted equation (5.88), a different source-domain interpretation,
or any statement about parameters not satisfying those numerical conditions.

Source: complete Definitions 3.1--3.3, pages 25--27; Definition 5.7,
pages 40--42; the actual Definition-5.11 quotient, pages 47--48;
(5.87)--(5.88), pages 57--58; and ordinary Definition 8.1(3), pages 67--68.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
variable (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
variable (piece : PositiveCumulantLayerIndex ell.1)
variable (hkernel : Equation588InheritedLabelKernelExact sequence)

/-- Root-label sets agree on the complete carrier even without any
consumed-free assumption or structural cut isomorphism. -/
theorem equation588CandidateLayerCut_rootLabelSet_eq :
    ((equation588CandidateLabeledMolecule sequence hkernel).layerCut
      (equation588CandidatePieceLayer piece)).labels.rootLabelSet
        ((equation588CandidateLabeledMolecule sequence hkernel).layerCut
          (equation588CandidatePieceLayer piece)).data.layers =
      sequence.roots (equation587CurrentRootIndex piece) := by
  rw [← sequence.piece_rootLabelSet_eq piece]
  ext label
  rw [LineLabeling.mem_rootLabelSet, LineLabeling.mem_rootLabelSet]
  constructor
  · rintro ⟨line, root, labeled⟩
    refine ⟨equation588CandidateLayerCutLineEquiv sequence piece line,
      (equation588CandidateLayerCut_isRootLine_iff sequence piece line).mp root, ?_⟩
    exact (equation588CandidateLayerCut_label sequence piece hkernel line).trans labeled
  · rintro ⟨line, root, labeled⟩
    let cutLine := (equation588CandidateLayerCutLineEquiv sequence piece).symm line
    refine ⟨cutLine,
      (equation588CandidateLayerCut_isRootLine_iff sequence piece cutLine).mpr ?_, ?_⟩
    · simpa only [cutLine, Equiv.apply_symm_apply] using root
    · have preserved := equation588CandidateLayerCut_label sequence piece hkernel cutLine
      rw [show equation588CandidateLayerCutLineEquiv sequence piece cutLine = line from
        (equation588CandidateLayerCutLineEquiv sequence piece).apply_symm_apply line] at preserved
      exact preserved.symm.trans labeled

/-- Qualification of the actual candidate implies qualification of its
ordinary selected cut, with the exact source-piece parameter pair and H.
The candidate qualification is visible; no cut-typing premise is assumed. -/
theorem equation588CandidateLayerCut_exactFAtRoot_of_candidateExactF
    (candidateExactF : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell)
      (equation588CandidateLabeledMolecule sequence hkernel)) :
    Definition57ExactIsFRepresentativeAtRoot
      (parameters.definition57ParametersAt (equation587AmbientPositiveLayer ell piece))
      piece.1 (sequence.roots (equation587CurrentRootIndex piece))
      ((equation588CandidateLabeledMolecule sequence hkernel).layerCut
        (equation588CandidatePieceLayer piece)) := by
  have qualified := layerCut_isDefinition57ExactFAtRoot_of_exactF
    (equation588CandidateLabeledMolecule sequence hkernel) candidateExactF
    (equation588CandidatePieceLayer piece)
  rw [← (equation588CandidateLabeledMolecule sequence hkernel).layerCut_rootLabelSet
    (equation588CandidatePieceLayer piece)] at qualified
  rw [equation588CandidateLayerCut_rootLabelSet_eq sequence piece hkernel] at qualified
  exact qualified

/-- The actual selected cut, placed in the source piece's literal class
carrier only after qualification has been derived from the candidate. -/
def equation588CandidateLayerCutExactFAtRootOfCandidateExactF
    (candidateExactF : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell)
      (equation588CandidateLabeledMolecule sequence hkernel)) :
    Definition57ExactFAtRoot
      (parameters.definition57ParametersAt (equation587AmbientPositiveLayer ell piece))
      piece.1 (sequence.roots (equation587CurrentRootIndex piece)) :=
  ⟨(equation588CandidateLabeledMolecule sequence hkernel).layerCut
      (equation588CandidatePieceLayer piece),
    equation588CandidateLayerCut_exactFAtRoot_of_candidateExactF
      sequence piece hkernel candidateExactF⟩

/-- A supplied consumed fixed endpoint separates the two genuine
Definition-5.11 classes, not merely their prescribed carrier maps. -/
theorem equation588CandidateLayerCut_pieceClass_ne_of_fixed_consumed
    (candidateExactF : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell)
      (equation588CandidateLabeledMolecule sequence hkernel))
    (edge : (sequence.pieces piece).1.data.incidence.Edge)
    (consumed : Equation588TaggedEdgeConsumed (sequence := sequence) ⟨piece, edge⟩)
    (fixed : (sequence.pieces piece).1.data.incidence.edgeForm edge = .nonemptyEnd .fixed) :
    definition511FAtRootClass
      (parameters.definition57ParametersAt (equation587AmbientPositiveLayer ell piece))
      piece.1 (sequence.roots (equation587CurrentRootIndex piece))
      (equation588CandidateLayerCutExactFAtRootOfCandidateExactF
        sequence piece hkernel candidateExactF) ≠ sequence.pieceClass piece := by
  intro equal
  have equivalent : LabeledMoleculeEquivalent
      ((equation588CandidateLabeledMolecule sequence hkernel).layerCut
        (equation588CandidatePieceLayer piece)) (sequence.pieces piece).1 :=
    Quotient.exact equal
  obtain ⟨iso⟩ := equivalent
  exact equation588CandidateLayerCut_no_rawIso_of_fixed_consumed
    sequence piece edge consumed fixed ⟨iso.dataIso.incidenceIso⟩

/-- The fully qualified fixed-end sequence gives genuinely different
selected piece classes at every non-first layer. All qualification,
kernel and fixed-end facts are derived; only the numerical caps remain. -/
theorem fixedEndQualifiedCandidate_cut_pieceClass_ne
    (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (hLambda : ∀ piece : PositiveCumulantLayerIndex ell.1,
      1 < parameters.Lambda piece.1)
    (current next : PositiveCumulantLayerIndex ell.1)
    (adjacent : current.1 + 1 = next.1) :
    definition511FAtRootClass
      (parameters.definition57ParametersAt (equation587AmbientPositiveLayer ell next))
      next.1 ((fixedEndExactSequence parameters ell hLambda).roots
        (equation587CurrentRootIndex next))
      (equation588CandidateLayerCutExactFAtRootOfCandidateExactF
        (fixedEndExactSequence parameters ell hLambda) next
        (fixedEndExactSequence_inheritedLabelKernelExact parameters ell hLambda)
        (fixedEndQualifiedCandidate_exactF parameters ell hLambda)) ≠
      (fixedEndExactSequence parameters ell hLambda).pieceClass next :=
  equation588CandidateLayerCut_pieceClass_ne_of_fixed_consumed
    (fixedEndExactSequence parameters ell hLambda) next
    (fixedEndExactSequence_inheritedLabelKernelExact parameters ell hLambda)
    (fixedEndQualifiedCandidate_exactF parameters ell hLambda) _
    (fixedEndExactSequence_firstBottom_consumed parameters ell hLambda
      current next adjacent)
    (SingleCollisionFixedEnd.singleCollisionFixedBottomFirstLine_bottomForm next.1)

end

end Boltzmann.HardSphere
