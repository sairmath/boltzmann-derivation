module

public import Boltzmann.HardSphere.Equation588CandidateLayerCutSurvivingForms
public import Boltzmann.HardSphere.Equation588CandidateLayerCutConsumedEndObstruction

/-!
# Exact conditional form recovery at a selected candidate cut

The additional source condition is exactly that every consumed edge in the
selected source piece is a FREE nonempty end. It is not a form-preservation
certificate or blanket fullness. Surviving edges retain all their original
incidences and forms, while a consumed boundary becomes a free cut end.
The complete edge equivalence then preserves every actual edge form,
including inherited fixed ends and zero-port empty ends.

Source: Definitions 3.1--3.3, pages 25--27; Definition 5.7(3), pages 40--42;
the merge (5.87)--(5.88), pages 57--58; and Definition 8.1(3), pages 67--68.
This condition is displayed explicitly, not asserted for arbitrary sequences.
No arbitrary quotient descent or equation-(5.88) sum identity is concluded.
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

/-- The exact consumed-end condition suffices for every actual port-edge form. -/
theorem equation588CandidateLayerCut_portEdge_form_of_consumedFree
    (hfree : ∀ edge : (sequence.pieces piece).1.data.incidence.Edge,
      Equation588TaggedEdgeConsumed (sequence := sequence) ⟨piece, edge⟩ →
        (sequence.pieces piece).1.data.incidence.edgeForm edge = .nonemptyEnd .free)
    (port : (sequence.pieces piece).1.data.incidence.Port) :
    ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.edgeForm
      (((equation588CandidateMoleculeData sequence).layerCutMoleculeData
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer piece)).incidence.portEdge
        ((equation588CandidateLayerCutPortEquiv sequence piece).symm port)) =
      (sequence.pieces piece).1.data.incidence.edgeForm
        ((sequence.pieces piece).1.data.incidence.portEdge port) := by
  by_cases consumed : Equation588TaggedEdgeConsumed (sequence := sequence)
      ⟨piece, (sequence.pieces piece).1.data.incidence.portEdge port⟩
  · rw [equation588CandidateLayerCut_portEdgeForm_free_of_consumed
      sequence piece port consumed, hfree _ consumed]
  · exact equation588CandidateLayerCut_portEdge_form_of_survives sequence piece port
      ⟨equation588TaggedPortOccurrence_nonempty ⟨piece, port⟩, consumed⟩

/-- Under ONLY the displayed consumed-end condition, the complete actual
edge map preserves bond, emptyEnd, and the entire fixed/free end status. -/
theorem equation588CandidateLayerCutEdgeEquiv_form_of_consumedFree
    (hfree : ∀ edge : (sequence.pieces piece).1.data.incidence.Edge,
      Equation588TaggedEdgeConsumed (sequence := sequence) ⟨piece, edge⟩ →
        (sequence.pieces piece).1.data.incidence.edgeForm edge = .nonemptyEnd .free)
    (edge : ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.Edge) :
    (sequence.pieces piece).1.data.incidence.edgeForm
        (equation588CandidateLayerCutEdgeEquiv sequence piece edge) =
      ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer piece)).incidence.edgeForm edge := by
  by_cases empty : ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.edgeForm edge = .emptyEnd
  · rw [equation588CandidateLayerCutEdgeEquiv_empty sequence piece ⟨edge, empty⟩]
    exact (equation588CandidateLayerCutEmptyEdgeEquiv sequence piece ⟨edge, empty⟩).2.trans
      empty.symm
  · obtain ⟨port, rfl⟩ := (RawIncidence.edge_ne_emptyEnd_iff_exists_port _
      ((equation588CandidateMoleculeData sequence).layerCutMoleculeData_wellFormed
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer piece)).linePathWellFormed edge).mp empty
    obtain ⟨sourcePort, rfl⟩ :=
      (equation588CandidateLayerCutPortEquiv sequence piece).symm.surjective port
    rw [equation588CandidateLayerCutEdgeEquiv_portEdge, Equiv.apply_symm_apply]
    exact (equation588CandidateLayerCut_portEdge_form_of_consumedFree
      sequence piece hfree sourcePort).symm

end

end Boltzmann.HardSphere
