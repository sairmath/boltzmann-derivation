module

public import Boltzmann.HardSphere.Equation588CandidateLayerCutIsomorphism

/-!
# Sharp domain of the prescribed-port candidate-cut recovery map

For an arbitrary representative sequence and selected piece, the literal
condition that every consumed source edge is free is necessary AND sufficient
for an actual raw isomorphism with the prescribed complete port equivalence.
It is also equivalent to preservation of every form by the proved canonical
complete edge equivalence. Necessity uses the actual free cut boundary;
sufficiency uses the independently constructed complete isomorphism.

Source: Definitions 3.1--3.3, pages 25--27; Definition 5.7(3), pages 40--42;
the merge (5.87)--(5.88), pages 57--58; ordinary Definition 8.1(3), pages 67--68.
These equivalences concern the PRESCRIBED port or edge map. They neither
exclude all alternative isomorphisms nor assert the extra condition or any
qualified fixed-end example exists. No label kernel or quotient descent is
silently supplied, and no equation-(5.88) sum identity follows here.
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

/-- EXACT existence criterion for raw recovery with this prescribed Port E;
this is not a criterion for arbitrary possible raw isomorphisms. -/
theorem equation588CandidateLayerCut_consumedFree_iff_nonempty_prescribedPortRawIso :
    (∀ edge : (sequence.pieces piece).1.data.incidence.Edge,
      Equation588TaggedEdgeConsumed (sequence := sequence) ⟨piece, edge⟩ →
        (sequence.pieces piece).1.data.incidence.edgeForm edge = .nonemptyEnd .free) ↔
      Nonempty {iso : RawIncidenceIso
        ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
          (equation588CandidateMoleculeData_wellFormed sequence)
          (equation588CandidatePieceLayer piece)).incidence
        (sequence.pieces piece).1.data.incidence //
          iso.portEquiv = equation588CandidateLayerCutPortEquiv sequence piece} := by
  constructor
  · intro free
    exact ⟨⟨equation588CandidateLayerCutRawIncidenceIsoOfConsumedFree
      sequence piece free, rfl⟩⟩
  · rintro ⟨⟨iso, prescribed⟩⟩
    apply equation588CandidateLayerCut_consumed_free_of_portEdgeForm_square sequence piece
    intro port
    rw [← prescribed, iso.portEdge_map, iso.edgeForm_map]

/-- EXACT criterion for the proved canonical Edge E to preserve every form,
including free/fixed status. The source condition is not a form-square premise. -/
theorem equation588CandidateLayerCut_consumedFree_iff_canonicalEdgeForm :
    (∀ edge : (sequence.pieces piece).1.data.incidence.Edge,
      Equation588TaggedEdgeConsumed (sequence := sequence) ⟨piece, edge⟩ →
        (sequence.pieces piece).1.data.incidence.edgeForm edge = .nonemptyEnd .free) ↔
      ∀ edge : ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer piece)).incidence.Edge,
        (sequence.pieces piece).1.data.incidence.edgeForm
            (equation588CandidateLayerCutEdgeEquiv sequence piece edge) =
          ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
            (equation588CandidateMoleculeData_wellFormed sequence)
            (equation588CandidatePieceLayer piece)).incidence.edgeForm edge := by
  constructor
  · exact equation588CandidateLayerCutEdgeEquiv_form_of_consumedFree sequence piece
  · intro formSquare
    apply equation588CandidateLayerCut_consumed_free_of_portEdgeForm_square sequence piece
    intro port
    rw [← equation588CandidateLayerCutEdgeEquiv_portEdge sequence piece port]
    exact formSquare _

end

end Boltzmann.HardSphere
