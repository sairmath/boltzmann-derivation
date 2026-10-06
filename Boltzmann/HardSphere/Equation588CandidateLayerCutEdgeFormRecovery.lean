module

public import Boltzmann.HardSphere.Equation588CandidateLayerCutIsoCriterion

/-!
# Exact all-edge form loss and retained fixed-boundary marks

Source: complete Definitions 3.1--3.3, printed pages 25--27; the merge and
operator discussion surrounding (5.87)--(5.94), pages 57--59; and the ordinary
submolecule rule in Definition 8.1(3), pages 67--68 of the locked paper.

The canonical complete edge equivalence from the ACTUAL candidate cut to
one source piece identifies every cut form: a consumed source endpoint
becomes free, and every other source form is retained. The zero-port empty
branch is handled explicitly, rather than inferred from an owner or count.

On this existing cut carrier, a finite mark set records exactly those edges
whose corresponding source endpoints were both consumed and fixed. These
marks are proved to be free cut ends. Restoring the fixed form at precisely
these marks recovers every source edge form through the same edge map.

No source or cut molecule is modified here, and no extra qualification,
inherited-label kernel, fullness or consumed-free premise is imposed. This
is an exact local data-recovery statement, not a decorated quotient
correspondence, the asymmetric Definition-8.3 cut, a physical-support claim,
or a weighted equation-(5.88) identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
variable (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
variable (piece : PositiveCumulantLayerIndex ell.1)

local notation "Cut" => MoleculeData.incidence (MoleculeData.layerCutMoleculeData
  (equation588CandidateMoleculeData sequence)
  (equation588CandidateMoleculeData_wellFormed sequence)
  (equation588CandidatePieceLayer piece))
local notation "Piece" => MoleculeData.incidence (LabeledMolecule.data
  (Subtype.val (Equation587ExactRegularRepresentativeSequence.pieces sequence piece)))

/-- Every actual cut edge has exactly its source form, except that consumed
endpoints become free. No condition on their original status is assumed. -/
theorem equation588CandidateLayerCut_edgeForm_normalForm
    (edge : (Cut).Edge) :
    (Cut).edgeForm edge =
      if Equation588TaggedEdgeConsumed (sequence := sequence)
          ⟨piece, equation588CandidateLayerCutEdgeEquiv sequence piece edge⟩ then
        .nonemptyEnd .free
      else
        (Piece).edgeForm (equation588CandidateLayerCutEdgeEquiv sequence piece edge) := by
  by_cases empty : (Cut).edgeForm edge = .emptyEnd
  · have sourceEmpty : (Piece).edgeForm
        (equation588CandidateLayerCutEdgeEquiv sequence piece edge) = .emptyEnd := by
      rw [equation588CandidateLayerCutEdgeEquiv_empty sequence piece ⟨edge, empty⟩]
      exact (equation588CandidateLayerCutEmptyEdgeEquiv sequence piece ⟨edge, empty⟩).2
    have notConsumed : ¬ Equation588TaggedEdgeConsumed (sequence := sequence)
        ⟨piece, equation588CandidateLayerCutEdgeEquiv sequence piece edge⟩ := by
      intro consumed
      obtain ⟨status, form⟩ := equation588TaggedEdgeConsumed_nonemptyEnd sequence
        ⟨piece, equation588CandidateLayerCutEdgeEquiv sequence piece edge⟩ consumed
      change (Piece).edgeForm
        (equation588CandidateLayerCutEdgeEquiv sequence piece edge) =
          .nonemptyEnd status at form
      rw [sourceEmpty] at form
      cases form
    rw [ite_eq_right notConsumed, empty, sourceEmpty]
  · obtain ⟨port, rfl⟩ := (RawIncidence.edge_ne_emptyEnd_iff_exists_port _
      ((equation588CandidateMoleculeData sequence).layerCutMoleculeData_wellFormed
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer piece)).linePathWellFormed edge).mp empty
    obtain ⟨sourcePort, rfl⟩ :=
      (equation588CandidateLayerCutPortEquiv sequence piece).symm.surjective port
    rw [equation588CandidateLayerCutEdgeEquiv_portEdge, Equiv.apply_symm_apply]
    by_cases consumed : Equation588TaggedEdgeConsumed (sequence := sequence)
        ⟨piece, (Piece).portEdge sourcePort⟩
    · rw [ite_eq_left consumed]
      exact equation588CandidateLayerCut_portEdgeForm_free_of_consumed
        sequence piece sourcePort consumed
    · rw [ite_eq_right consumed]
      exact equation588CandidateLayerCut_portEdge_form_of_survives sequence piece
        sourcePort ⟨equation588TaggedPortOccurrence_nonempty ⟨piece, sourcePort⟩, consumed⟩

/-- The retained decoration on the actual cut carrier: exactly those
canonical corresponding source ends that were consumed AND fixed. -/
def equation588CandidateLayerCutConsumedFixedMarks : Finset (Cut).Edge :=
  Finset.univ.filter fun edge =>
    Equation588TaggedEdgeConsumed (sequence := sequence)
        ⟨piece, equation588CandidateLayerCutEdgeEquiv sequence piece edge⟩ ∧
      (Piece).edgeForm (equation588CandidateLayerCutEdgeEquiv sequence piece edge) =
        .nonemptyEnd .fixed

/-- Membership retains both the literal consumed-edge witness and its
source fixed-end form; neither is inferred from a cardinality. -/
theorem equation588CandidateLayerCut_mem_consumedFixedMarks_iff
    (edge : (Cut).Edge) :
    edge ∈ equation588CandidateLayerCutConsumedFixedMarks sequence piece ↔
      Equation588TaggedEdgeConsumed (sequence := sequence)
          ⟨piece, equation588CandidateLayerCutEdgeEquiv sequence piece edge⟩ ∧
        (Piece).edgeForm (equation588CandidateLayerCutEdgeEquiv sequence piece edge) =
          .nonemptyEnd .fixed := by
  simp only [equation588CandidateLayerCutConsumedFixedMarks, Finset.mem_filter,
    Finset.mem_univ, true_and]

/-- Every marked edge really is a free nonempty end of the unchanged cut. -/
theorem equation588CandidateLayerCut_consumedFixedMark_free
    (edge : (Cut).Edge)
    (marked : edge ∈ equation588CandidateLayerCutConsumedFixedMarks sequence piece) :
    (Cut).edgeForm edge = .nonemptyEnd .free := by
  rw [equation588CandidateLayerCut_edgeForm_normalForm sequence piece edge,
    ite_eq_left ((equation588CandidateLayerCut_mem_consumedFixedMarks_iff
      sequence piece edge).mp marked).1]

/-- The complete retained mark set lies in the actual free-nonempty-end
carrier; bonds, inherited fixed ends and zero-port empty ends are unmarked. -/
theorem equation588CandidateLayerCut_consumedFixedMarks_subset_freeNonemptyEndEdges :
    equation588CandidateLayerCutConsumedFixedMarks sequence piece ⊆
      (Cut).freeNonemptyEndEdges := by
  intro edge marked
  exact ((Cut).mem_freeNonemptyEndEdges edge).mpr
    (equation588CandidateLayerCut_consumedFixedMark_free sequence piece edge marked)

/-- The cut forms plus precisely the consumed-fixed marks recover ALL
source forms through the original complete edge map. This changes no data. -/
theorem equation588CandidateLayerCut_sourceEdgeForm_recovery
    (edge : (Cut).Edge) :
    (Piece).edgeForm (equation588CandidateLayerCutEdgeEquiv sequence piece edge) =
      if edge ∈ equation588CandidateLayerCutConsumedFixedMarks sequence piece then
        .nonemptyEnd .fixed
      else
        (Cut).edgeForm edge := by
  by_cases marked : edge ∈ equation588CandidateLayerCutConsumedFixedMarks sequence piece
  · rw [ite_eq_left marked]
    exact ((equation588CandidateLayerCut_mem_consumedFixedMarks_iff
      sequence piece edge).mp marked).2
  · rw [ite_eq_right marked]
    by_cases consumed : Equation588TaggedEdgeConsumed (sequence := sequence)
        ⟨piece, equation588CandidateLayerCutEdgeEquiv sequence piece edge⟩
    · obtain ⟨status, form⟩ := equation588TaggedEdgeConsumed_nonemptyEnd sequence
        ⟨piece, equation588CandidateLayerCutEdgeEquiv sequence piece edge⟩ consumed
      change (Piece).edgeForm
        (equation588CandidateLayerCutEdgeEquiv sequence piece edge) =
          .nonemptyEnd status at form
      cases status with
      | free =>
          rw [equation588CandidateLayerCut_edgeForm_normalForm sequence piece edge,
            ite_eq_left consumed, form]
      | fixed =>
          exact False.elim (marked
            ((equation588CandidateLayerCut_mem_consumedFixedMarks_iff
              sequence piece edge).mpr ⟨consumed, form⟩))
    · rw [equation588CandidateLayerCut_edgeForm_normalForm sequence piece edge,
        ite_eq_right consumed]

end

end Boltzmann.HardSphere
