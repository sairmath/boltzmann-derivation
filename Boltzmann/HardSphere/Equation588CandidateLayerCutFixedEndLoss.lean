module

public import Boltzmann.HardSphere.Equation588CandidateLayerCutEdgeForms
public import Mathlib.Data.Fintype.Card

/-!
# Complete fixed-end loss at an actual candidate cut

The actual cut's complete fixed-end carrier is the surviving fixed-end
subcarrier of the selected original piece, through the SAME canonical full
edge equivalence. This pointwise statement is proved from actual port
incidences: consumed endpoints become free, surviving endpoints retain their
literal status, and empty edges cannot be fixed. No edge identity is
deduced from its owner or from an aggregate cardinality.

Only after constructing that exact carrier equivalence do we compare its
finite cardinality. A supplied genuinely consumed fixed edge makes the
comparison strict. Every possible raw incidence isomorphism preserves the
complete fixed-edge carrier by its OWN edge map, so none can then exist.
The obstruction does not require its port map to be the prescribed one.
No consumed-fixed witness is asserted to exist in this generic module.

Source: complete Definitions 3.1--3.3, printed pages 25--27; the merge
before (5.88), pages 57--58; and ordinary submolecule Definition 8.1(3),
pages 67--68. The asymmetric free/fixed cut of Definition 8.3 is not used.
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

local notation "Cut" => MoleculeData.incidence (MoleculeData.layerCutMoleculeData
  (equation588CandidateMoleculeData sequence)
  (equation588CandidateMoleculeData_wellFormed sequence)
  (equation588CandidatePieceLayer piece))
local notation "Piece" => MoleculeData.incidence (LabeledMolecule.data
  (Subtype.val (Equation587ExactRegularRepresentativeSequence.pieces sequence piece)))

/-- The full pointwise fixed-end criterion uses the canonical complete
edge map and the ACTUAL consumed-edge predicate, with no extra hypotheses. -/
theorem equation588CandidateLayerCut_fixedEnd_iff
    (edge : (Cut).Edge) :
    (Cut).edgeForm edge = .nonemptyEnd .fixed ↔
      (Piece).edgeForm (equation588CandidateLayerCutEdgeEquiv sequence piece edge) =
          .nonemptyEnd .fixed ∧
        ¬ Equation588TaggedEdgeConsumed (sequence := sequence)
          ⟨piece, equation588CandidateLayerCutEdgeEquiv sequence piece edge⟩ := by
  classical
  by_cases empty : (Cut).edgeForm edge = .emptyEnd
  · have sourceEmpty : (Piece).edgeForm
        (equation588CandidateLayerCutEdgeEquiv sequence piece edge) = .emptyEnd := by
      rw [equation588CandidateLayerCutEdgeEquiv_empty sequence piece ⟨edge, empty⟩]
      exact (equation588CandidateLayerCutEmptyEdgeEquiv sequence piece ⟨edge, empty⟩).2
    constructor
    · intro fixed
      have impossible := empty.symm.trans fixed
      cases impossible
    · rintro ⟨fixed, _⟩
      have impossible := sourceEmpty.symm.trans fixed
      cases impossible
  · obtain ⟨port, rfl⟩ := (RawIncidence.edge_ne_emptyEnd_iff_exists_port _
      ((equation588CandidateMoleculeData sequence).layerCutMoleculeData_wellFormed
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer piece)).linePathWellFormed edge).mp empty
    obtain ⟨sourcePort, rfl⟩ :=
      (equation588CandidateLayerCutPortEquiv sequence piece).symm.surjective port
    rw [equation588CandidateLayerCutEdgeEquiv_portEdge, Equiv.apply_symm_apply]
    by_cases consumed : Equation588TaggedEdgeConsumed (sequence := sequence)
        ⟨piece, (Piece).portEdge sourcePort⟩
    · rw [equation588CandidateLayerCut_portEdgeForm_free_of_consumed
        sequence piece sourcePort consumed]
      simp [consumed]
    · rw [equation588CandidateLayerCut_portEdge_form_of_survives sequence piece
        sourcePort ⟨equation588TaggedPortOccurrence_nonempty ⟨piece, sourcePort⟩, consumed⟩]
      simp [consumed]

/-- ALL actual fixed cut edges correspond to exactly the unconsumed
original fixed edges, with every literal edge identity retained. -/
def equation588CandidateLayerCutFixedEndEquiv :
    ↥(Cut).fixedEndEdges ≃
      {edge : ↥(Piece).fixedEndEdges //
        ¬ Equation588TaggedEdgeConsumed (sequence := sequence) ⟨piece, edge.1⟩} := by
  classical
  refine
    { toFun := fun edge =>
        ⟨⟨equation588CandidateLayerCutEdgeEquiv sequence piece edge.1,
          ((Piece).mem_fixedEndEdges _).mpr
            ((equation588CandidateLayerCut_fixedEnd_iff sequence piece edge.1).mp
              (((Cut).mem_fixedEndEdges _).mp edge.2)).1⟩,
          ((equation588CandidateLayerCut_fixedEnd_iff sequence piece edge.1).mp
            (((Cut).mem_fixedEndEdges _).mp edge.2)).2⟩
      invFun := fun edge =>
        ⟨(equation588CandidateLayerCutEdgeEquiv sequence piece).symm edge.1.1,
          ((Cut).mem_fixedEndEdges _).mpr
            ((equation588CandidateLayerCut_fixedEnd_iff sequence piece _).mpr ?_)⟩
      left_inv := ?_
      right_inv := ?_ }
  · simpa only [Equiv.apply_symm_apply] using
      And.intro (((Piece).mem_fixedEndEdges _).mp edge.1.2) edge.2
  · intro edge
    apply Subtype.ext
    exact (equation588CandidateLayerCutEdgeEquiv sequence piece).symm_apply_apply edge.1
  · intro edge
    apply Subtype.ext
    apply Subtype.ext
    exact (equation588CandidateLayerCutEdgeEquiv sequence piece).apply_symm_apply edge.1.1

/-- The restricted fixed-edge equivalence uses exactly the canonical full
edge map, not a new cardinality-based choice of fixed-edge names. -/
@[simp] theorem equation588CandidateLayerCutFixedEndEquiv_val
    (edge : ↥(Cut).fixedEndEdges) :
    (equation588CandidateLayerCutFixedEndEquiv sequence piece edge).1.1 =
      equation588CandidateLayerCutEdgeEquiv sequence piece edge.1 := rfl

/-- A supplied consumed fixed edge makes the COMPLETE fixed-edge cardinality
strictly decrease, after the exact carrier equivalence has been established. -/
theorem equation588CandidateLayerCut_fixedEndEdges_card_lt
    (edge : (Piece).Edge)
    (consumed : Equation588TaggedEdgeConsumed (sequence := sequence) ⟨piece, edge⟩)
    (fixed : (Piece).edgeForm edge = .nonemptyEnd .fixed) :
    (Cut).fixedEndEdges.card < (Piece).fixedEndEdges.card := by
  classical
  let missing : ↥(Piece).fixedEndEdges := ⟨edge, ((Piece).mem_fixedEndEdges _).mpr fixed⟩
  have loss : Fintype.card
      {edge : ↥(Piece).fixedEndEdges //
        ¬ Equation588TaggedEdgeConsumed (sequence := sequence) ⟨piece, edge.1⟩} <
      Fintype.card ↥(Piece).fixedEndEdges :=
    Fintype.card_subtype_lt (x := missing) (fun notConsumed => notConsumed consumed)
  have comparison :=
    (Fintype.card_congr (equation588CandidateLayerCutFixedEndEquiv sequence piece)).trans_lt loss
  simpa only [Fintype.card_coe] using comparison

private def fixedEndEquivOfRawIso {source target : RawIncidence}
    (iso : RawIncidenceIso source target) :
    ↥source.fixedEndEdges ≃ ↥target.fixedEndEdges where
  toFun edge := ⟨iso.edgeEquiv edge.1, by
    rw [target.mem_fixedEndEdges, iso.edgeForm_map]
    exact (source.mem_fixedEndEdges _).mp edge.2⟩
  invFun edge := ⟨iso.edgeEquiv.symm edge.1, by
    rw [source.mem_fixedEndEdges, ← iso.edgeForm_map, Equiv.apply_symm_apply]
    exact (target.mem_fixedEndEdges _).mp edge.2⟩
  left_inv edge := Subtype.ext (iso.edgeEquiv.symm_apply_apply edge.1)
  right_inv edge := Subtype.ext (iso.edgeEquiv.apply_symm_apply edge.1)

/-- A genuinely consumed fixed endpoint excludes EVERY raw incidence
isomorphism, regardless of its atom, edge, port, line or link maps. The
witness remains an explicit input; no source sequence is asserted here. -/
theorem equation588CandidateLayerCut_no_rawIso_of_fixed_consumed
    (edge : (Piece).Edge)
    (consumed : Equation588TaggedEdgeConsumed (sequence := sequence) ⟨piece, edge⟩)
    (fixed : (Piece).edgeForm edge = .nonemptyEnd .fixed) :
    ¬ Nonempty (RawIncidenceIso Cut Piece) := by
  rintro ⟨iso⟩
  have same : (Cut).fixedEndEdges.card = (Piece).fixedEndEdges.card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr (fixedEndEquivOfRawIso iso)
  have loss := equation588CandidateLayerCut_fixedEndEdges_card_lt
    sequence piece edge consumed fixed
  exact (Nat.ne_of_lt loss) same

end

end Boltzmann.HardSphere
