module

public import Boltzmann.HardSphere.Equation588PiecewiseTaggedCarriers
public import Boltzmann.HardSphere.Equation588PiecewiseCompression
public import Boltzmann.HardSphere.Equation588PiecewiseRawLineEquiv

/-!
# Complete edge-slot transport under compatible piecewise isomorphisms

The actual compression-run equivalence transports both boundary roles and
their literal endpoint edges. The unique port on each nonempty endpoint
then identifies the selected boundary port, without assuming that arbitrary
choices commute. Consumed edges, surviving edges, and all-empty quotient
lines are transported in both directions. Every branch of the full edge-slot
carrier is retained and both independent slot/Identity bridges are crossed.

Source: Definition 3.1, printed pages 25--26, and the complete end merge
before (5.88), with Figure 11, printed pages 57--58, of the locked v3 paper.
Only actual piece isomorphisms and the exact forward interface compatibility
are used; no label law, kernel, forest, or global candidate isomorphism is
assumed. No carrier or incident port is recovered from an aggregate count.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
variable (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
variable (pieceIso : ∀ k : PositiveCumulantLayerIndex ell.1,
  MoleculeDataIso (source.pieces k).1.data (target.pieces k).1.data)
variable (hcompatible : Equation588PiecewiseInterfaceCompatible source target pieceIso)

include hcompatible

/-- Both boundary roles commute on their actual tagged endpoint edges. -/
theorem equation588GlobalCompressionBoundaryEdgeByRoleOfPieceIso
    (bond : Equation588GlobalCompressionBond source)
    (role : Equation588MatchedEndRoleTag) :
    equation588TaggedEdgeEquivOfPieceIso source target pieceIso
        (equation588GlobalCompressionBoundaryEdgeByRole bond role) =
      equation588GlobalCompressionBoundaryEdgeByRole
        (equation588GlobalCompressionBondEquivOfPieceIso
          source target pieceIso hcompatible bond) role := by
  cases role with
  | leftTop =>
      change equation588TaggedEdgeEquivOfPieceIso source target pieceIso
          (equation588PushoutLineOccurrenceTopEdge
            (equation588GlobalCompressionBondRun bond).lower) =
        equation588PushoutLineOccurrenceTopEdge
          (equation588GlobalCompressionBondRun
            (equation588GlobalCompressionBondEquivOfPieceIso
              source target pieceIso hcompatible bond)).lower
      rw [equation588GlobalCompressionBondEquivOfPieceIso_run,
        equation588CompressionRunEquivOfPieceIso_lower]
      exact (equation588OccurrenceEquivOfPieceIso_topEdge
        source target pieceIso hcompatible bond.1
        (equation588GlobalCompressionBondRun bond).lower).symm
  | rightBottom =>
      change equation588TaggedEdgeEquivOfPieceIso source target pieceIso
          (equation588PushoutLineOccurrenceBottomEdge
            (equation588GlobalCompressionBondRun bond).upper) =
        equation588PushoutLineOccurrenceBottomEdge
          (equation588GlobalCompressionBondRun
            (equation588GlobalCompressionBondEquivOfPieceIso
              source target pieceIso hcompatible bond)).upper
      rw [equation588GlobalCompressionBondEquivOfPieceIso_run,
        equation588CompressionRunEquivOfPieceIso_upper]
      exact (equation588OccurrenceEquivOfPieceIso_bottomEdge
        source target pieceIso hcompatible bond.1
        (equation588GlobalCompressionBondRun bond).upper).symm

/-- The complete unique-endpoint-port theorem transports the selected
boundary port; no chosen-port naturality is postulated. -/
theorem equation588GlobalCompressionBoundaryPortOfPieceIso
    (bond : Equation588GlobalCompressionBond source)
    (role : Equation588MatchedEndRoleTag) :
    equation588TaggedPortEquivOfPieceIso source target pieceIso
        (equation588GlobalCompressionBoundaryPort (bond, role)) =
      equation588GlobalCompressionBoundaryPort
        (equation588GlobalCompressionBondEquivOfPieceIso
          source target pieceIso hcompatible bond, role) := by
  apply equation588TaggedPort_eq_globalCompressionBoundaryPort_of_edge_eq
  rw [equation588TaggedPortEquivOfPieceIso_edge,
    equation588GlobalCompressionBoundaryPort_edge,
    equation588GlobalCompressionBoundaryEdgeByRoleOfPieceIso]

theorem equation588TaggedEdge_consumed_iff_of_pieceIso
    (edge : Equation588TaggedEdge source) :
    Equation588TaggedEdgeConsumed
        (equation588TaggedEdgeEquivOfPieceIso source target pieceIso edge) ↔
      Equation588TaggedEdgeConsumed edge := by
  constructor
  · rintro ⟨bond, role, naming⟩
    obtain ⟨sourceBond, rfl⟩ :=
      (equation588GlobalCompressionBondEquivOfPieceIso
        source target pieceIso hcompatible).surjective bond
    refine ⟨sourceBond, role, ?_⟩
    apply (equation588TaggedEdgeEquivOfPieceIso source target pieceIso).injective
    rw [equation588GlobalCompressionBoundaryEdgeByRoleOfPieceIso]
    exact naming
  · rintro ⟨bond, role, rfl⟩
    exact ⟨equation588GlobalCompressionBondEquivOfPieceIso
      source target pieceIso hcompatible bond, role,
      (equation588GlobalCompressionBoundaryEdgeByRoleOfPieceIso
        source target pieceIso hcompatible bond role).symm⟩

theorem equation588TaggedEdge_survives_iff_of_pieceIso
    (edge : Equation588TaggedEdge source) :
    Equation588TaggedEdgeSurvives
        (equation588TaggedEdgeEquivOfPieceIso source target pieceIso edge) ↔
      Equation588TaggedEdgeSurvives edge := by
  have emptyIff : Equation588PushoutLineOccurrenceIsEmpty
      (equation588TaggedEdgeOccurrence target
        (equation588TaggedEdgeEquivOfPieceIso source target pieceIso edge)) ↔
      Equation588PushoutLineOccurrenceIsEmpty
        (equation588TaggedEdgeOccurrence source edge) := by
    change (target.pieces edge.1).1.data.incidence.edgeForm
        (((target.pieces edge.1).1.wellFormed.lineEndWellFormed.bottomEndOf
          ((target.pieces edge.1).1.data.incidence.lineOfEdge
            ((pieceIso edge.1).incidenceIso.edgeEquiv edge.2))).1) = .emptyEnd ↔
      (source.pieces edge.1).1.data.incidence.edgeForm
        (((source.pieces edge.1).1.wellFormed.lineEndWellFormed.bottomEndOf
          ((source.pieces edge.1).1.data.incidence.lineOfEdge edge.2)).1) = .emptyEnd
    rw [(pieceIso edge.1).incidenceIso.lineOfEdge_map]
    have bottomMap := congrArg Subtype.val
      ((pieceIso edge.1).incidenceIso.bottomEndOf_map
        (source.pieces edge.1).1.wellFormed.lineEndWellFormed
        ((source.pieces edge.1).1.data.incidence.lineOfEdge edge.2))
    rw [bottomMap]
    change (target.pieces edge.1).1.data.incidence.edgeForm
        ((pieceIso edge.1).incidenceIso.edgeEquiv _) = .emptyEnd ↔ _
    rw [(pieceIso edge.1).incidenceIso.edgeForm_map]
  change (¬ Equation588PushoutLineOccurrenceIsEmpty
      (equation588TaggedEdgeOccurrence target
        (equation588TaggedEdgeEquivOfPieceIso source target pieceIso edge))) ∧
      (¬ Equation588TaggedEdgeConsumed
        (equation588TaggedEdgeEquivOfPieceIso source target pieceIso edge)) ↔
    (¬ Equation588PushoutLineOccurrenceIsEmpty
      (equation588TaggedEdgeOccurrence source edge)) ∧
      (¬ Equation588TaggedEdgeConsumed edge)
  rw [emptyIff, equation588TaggedEdge_consumed_iff_of_pieceIso
    source target pieceIso hcompatible]

def equation588SurvivingTaggedEdgeEquivOfPieceIso :
    Equation588SurvivingTaggedEdge source ≃ Equation588SurvivingTaggedEdge target :=
  Equiv.subtypeEquiv (equation588TaggedEdgeEquivOfPieceIso source target pieceIso)
    (fun edge => (equation588TaggedEdge_survives_iff_of_pieceIso
      source target pieceIso hcompatible edge).symm)

theorem equation588PushoutLine_allEmpty_iff_of_pieceIso
    (owner : Equation588PushoutLine source) :
    Equation588PushoutLineAllOccurrencesEmpty target
        (equation588PushoutLineEquivOfPieceIso source target pieceIso hcompatible owner) ↔
      Equation588PushoutLineAllOccurrencesEmpty source owner := by
  constructor
  · intro hall occurrence
    exact (equation588OccurrenceEquivOfPieceIso_empty_iff
      source target pieceIso hcompatible owner occurrence).mp
      (hall (equation588OccurrenceEquivOfPieceIso
        source target pieceIso hcompatible owner occurrence))
  · intro hall occurrence
    have empty := (equation588OccurrenceEquivOfPieceIso_empty_iff
      source target pieceIso hcompatible owner
      ((equation588OccurrenceEquivOfPieceIso
        source target pieceIso hcompatible owner).symm occurrence)).mpr
      (hall ((equation588OccurrenceEquivOfPieceIso
        source target pieceIso hcompatible owner).symm occurrence))
    simpa only [Equiv.apply_symm_apply] using empty

def equation588AllEmptyPushoutLineEquivOfPieceIso :
    Equation588AllEmptyPushoutLine source ≃ Equation588AllEmptyPushoutLine target :=
  Equiv.subtypeEquiv
    (equation588PushoutLineEquivOfPieceIso source target pieceIso hcompatible)
    (fun owner => (equation588PushoutLine_allEmpty_iff_of_pieceIso
      source target pieceIso hcompatible owner).symm)

/-- The complete three-way edge-slot carrier is mapped branch by branch. -/
def equation588GlobalEdgeSlotEquivOfPieceIso :
    Equation588GlobalEdgeSlot source ≃ Equation588GlobalEdgeSlot target :=
  Equiv.sumCongr (equation588SurvivingTaggedEdgeEquivOfPieceIso
    source target pieceIso hcompatible)
    (Equiv.sumCongr (equation588GlobalCompressionBondEquivOfPieceIso
      source target pieceIso hcompatible)
      (equation588AllEmptyPushoutLineEquivOfPieceIso
        source target pieceIso hcompatible))

theorem equation588GlobalEdgeSlotEquivOfPieceIso_form
    (edge : Equation588GlobalEdgeSlot source) :
    equation588GlobalEdgeSlotForm target
        (equation588GlobalEdgeSlotEquivOfPieceIso
          source target pieceIso hcompatible edge) =
      equation588GlobalEdgeSlotForm source edge := by
  rcases edge with original | (bond | empty)
  · exact equation588TaggedEdgeEquivOfPieceIso_form
      source target pieceIso original.1
  · rfl
  · rfl

theorem equation588GlobalEdgeSlotEquivOfPieceIso_owner
    (edge : Equation588GlobalEdgeSlot source) :
    equation588GlobalEdgeSlotOwner target
        (equation588GlobalEdgeSlotEquivOfPieceIso
          source target pieceIso hcompatible edge) =
      equation588PushoutLineEquivOfPieceIso source target pieceIso hcompatible
        (equation588GlobalEdgeSlotOwner source edge) := by
  rcases edge with original | (bond | empty)
  · change equation588PushoutLineMk target
      (equation588TaggedEdgeOwner target
        (equation588TaggedEdgeEquivOfPieceIso source target pieceIso original.1)) = _
    rw [equation588TaggedEdgeEquivOfPieceIso_owner]
    exact (equation588PushoutLineEquivOfPieceIso_mk
      source target pieceIso hcompatible _).symm
  · rfl
  · rfl

/-- Cross both independently chosen edge-slot/Identity bridges explicitly. -/
def equation588CandidateRawEdgeEquivOfPieceIso :
    (equation588CandidateRawIncidence source).Edge ≃
      (equation588CandidateRawIncidence target).Edge :=
  (equation588GlobalEdgeSlotEquivIdentity source).symm.trans
    ((equation588GlobalEdgeSlotEquivOfPieceIso
      source target pieceIso hcompatible).trans
      (equation588GlobalEdgeSlotEquivIdentity target))

@[simp] theorem equation588CandidateRawEdgeEquivOfPieceIso_identity
    (edge : Equation588GlobalEdgeSlot source) :
    equation588CandidateRawEdgeEquivOfPieceIso source target pieceIso hcompatible
        (equation588GlobalEdgeSlotEquivIdentity source edge) =
      equation588GlobalEdgeSlotEquivIdentity target
        (equation588GlobalEdgeSlotEquivOfPieceIso
          source target pieceIso hcompatible edge) := by
  change equation588GlobalEdgeSlotEquivIdentity target
    (equation588GlobalEdgeSlotEquivOfPieceIso source target pieceIso hcompatible
      ((equation588GlobalEdgeSlotEquivIdentity source).symm
        (equation588GlobalEdgeSlotEquivIdentity source edge))) = _
  rw [Equiv.symm_apply_apply]

theorem equation588CandidateRawEdgeEquivOfPieceIso_edgeForm
    (edge : (equation588CandidateRawIncidence source).Edge) :
    (equation588CandidateRawIncidence target).edgeForm
        (equation588CandidateRawEdgeEquivOfPieceIso
          source target pieceIso hcompatible edge) =
      (equation588CandidateRawIncidence source).edgeForm edge := by
  obtain ⟨slot, rfl⟩ := (equation588GlobalEdgeSlotEquivIdentity source).surjective edge
  rw [equation588CandidateRawEdgeEquivOfPieceIso_identity,
    equation588CandidateRawIncidence_edgeForm_naming,
    equation588CandidateRawIncidence_edgeForm_naming]
  exact equation588GlobalEdgeSlotEquivOfPieceIso_form
    source target pieceIso hcompatible slot

theorem equation588CandidateRawEdgeEquivOfPieceIso_lineOfEdge
    (edge : (equation588CandidateRawIncidence source).Edge) :
    (equation588CandidateRawIncidence target).lineOfEdge
        (equation588CandidateRawEdgeEquivOfPieceIso
          source target pieceIso hcompatible edge) =
      equation588CandidateRawLineEquivOfPieceIso source target pieceIso hcompatible
        ((equation588CandidateRawIncidence source).lineOfEdge edge) := by
  obtain ⟨slot, rfl⟩ := (equation588GlobalEdgeSlotEquivIdentity source).surjective edge
  rw [equation588CandidateRawEdgeEquivOfPieceIso_identity,
    equation588CandidateRawIncidence_lineOfEdge_naming,
    equation588CandidateRawIncidence_lineOfEdge_naming,
    equation588CandidateRawLineEquivOfPieceIso_identity,
    equation588GlobalEdgeSlotEquivOfPieceIso_owner]

end

end Boltzmann.HardSphere
