import Boltzmann.HardSphere.Equation588OrderedRawTraversalFoldEndpoints
import Boltzmann.HardSphere.Equation588OrderedRawTraversalFoldEdgeSet
import Boltzmann.HardSphere.Equation588OrderedAdjacentCompressionBondEquiv

/-!
# Equation (5.88): exact edge set of the complete ordered raw traversal

This module proves the missing reverse edge-fiber coverage for a pushout line
with a nonempty occurrence.  A raw owner-fiber edge is decoded pointwise
through the explicit source-or-bond equivalence.

In the surviving-source branch, the tagged source edge is transported through
the occurrence/index equivalence to its attached nonempty index.  Exact source
traversal coverage and the pointwise `Forall₂` representation certificate then
place its encoded raw edge in the fixed chosen source segment.  In the
compression-bond branch, the global ordered-adjacent-pair equivalence is
inverted, its owner is preserved explicitly, and the bond is identified with
the selected lower segment's top bridge.  Both branches then enter the
complete fold through its exact chosen-segment edge membership theorem.

Combining this reverse inclusion with the established forward owner-fiber
inclusion gives the exact finset equality for the complete fold.  No list
length, finset cardinality, or aggregate identity is used to infer a pointwise
fact.  This module does not package `FormsOrientedLinePath`,
`LinePathWellFormed`, layer or molecule data, or equation (5.88).
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
variable
  (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
variable (owner : Equation588PushoutLine sequence)

theorem equation588NonemptyOccurrenceIndex_mem_orderedAttached
    (index : Equation588NonemptyOccurrenceIndex sequence owner) :
    index ∈
      equation588OrderedNonemptyOccurrenceIndicesAttached sequence owner := by
  have baseMember : index.1 ∈
      equation588OrderedNonemptyOccurrenceIndices sequence owner :=
    (equation588OrderedNonemptyOccurrenceIndices_mem_iff
      sequence owner index.1).mpr index.2
  rw [← equation588OrderedNonemptyOccurrenceIndicesAttached_map_val
    sequence owner] at baseMember
  rcases List.mem_map.mp baseMember with
    ⟨other, otherMember, valueEqual⟩
  have otherEqual : other = index := Subtype.ext valueEqual
  simpa [otherEqual] using otherMember

@[simp] theorem equation588OwnerSourceOrBondRawEdge_source
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner)
    (source : Equation588OwnerSurvivingSourceSlotFiber owner) :
    equation588OwnerSourceOrBondRawEdge hasNonempty (Sum.inl source) =
      equation588GlobalEdgeSlotEquivIdentity sequence
        (Sum.inl source.1) := by
  rfl

@[simp] theorem equation588OwnerSourceOrBondRawEdge_bond
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner)
    (bond : Equation588OwnerCompressionBondSlotFiber owner) :
    equation588OwnerSourceOrBondRawEdge hasNonempty (Sum.inr bond) =
      equation588CandidateRawCompressionBondEdge bond.1 := by
  rfl

theorem equation588SurvivingSourceRawEdge_mem_chosenSegment
    (source : Equation588OwnerSurvivingSourceSlotFiber owner) :
    ∃ index : Equation588NonemptyOccurrenceIndex sequence owner,
      index ∈
          equation588OrderedNonemptyOccurrenceIndicesAttached sequence owner ∧
        equation588GlobalEdgeSlotEquivIdentity sequence (Sum.inl source.1) ∈
          (equation588ChosenSourceSegmentRawWalk
            sequence owner index).edges := by
  let occurrence : Equation588PushoutLineOccurrence sequence owner :=
    ⟨equation588TaggedEdgeOwner sequence source.1.1, source.2⟩
  have occurrenceNonempty :
      ¬ Equation588PushoutLineOccurrenceIsEmpty occurrence := by
    intro occurrenceEmpty
    apply source.1.2.1
    unfold Equation588PushoutLineOccurrenceIsEmpty at occurrenceEmpty ⊢
    rw [equation588OccurrenceBottomEdge_eq_of_line_eq
      (equation588TaggedEdgeOccurrence sequence source.1.1) occurrence rfl]
    exact occurrenceEmpty
  let index : Equation588NonemptyOccurrenceIndex sequence owner :=
    ⟨equation588PushoutLineOccurrenceEquivIndex sequence owner occurrence,
      by
        unfold Equation588PushoutLineOccurrenceIndexIsNonempty
        simpa [occurrence] using occurrenceNonempty⟩
  refine ⟨index, equation588NonemptyOccurrenceIndex_mem_orderedAttached
    sequence _ index, ?_⟩
  let data := equation588ChosenSourceSegmentData sequence _ index
  have recoveredOccurrence :
      Equation588OccurrenceOfNonemptyIndex sequence owner index = occurrence := by
    exact (equation588PushoutLineOccurrenceEquivIndex
      sequence owner).symm_apply_apply occurrence
  have pieceEqual :
      (Equation588OccurrenceOfNonemptyIndex sequence owner index).1.1 =
        source.1.1.1 := by
    exact congrArg (fun found => found.1.1) recoveredOccurrence
  have edgeTypeEqual :
      (sequence.pieces source.1.1.1).1.data.incidence.Edge =
        (sequence.pieces
          (Equation588OccurrenceOfNonemptyIndex
            sequence owner index).1.1).1.data.incidence.Edge := by
    rw [pieceEqual]
  let localEdge :
      (sequence.pieces
        (Equation588OccurrenceOfNonemptyIndex
          sequence owner index).1.1).1.data.incidence.Edge :=
    cast edgeTypeEqual source.1.1.2
  have localTaggedEdgeEqual :
      (⟨(Equation588OccurrenceOfNonemptyIndex
          sequence owner index).1.1, localEdge⟩ :
        Equation588TaggedEdge sequence) = source.1.1 := by
    apply Sigma.ext
    · exact pieceEqual
    · exact cast_heq edgeTypeEqual source.1.1.2
  have localMember : localEdge ∈
      (sequence.pieces
        (Equation588OccurrenceOfNonemptyIndex sequence owner index).1.1).1.data.incidence.edgesOfLine
        (Equation588OccurrenceOfNonemptyIndex sequence owner index).1.2 := by
    have taggedOwnerEqual :
        equation588TaggedEdgeOwner sequence
            (⟨(Equation588OccurrenceOfNonemptyIndex
              sequence owner index).1.1, localEdge⟩ :
              Equation588TaggedEdge sequence) =
          (Equation588OccurrenceOfNonemptyIndex sequence owner index).1 := by
      calc
        equation588TaggedEdgeOwner sequence
            (⟨(Equation588OccurrenceOfNonemptyIndex
              sequence owner index).1.1, localEdge⟩ :
              Equation588TaggedEdge sequence) =
            equation588TaggedEdgeOwner sequence source.1.1 :=
          congrArg (equation588TaggedEdgeOwner sequence)
            localTaggedEdgeEqual
        _ = occurrence.1 := rfl
        _ = (Equation588OccurrenceOfNonemptyIndex
              sequence owner index).1 :=
          congrArg Subtype.val recoveredOccurrence |>.symm
    have localLineEqual :
        (sequence.pieces
          (Equation588OccurrenceOfNonemptyIndex
            sequence owner index).1.1).1.data.incidence.lineOfEdge localEdge =
          (Equation588OccurrenceOfNonemptyIndex
            sequence owner index).1.2 := by
      change (⟨(Equation588OccurrenceOfNonemptyIndex
          sequence owner index).1.1,
        (sequence.pieces
          (Equation588OccurrenceOfNonemptyIndex
            sequence owner index).1.1).1.data.incidence.lineOfEdge localEdge⟩ :
          Equation588TaggedLine sequence) =
        ⟨(Equation588OccurrenceOfNonemptyIndex
          sequence owner index).1.1,
          (Equation588OccurrenceOfNonemptyIndex
            sequence owner index).1.2⟩ at taggedOwnerEqual
      exact eq_of_heq (Sigma.mk.inj_iff.mp taggedOwnerEqual).2
    exact ((sequence.pieces
      (Equation588OccurrenceOfNonemptyIndex
        sequence owner index).1.1).1.data.incidence.mem_edgesOfLine
          (Equation588OccurrenceOfNonemptyIndex
            sequence owner index).1.2 localEdge).mpr localLineEqual
  have sourceWalkMember : localEdge ∈ data.sourceWalk.edges := by
    have sourceFinsetMember : localEdge ∈ data.sourceWalk.edges.toFinset := by
      rw [data.source_edges_exact]
      exact localMember
    simpa using sourceFinsetMember
  rcases equation588ListForall₂_left_mem_exists_right
      data.rawSegment.edges_exact sourceWalkMember with
    ⟨rawEdge, rawMember, represents⟩
  rcases represents with ⟨port, portEdge, rawEdgeEqual⟩
  have taggedEdgeEqual :
      equation588TaggedPortEdge sequence
          (⟨(Equation588OccurrenceOfNonemptyIndex
            sequence owner index).1.1, port⟩ : Equation588TaggedPort sequence) =
        source.1.1 := by
    calc
      equation588TaggedPortEdge sequence
          (⟨(Equation588OccurrenceOfNonemptyIndex
            sequence owner index).1.1, port⟩ : Equation588TaggedPort sequence) =
          ⟨(Equation588OccurrenceOfNonemptyIndex
            sequence owner index).1.1, localEdge⟩ := by
        apply Sigma.ext
        · rfl
        · exact heq_of_eq portEdge
      _ = source.1.1 := localTaggedEdgeEqual
  have portSurvives : Equation588TaggedEdgeSurvives
      (equation588TaggedPortEdge sequence
        (⟨(Equation588OccurrenceOfNonemptyIndex
          sequence owner index).1.1, port⟩ : Equation588TaggedPort sequence)) := by
    rw [taggedEdgeEqual]
    exact source.1.2
  have targetEqual : equation588CandidateRawPortTargetEdge
        (Equation588OccurrenceOfNonemptyIndex
          sequence owner index).1.1 port =
      equation588GlobalEdgeSlotEquivIdentity sequence (Sum.inl source.1) := by
    calc
      equation588CandidateRawPortTargetEdge
          (Equation588OccurrenceOfNonemptyIndex
            sequence owner index).1.1 port =
          equation588GlobalEdgeSlotEquivIdentity sequence
            (Sum.inl ⟨equation588TaggedPortEdge sequence
              (⟨(Equation588OccurrenceOfNonemptyIndex
                sequence owner index).1.1, port⟩ : Equation588TaggedPort sequence),
                portSurvives⟩) :=
        equation588CandidateRawPortTargetEdge_eq_source_of_survives
          (Equation588OccurrenceOfNonemptyIndex
            sequence owner index).1.1 port portSurvives
      _ = equation588GlobalEdgeSlotEquivIdentity sequence
            (Sum.inl source.1) := by
        apply congrArg (equation588GlobalEdgeSlotEquivIdentity sequence)
        apply congrArg Sum.inl
        apply Subtype.ext
        exact taggedEdgeEqual
  have rawEdgeTarget : rawEdge =
      equation588GlobalEdgeSlotEquivIdentity sequence (Sum.inl source.1) :=
    rawEdgeEqual.trans targetEqual
  simpa [equation588ChosenSourceSegmentRawWalk, data, index] using
    (rawEdgeTarget ▸ rawMember)

theorem equation588OrderedAdjacentCompressionBond_eq_globalOrderedPair
    (pair : Equation588OrderedAdjacentNonemptyOccurrenceIndexPair
      sequence owner)
    (before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner))
    (adjacent : equation588OrderedNonemptyOccurrenceIndices sequence owner =
      before ++ pair.1.1 :: pair.1.2 :: after) :
    equation588OrderedAdjacentCompressionBond sequence owner before after
        pair.1.1 pair.1.2 adjacent =
      equation588GlobalOrderedAdjacentPairEquivCompressionBond sequence
        ⟨owner, pair⟩ := by
  rw [equation588OrderedAdjacentCompressionBond_eq_globalEnumeration]
  apply congrArg
    (equation588GlobalNonterminalNonemptyIndexEquivCompressionBond sequence)
  apply Sigma.ext
  · rfl
  · exact heq_of_eq (Subtype.ext rfl)

@[simp] theorem equation588GlobalOrderedAdjacentPairOfBond_owner
    (bond : Equation588GlobalCompressionBond sequence) :
    ((equation588GlobalOrderedAdjacentPairEquivCompressionBond sequence).symm
      bond).1 = bond.1 := by
  rfl

theorem equation588CompressionBondRawEdge_mem_chosenSegment
    (bond : Equation588OwnerCompressionBondSlotFiber owner) :
    ∃ index : Equation588NonemptyOccurrenceIndex sequence owner,
      index ∈
          equation588OrderedNonemptyOccurrenceIndicesAttached sequence owner ∧
        equation588CandidateRawCompressionBondEdge bond.1 ∈
          (equation588ChosenSourceSegmentRawWalk
            sequence owner index).edges := by
  rcases bond with ⟨bond, ownerEqual⟩
  change ∃ index : Equation588NonemptyOccurrenceIndex sequence owner,
    index ∈
        equation588OrderedNonemptyOccurrenceIndicesAttached sequence owner ∧
      equation588CandidateRawCompressionBondEdge bond ∈
        (equation588ChosenSourceSegmentRawWalk
          sequence owner index).edges
  rw [← ownerEqual]
  let globalPair :=
    (equation588GlobalOrderedAdjacentPairEquivCompressionBond sequence).symm
      bond
  have globalPairOwner : globalPair.1 = bond.1 := by
    exact equation588GlobalOrderedAdjacentPairOfBond_owner sequence bond
  let pair : Equation588OrderedAdjacentNonemptyOccurrenceIndexPair
      sequence bond.1 := globalPair.2
  rcases pair.2 with ⟨before, after, adjacent⟩
  have spec :=
    equation588OrderedAdjacentNonemptyOccurrenceIndexPair_spec
      sequence bond.1 pair
  let lower : Equation588NonemptyOccurrenceIndex sequence bond.1 :=
    ⟨pair.1.1, spec.1⟩
  refine ⟨lower,
    equation588NonemptyOccurrenceIndex_mem_orderedAttached sequence bond.1 lower, ?_⟩
  let data := equation588ChosenSourceSegmentData sequence bond.1 lower
  have bridgeTarget :
      Equation588ChosenSourceSegmentTop sequence bond.1 lower =
        equation588CandidateRawCompressionBondEdge
          (equation588OrderedAdjacentCompressionBond sequence bond.1
            before after pair.1.1 pair.1.2 adjacent) := by
    exact equation588OrderedAdjacentLowerSegment_top_target_eq_bridge
      sequence bond.1 before after pair.1.1 pair.1.2 adjacent
        data.rawSegment
  have constructedBondEqual :
      equation588OrderedAdjacentCompressionBond sequence bond.1
          before after pair.1.1 pair.1.2 adjacent = bond := by
    calc
      equation588OrderedAdjacentCompressionBond sequence bond.1
          before after pair.1.1 pair.1.2 adjacent =
          equation588GlobalOrderedAdjacentPairEquivCompressionBond sequence
            ⟨bond.1, pair⟩ :=
        equation588OrderedAdjacentCompressionBond_eq_globalOrderedPair
          sequence bond.1 pair before after adjacent
      _ = equation588GlobalOrderedAdjacentPairEquivCompressionBond sequence
            globalPair := by
        apply congrArg
          (equation588GlobalOrderedAdjacentPairEquivCompressionBond sequence)
        apply Sigma.ext
        · exact globalPairOwner.symm
        · exact HEq.rfl
      _ = bond :=
        (equation588GlobalOrderedAdjacentPairEquivCompressionBond sequence)
          |>.apply_symm_apply bond
  have topMember : Equation588ChosenSourceSegmentTop sequence bond.1 lower ∈
      (equation588ChosenSourceSegmentRawWalk
        sequence bond.1 lower).edges := by
    exact (equation588ChosenSourceSegmentRawWalk
      sequence bond.1 lower).top_mem_edges
  have desiredEdgeEqual : equation588CandidateRawCompressionBondEdge bond =
      Equation588ChosenSourceSegmentTop sequence bond.1 lower := by
    calc
      equation588CandidateRawCompressionBondEdge bond =
          equation588CandidateRawCompressionBondEdge
            (equation588OrderedAdjacentCompressionBond sequence bond.1
              before after pair.1.1 pair.1.2 adjacent) :=
        congrArg equation588CandidateRawCompressionBondEdge
          constructedBondEqual.symm
      _ = Equation588ChosenSourceSegmentTop sequence bond.1 lower :=
        bridgeTarget.symm
  rw [desiredEdgeEqual]
  exact topMember

theorem equation588RawEdge_mem_fullFold_of_mem_chosenSegment
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner)
    (index : Equation588NonemptyOccurrenceIndex sequence owner)
    (indexMember : index ∈
      equation588OrderedNonemptyOccurrenceIndicesAttached sequence owner)
    (rawEdge : (equation588CandidateRawIncidence sequence).Edge)
    (edgeMember : rawEdge ∈
      (equation588ChosenSourceSegmentRawWalk
        sequence owner index).edges) :
    rawEdge ∈
      (equation588OrderedRawTraversalFull
        sequence owner hasNonempty).edges := by
  let first := Equation588FirstAttachedNonemptyIndex
    sequence owner hasNonempty
  let tail :=
    (equation588OrderedNonemptyOccurrenceIndicesAttached sequence owner).tail
  let whole := equation588Attached_eq_first_cons_tail
    sequence owner hasNonempty
  have indexMemberSuffix : index ∈ first :: tail := by
    rw [← whole]
    exact indexMember
  change rawEdge ∈
    (equation588OrderedRawTraversalFold
      sequence owner [] first tail whole).edges
  exact
    (equation588OrderedRawTraversalFold_edge_mem_iff_exists_chosenSourceSegment
      sequence owner [] first tail whole rawEdge).mpr
        ⟨index, indexMemberSuffix, edgeMember⟩

theorem equation588OwnerSourceOrBondRawEdge_mem_fullFold
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner)
    (slot : Equation588OwnerSourceOrBondSlotFiber owner) :
    equation588OwnerSourceOrBondRawEdge hasNonempty slot ∈
      (equation588OrderedRawTraversalFull
        sequence owner hasNonempty).edges := by
  rcases slot with source | bond
  · rcases equation588SurvivingSourceRawEdge_mem_chosenSegment
      sequence owner source with ⟨index, indexMember, edgeMember⟩
    rw [equation588OwnerSourceOrBondRawEdge_source]
    exact equation588RawEdge_mem_fullFold_of_mem_chosenSegment
      sequence owner hasNonempty index indexMember _ edgeMember
  · rcases equation588CompressionBondRawEdge_mem_chosenSegment
      sequence owner bond with ⟨index, indexMember, edgeMember⟩
    rw [equation588OwnerSourceOrBondRawEdge_bond]
    exact equation588RawEdge_mem_fullFold_of_mem_chosenSegment
      sequence owner hasNonempty index indexMember _ edgeMember

theorem equation588CandidateRawEdge_mem_fullFold_of_ownerFiber
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner)
    (rawEdge : (equation588CandidateRawIncidence sequence).Edge)
    (ownerMember : rawEdge ∈
      (equation588CandidateRawIncidence sequence).edgesOfLine
        (equation588PushoutLineEquivIdentity sequence owner)) :
    rawEdge ∈
      (equation588OrderedRawTraversalFull
        sequence owner hasNonempty).edges := by
  rcases equation588CandidateRawHasNonemptyLineEdge_pointwise_coverage
      hasNonempty rawEdge ownerMember with
    ⟨slot, slotEqual, _slotUnique⟩
  have slotMember := equation588OwnerSourceOrBondRawEdge_mem_fullFold
    sequence owner hasNonempty slot
  rw [slotEqual] at slotMember
  exact slotMember

theorem equation588OrderedRawTraversalFull_edges_toFinset_eq_ownerFiber
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    (equation588OrderedRawTraversalFull
        sequence owner hasNonempty).edges.toFinset =
      (equation588CandidateRawIncidence sequence).edgesOfLine
        (equation588PushoutLineEquivIdentity sequence owner) := by
  ext rawEdge
  constructor
  · intro foldFinsetMember
    have foldListMember : rawEdge ∈
        (equation588OrderedRawTraversalFull
          sequence owner hasNonempty).edges := by
      simpa using foldFinsetMember
    let first := Equation588FirstAttachedNonemptyIndex
      sequence owner hasNonempty
    let tail :=
      (equation588OrderedNonemptyOccurrenceIndicesAttached sequence owner).tail
    let whole := equation588Attached_eq_first_cons_tail
      sequence owner hasNonempty
    exact equation588OrderedRawTraversalFold_edge_mem_ownerFiber
      sequence owner [] first tail whole rawEdge foldListMember
  · intro ownerMember
    have foldListMember :=
      equation588CandidateRawEdge_mem_fullFold_of_ownerFiber
        sequence owner hasNonempty rawEdge ownerMember
    simpa using foldListMember

end

end Boltzmann.HardSphere
