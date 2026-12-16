module

public import Boltzmann.HardSphere.Equation588OrderedRawTraversalFoldEndpoints
public import Boltzmann.HardSphere.Equation588OrderedRawTraversalFoldEdgeNodup
public import Boltzmann.HardSphere.Equation588OrderedRawTraversalFoldAtomNodup
public import Boltzmann.HardSphere.Equation588OrderedRawTraversalFoldEdgeSet

/-!
# Equation (5.88): bounded full-fold traversal certificate

This module combines the established endpoint, edge-nodup, atom-nodup, and
edge-set results for the complete right-associated fold over every attached
nonempty occurrence of one pushout line.

The resulting dependent sigma exposes the selected candidate raw bottom and
top ends in the traversal type, retains the concrete start atom and traversal,
and carries duplicate-free edge and atom lists together with pointwise
inclusion of every traversal edge in the encoded owner fiber.  The owner fact
is deliberately one-way: this module does not prove reverse edge-fiber
coverage, `FormsOrientedLinePath`, `LinePathWellFormed`, layer or molecule
data, or equation (5.88).

No pointwise conclusion is inferred from a length or cardinality identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
namespace Section15StructuralEngine

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
variable
  (sequence : Section15StructuralSequence parameters ell H)
variable (owner : Equation588PushoutLine sequence)

/-- The complete attached-list fold has a duplicate-free raw edge list. -/
theorem equation588OrderedRawTraversalFull_edges_nodup
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    (equation588OrderedRawTraversalFull
      sequence owner hasNonempty).edges.Nodup := by
  exact equation588OrderedRawTraversalFold_edges_nodup sequence owner []
    (Equation588FirstAttachedNonemptyIndex sequence owner hasNonempty)
    (equation588OrderedNonemptyOccurrenceIndicesAttached
      sequence owner).tail
    (equation588Attached_eq_first_cons_tail sequence owner hasNonempty)

/-- The complete attached-list fold has a duplicate-free raw atom list. -/
theorem equation588OrderedRawTraversalFull_atoms_nodup
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    (equation588OrderedRawTraversalFull
      sequence owner hasNonempty).atoms.Nodup := by
  exact equation588OrderedRawTraversalFold_atoms_nodup sequence owner []
    (Equation588FirstAttachedNonemptyIndex sequence owner hasNonempty)
    (equation588OrderedNonemptyOccurrenceIndicesAttached
      sequence owner).tail
    (equation588Attached_eq_first_cons_tail sequence owner hasNonempty)

/-- Every edge of the complete fold lies pointwise in the exact encoded owner
fiber.  No converse coverage statement is asserted. -/
theorem equation588OrderedRawTraversalFull_edge_mem_ownerFiber
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner)
    (rawEdge : (equation588CandidateRawIncidence sequence).Edge)
    (member : rawEdge ∈
      (equation588OrderedRawTraversalFull
        sequence owner hasNonempty).edges) :
    rawEdge ∈ (equation588CandidateRawIncidence sequence).edgesOfLine
      (equation588PushoutLineEquivIdentity sequence owner) := by
  exact equation588OrderedRawTraversalFold_edge_mem_ownerFiber
    sequence owner []
    (Equation588FirstAttachedNonemptyIndex sequence owner hasNonempty)
    (equation588OrderedNonemptyOccurrenceIndicesAttached
      sequence owner).tail
    (equation588Attached_eq_first_cons_tail sequence owner hasNonempty)
    rawEdge member

/-- A mixed encoded owner has one concrete full-fold traversal between the
selected candidate raw endpoints, with edge and atom nodup and pointwise
owner-fiber inclusion.  Reverse owner-fiber coverage and
`FormsOrientedLinePath` remain outside this certificate. -/
theorem equation588OrderedRawTraversalFull_selectedEndpoints_nodup_ownerFiber
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    Nonempty (Σ startAtom : (equation588CandidateRawIncidence sequence).Atom,
      { walk : (equation588CandidateRawIncidence sequence).LineTraversal
        (equation588CandidateRawIncidence_lineEndWellFormed sequence
          |>.bottomEndOf
            (equation588PushoutLineEquivIdentity sequence owner)).1
        startAtom
        (equation588CandidateRawIncidence_lineEndWellFormed sequence
          |>.topEndOf
            (equation588PushoutLineEquivIdentity sequence owner)).1 //
        walk.edges.Nodup ∧
          walk.atoms.Nodup ∧
          ∀ rawEdge : (equation588CandidateRawIncidence sequence).Edge,
            rawEdge ∈ walk.edges →
              rawEdge ∈
                (equation588CandidateRawIncidence sequence).edgesOfLine
                  (equation588PushoutLineEquivIdentity sequence owner) }) := by
  refine ⟨⟨Equation588ChosenSourceSegmentStartAtom sequence owner
    (Equation588FirstAttachedNonemptyIndex sequence owner hasNonempty), ?_⟩⟩
  rw [equation588CandidateRaw_mixed_bottomEndOf_eq_firstBottom
      owner hasNonempty,
    equation588CandidateRaw_mixed_topEndOf_eq_lastTop owner hasNonempty,
    ← equation588ChosenFirstSegmentIncoming_eq_candidateFirstBottom
      sequence owner hasNonempty,
    ← equation588ChosenFullFoldTop_eq_candidateLastTop
      sequence owner hasNonempty]
  refine ⟨equation588OrderedRawTraversalFull
      sequence owner hasNonempty,
    equation588OrderedRawTraversalFull_edges_nodup
      sequence owner hasNonempty,
    equation588OrderedRawTraversalFull_atoms_nodup
      sequence owner hasNonempty, ?_⟩
  intro rawEdge member
  exact equation588OrderedRawTraversalFull_edge_mem_ownerFiber
    sequence owner hasNonempty rawEdge member

end

end Section15StructuralEngine

/-! Compatibility API: original regular types and computational entry points
are retained; their proofs and implementation reuse the structural engine. -/

open Boltzmann.Molecule

theorem equation588OrderedRawTraversalFull_atoms_nodup :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner),
    List.Nodup.{0}
      (RawIncidence.LineTraversal.atoms
        (@equation588OrderedRawTraversalFull parameters ell H
          sequence owner hasNonempty)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedRawTraversalFull_atoms_nodup parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedRawTraversalFull_edge_mem_ownerFiber :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner)
    (rawEdge :
      RawIncidence.Edge
        (@equation588CandidateRawIncidence parameters ell H
          sequence)),
    Membership.mem.{0, 0}
        (RawIncidence.LineTraversal.edges
          (@equation588OrderedRawTraversalFull parameters ell H
            sequence owner hasNonempty))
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
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedRawTraversalFull_edge_mem_ownerFiber parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedRawTraversalFull_edges_nodup :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner),
    List.Nodup.{0}
      (RawIncidence.LineTraversal.edges
        (@equation588OrderedRawTraversalFull parameters ell H
          sequence owner hasNonempty)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedRawTraversalFull_edges_nodup parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedRawTraversalFull_selectedEndpoints_nodup_ownerFiber :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence),
    @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner →
      Nonempty.{1}
        (Sigma.{0, 0}
          fun
            (startAtom :
              RawIncidence.Atom
                (@equation588CandidateRawIncidence parameters ell H
                  sequence)) =>
          Subtype.{1}
            fun
              (walk :
                RawIncidence.LineTraversal
                  (@equation588CandidateRawIncidence parameters ell H
                    sequence)
                  (Subtype.val.{1}
                    (RawIncidence.LineEndWellFormed.bottomEndOf
                      (@equation588CandidateRawIncidence_lineEndWellFormed parameters ell H
                        sequence)
                      (DFunLike.coe.{1, 1, 1}
                        (@equation588PushoutLineEquivIdentity parameters ell H
                          sequence)
                        owner)))
                  startAtom
                  (Subtype.val.{1}
                    (RawIncidence.LineEndWellFormed.topEndOf
                      (@equation588CandidateRawIncidence_lineEndWellFormed parameters ell H
                        sequence)
                      (DFunLike.coe.{1, 1, 1}
                        (@equation588PushoutLineEquivIdentity parameters ell H
                          sequence)
                        owner)))) =>
            List.Nodup.{0} (RawIncidence.LineTraversal.edges walk) ∧
              List.Nodup.{0} (RawIncidence.LineTraversal.atoms walk) ∧
                ∀
                  (rawEdge :
                    RawIncidence.Edge
                      (@equation588CandidateRawIncidence parameters ell H
                        sequence)),
                  Membership.mem.{0, 0} (RawIncidence.LineTraversal.edges walk) rawEdge →
                    Membership.mem.{0, 0}
                      (RawIncidence.edgesOfLine
                        (@equation588CandidateRawIncidence parameters ell H
                          sequence)
                        (DFunLike.coe.{1, 1, 1}
                          (@equation588PushoutLineEquivIdentity parameters ell H
                            sequence)
                          owner))
                      rawEdge) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedRawTraversalFull_selectedEndpoints_nodup_ownerFiber parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

end Boltzmann.HardSphere
