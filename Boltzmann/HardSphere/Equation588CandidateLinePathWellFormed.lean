module

public import Boltzmann.HardSphere.Equation588OrderedRawTraversalFullEdgeSet
public import Boltzmann.HardSphere.Equation588OrderedRawTraversalFullNodup
public import Boltzmann.HardSphere.Equation588CandidateAllEmptyLinePath

/-!
# Equation (5.88): complete candidate line-path well-formedness

This module packages the exact mixed and all-empty line-path branches for the
candidate raw incidence.  For a pushout-line owner with a nonempty occurrence,
the selected bottom and top endpoints retain explicit nonempty-end statuses.
The complete ordered fold supplies a concrete dependent traversal, independent
edge- and atom-list nodup proofs, and the exact owner-fiber edge-finset
equality.

The mixed witness is transported to an arbitrary implementation line only
through the inverse of the explicit pushout-line equivalence.  The final
`RawIncidence.LinePathWellFormed` certificate then splits the decoded owner
by the exact all-empty versus has-nonempty equivalence and reuses the
previously proved empty-line branch.

No list length, finset cardinality, or aggregate identity supplies a
pointwise fact.  This module proves line-path well-formedness only; it does not
construct parent acyclicity, lifespan, layer or link data, a molecule or
representative, or equation (5.88).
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

theorem equation588CandidateRaw_mixed_fullFold_exact
    (owner : Equation588PushoutLine sequence)
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    ∃ bottomStatus topStatus : EndStatus,
      (equation588CandidateRawIncidence sequence).edgeForm
          ((equation588CandidateRawIncidence_lineEndWellFormed sequence)
            |>.bottomEndOf
              (equation588PushoutLineEquivIdentity sequence owner)).1 =
        .nonemptyEnd bottomStatus ∧
      (equation588CandidateRawIncidence sequence).edgeForm
          ((equation588CandidateRawIncidence_lineEndWellFormed sequence)
            |>.topEndOf
              (equation588PushoutLineEquivIdentity sequence owner)).1 =
        .nonemptyEnd topStatus ∧
      ∃ (startAtom : (equation588CandidateRawIncidence sequence).Atom)
          (walk : (equation588CandidateRawIncidence sequence).LineTraversal
            ((equation588CandidateRawIncidence_lineEndWellFormed sequence)
              |>.bottomEndOf
                (equation588PushoutLineEquivIdentity sequence owner)).1
            startAtom
            ((equation588CandidateRawIncidence_lineEndWellFormed sequence)
              |>.topEndOf
                (equation588PushoutLineEquivIdentity sequence owner)).1),
        walk.edges.Nodup ∧
          walk.atoms.Nodup ∧
          walk.edges.toFinset =
            (equation588CandidateRawIncidence sequence).edgesOfLine
              (equation588PushoutLineEquivIdentity sequence owner) := by
  rcases equation588CandidateRaw_mixed_bottomEndOf_exists_nonemptyEndForm
      owner hasNonempty with ⟨bottomStatus, bottomForm⟩
  rcases equation588CandidateRaw_mixed_topEndOf_exists_nonemptyEndForm
      owner hasNonempty with ⟨topStatus, topForm⟩
  refine ⟨bottomStatus, topStatus, bottomForm, topForm,
    Equation588ChosenSourceSegmentStartAtom sequence owner
      (Equation588FirstAttachedNonemptyIndex
        sequence owner hasNonempty), ?_⟩
  rw [equation588CandidateRaw_mixed_bottomEndOf_eq_firstBottom
      owner hasNonempty,
    equation588CandidateRaw_mixed_topEndOf_eq_lastTop owner hasNonempty,
    ← equation588ChosenFirstSegmentIncoming_eq_candidateFirstBottom
      sequence owner hasNonempty,
    ← equation588ChosenFullFoldTop_eq_candidateLastTop
      sequence owner hasNonempty]
  exact ⟨equation588OrderedRawTraversalFull sequence owner hasNonempty,
    equation588OrderedRawTraversalFull_edges_nodup
      sequence owner hasNonempty,
    equation588OrderedRawTraversalFull_atoms_nodup
      sequence owner hasNonempty,
    equation588OrderedRawTraversalFull_edges_toFinset_eq_ownerFiber
      sequence owner hasNonempty⟩

theorem equation588CandidateRaw_formsOrientedLinePath_mixed
    (owner : Equation588PushoutLine sequence)
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    (equation588CandidateRawIncidence sequence).FormsOrientedLinePath
      (equation588CandidateRawIncidence_lineEndWellFormed sequence)
      (equation588PushoutLineEquivIdentity sequence owner) := by
  rcases equation588CandidateRaw_mixed_fullFold_exact
      sequence owner hasNonempty with
    ⟨bottomStatus, topStatus, bottomForm, topForm,
      startAtom, walk, edgesNodup, atomsNodup, edgesExact⟩
  unfold RawIncidence.FormsOrientedLinePath
  right
  refine ⟨?_, ?_, startAtom, walk, edgesNodup, atomsNodup, edgesExact⟩
  · rw [bottomForm]
    simp
  · rw [topForm]
    simp

theorem equation588CandidateRaw_formsOrientedLinePath_of_decoded_hasNonempty
    (rawLine : (equation588CandidateRawIncidence sequence).Line)
    (hasNonempty : Equation588PushoutLineHasNonemptyOccurrence sequence
      ((equation588PushoutLineEquivIdentity sequence).symm rawLine)) :
    (equation588CandidateRawIncidence sequence).FormsOrientedLinePath
      (equation588CandidateRawIncidence_lineEndWellFormed sequence)
      rawLine := by
  let owner := (equation588PushoutLineEquivIdentity sequence).symm rawLine
  have lineName : equation588PushoutLineEquivIdentity sequence owner =
      rawLine :=
    (equation588PushoutLineEquivIdentity sequence).apply_symm_apply rawLine
  rw [← lineName]
  exact equation588CandidateRaw_formsOrientedLinePath_mixed
    sequence owner hasNonempty

theorem equation588CandidateRawIncidence_linePathWellFormed :
    (equation588CandidateRawIncidence sequence).LinePathWellFormed where
  bondOrientation :=
    equation588CandidateRawIncidence_bondOrientationWellFormed sequence
  nonemptyEndArity :=
    equation588CandidateRawIncidence_nonemptyEndsHaveOnePort sequence
  emptyEndArity :=
    equation588CandidateRawIncidence_emptyEndsHaveNoPorts sequence
  lineEnds := equation588CandidateRawIncidence_lineEndWellFormed sequence
  formsPath rawLine := by
    let owner :=
      (equation588PushoutLineEquivIdentity sequence).symm rawLine
    by_cases allEmpty :
        Equation588PushoutLineAllOccurrencesEmpty sequence owner
    · exact equation588CandidateRaw_formsOrientedLinePath_of_decoded_allEmpty
        sequence rawLine allEmpty
    · have hasNonempty :
          Equation588PushoutLineHasNonemptyOccurrence sequence owner :=
        (equation588PushoutLineHasNonemptyOccurrence_iff_not_allEmpty
          sequence owner).mpr allEmpty
      exact
        equation588CandidateRaw_formsOrientedLinePath_of_decoded_hasNonempty
          sequence rawLine hasNonempty

end

end Section15StructuralEngine

/-! Compatibility API: original regular types and computational entry points
are retained; their proofs and implementation reuse the structural engine. -/

open Boltzmann.Molecule

theorem equation588CandidateRaw_formsOrientedLinePath_mixed :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence),
    @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner →
      RawIncidence.FormsOrientedLinePath
        (@equation588CandidateRawIncidence parameters ell H
          sequence)
        (@equation588CandidateRawIncidence_lineEndWellFormed parameters ell H
          sequence)
        (DFunLike.coe.{1, 1, 1}
          (@equation588PushoutLineEquivIdentity parameters ell H
            sequence)
          owner) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateRaw_formsOrientedLinePath_mixed parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRaw_formsOrientedLinePath_of_decoded_hasNonempty :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (rawLine :
      RawIncidence.Line
        (@equation588CandidateRawIncidence parameters ell H
          sequence)),
    @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence
        (DFunLike.coe.{1, 1, 1}
          (Equiv.symm.{1, 1}
            (@equation588PushoutLineEquivIdentity parameters ell H
              sequence))
          rawLine) →
      RawIncidence.FormsOrientedLinePath
        (@equation588CandidateRawIncidence parameters ell H
          sequence)
        (@equation588CandidateRawIncidence_lineEndWellFormed parameters ell H
          sequence)
        rawLine :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateRaw_formsOrientedLinePath_of_decoded_hasNonempty parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRaw_mixed_fullFold_exact :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence),
    @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner →
      Exists.{1} fun (bottomStatus : EndStatus) =>
        Exists.{1} fun (topStatus : EndStatus) =>
          Eq.{1}
              (RawIncidence.edgeForm
                (@equation588CandidateRawIncidence parameters ell H
                  sequence)
                (Subtype.val.{1}
                  (RawIncidence.LineEndWellFormed.bottomEndOf
                    (@equation588CandidateRawIncidence_lineEndWellFormed parameters ell H
                      sequence)
                    (DFunLike.coe.{1, 1, 1}
                      (@equation588PushoutLineEquivIdentity parameters ell H
                        sequence)
                      owner))))
              (EdgeForm.nonemptyEnd bottomStatus) ∧
            Eq.{1}
                (RawIncidence.edgeForm
                  (@equation588CandidateRawIncidence parameters ell H
                    sequence)
                  (Subtype.val.{1}
                    (RawIncidence.LineEndWellFormed.topEndOf
                      (@equation588CandidateRawIncidence_lineEndWellFormed parameters ell H
                        sequence)
                      (DFunLike.coe.{1, 1, 1}
                        (@equation588PushoutLineEquivIdentity parameters ell H
                          sequence)
                        owner))))
                (EdgeForm.nonemptyEnd topStatus) ∧
              Exists.{1}
                fun
                  (startAtom :
                    RawIncidence.Atom
                      (@equation588CandidateRawIncidence parameters ell H
                        sequence)) =>
                Exists.{1}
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
                      Eq.{1} (List.toFinset.{0} (RawIncidence.LineTraversal.edges walk))
                        (RawIncidence.edgesOfLine
                          (@equation588CandidateRawIncidence parameters ell H
                            sequence)
                          (DFunLike.coe.{1, 1, 1}
                            (@equation588PushoutLineEquivIdentity parameters ell H
                              sequence)
                            owner)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateRaw_mixed_fullFold_exact parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRawIncidence_linePathWellFormed :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H),
    RawIncidence.LinePathWellFormed
      (@equation588CandidateRawIncidence parameters ell H
        sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateRawIncidence_linePathWellFormed parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

end Boltzmann.HardSphere
