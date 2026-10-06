module

public import Boltzmann.HardSphere.Equation588CandidateLineEndWellFormed
public import Boltzmann.Molecule.LinePath

/-!
# Equation (5.88): candidate all-empty line path

This module proves the empty alternative of
`RawIncidence.FormsOrientedLinePath` for an all-empty pushout-line owner in
the candidate raw incidence.  The distinguished raw all-empty edge is
identified separately with the selected bottom and top ends by their exact
endpoint and owner laws.  Its empty-end form and the previously proved exact
singleton line-edge fiber then give the path alternative pointwise; no
singleton fact is inferred from a cardinality identity.

The result is also stated for an arbitrary implementation line whose owner is
all-empty after decoding through the inverse of the explicit pushout-line
carrier equivalence.  The proof rewrites back to the implementation line only
through the equivalence's exact inverse law.

This module proves only the all-empty line branch.  It does not construct the
mixed/nonempty traversal branch, combine the branches into
`LinePathWellFormed`, prove any traversal nodup or coverage statement beyond
the exact singleton fiber, define layers, links, a molecule or representative,
or establish equation (5.88).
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

/-- On an all-empty owner, the selected candidate raw bottom end is exactly
the distinguished implemented all-empty edge. -/
theorem equation588CandidateRaw_allEmpty_bottomEndOf
    (line : Equation588AllEmptyPushoutLine sequence) :
    ((equation588CandidateRawIncidence_lineEndWellFormed sequence).bottomEndOf
      (equation588PushoutLineEquivIdentity sequence line.1)).1 =
      equation588CandidateRawAllEmptyEdge line := by
  let edge : (equation588CandidateRawIncidence sequence).BottomEnd :=
    ⟨equation588CandidateRawAllEmptyEdge line,
      equation588CandidateRaw_allEmpty_isBottomEnd line⟩
  have selected :=
    (equation588CandidateRawIncidence_lineEndWellFormed sequence)
      |>.bottomEndOf_lineOfEdge edge
  rw [equation588CandidateRawAllEmptyEdge_owner] at selected
  exact congrArg Subtype.val selected

/-- On an all-empty owner, the selected candidate raw top end is exactly the
distinguished implemented all-empty edge. -/
theorem equation588CandidateRaw_allEmpty_topEndOf
    (line : Equation588AllEmptyPushoutLine sequence) :
    ((equation588CandidateRawIncidence_lineEndWellFormed sequence).topEndOf
      (equation588PushoutLineEquivIdentity sequence line.1)).1 =
      equation588CandidateRawAllEmptyEdge line := by
  let edge : (equation588CandidateRawIncidence sequence).TopEnd :=
    ⟨equation588CandidateRawAllEmptyEdge line,
      equation588CandidateRaw_allEmpty_isTopEnd line⟩
  have selected :=
    (equation588CandidateRawIncidence_lineEndWellFormed sequence)
      |>.topEndOf_lineOfEdge edge
  rw [equation588CandidateRawAllEmptyEdge_owner] at selected
  exact congrArg Subtype.val selected

/-- The selected bottom end of an all-empty owner has empty-end form. -/
@[simp] theorem equation588CandidateRaw_allEmpty_bottomEndOf_form
    (line : Equation588AllEmptyPushoutLine sequence) :
    (equation588CandidateRawIncidence sequence).edgeForm
        ((equation588CandidateRawIncidence_lineEndWellFormed sequence).bottomEndOf
          (equation588PushoutLineEquivIdentity sequence line.1)).1 =
      .emptyEnd := by
  rw [equation588CandidateRaw_allEmpty_bottomEndOf,
    equation588CandidateRawAllEmptyEdge_form]

/-- The selected top end of an all-empty owner has empty-end form. -/
@[simp] theorem equation588CandidateRaw_allEmpty_topEndOf_form
    (line : Equation588AllEmptyPushoutLine sequence) :
    (equation588CandidateRawIncidence sequence).edgeForm
        ((equation588CandidateRawIncidence_lineEndWellFormed sequence).topEndOf
          (equation588PushoutLineEquivIdentity sequence line.1)).1 =
      .emptyEnd := by
  rw [equation588CandidateRaw_allEmpty_topEndOf,
    equation588CandidateRawAllEmptyEdge_form]

/-- The selected bottom and top ends of an all-empty owner are the same raw
edge. -/
theorem equation588CandidateRaw_allEmpty_bottomEndOf_eq_topEndOf
    (line : Equation588AllEmptyPushoutLine sequence) :
    ((equation588CandidateRawIncidence_lineEndWellFormed sequence).bottomEndOf
      (equation588PushoutLineEquivIdentity sequence line.1)).1 =
    ((equation588CandidateRawIncidence_lineEndWellFormed sequence).topEndOf
      (equation588PushoutLineEquivIdentity sequence line.1)).1 := by
  rw [equation588CandidateRaw_allEmpty_bottomEndOf,
    equation588CandidateRaw_allEmpty_topEndOf]

/-- An all-empty pushout-line owner satisfies the exact empty alternative of
the candidate raw oriented-line-path predicate. -/
theorem equation588CandidateRaw_formsOrientedLinePath_allEmpty
    (line : Equation588AllEmptyPushoutLine sequence) :
    (equation588CandidateRawIncidence sequence).FormsOrientedLinePath
      (equation588CandidateRawIncidence_lineEndWellFormed sequence)
      (equation588PushoutLineEquivIdentity sequence line.1) := by
  unfold RawIncidence.FormsOrientedLinePath
  left
  refine ⟨equation588CandidateRaw_allEmpty_bottomEndOf_form sequence line, ?_⟩
  rw [equation588CandidateRaw_edgesOfLine_allEmpty,
    equation588CandidateRaw_allEmpty_bottomEndOf]

/-- An arbitrary candidate raw implementation line satisfies the empty path
alternative when its explicitly decoded pushout owner is all-empty. -/
theorem equation588CandidateRaw_formsOrientedLinePath_of_decoded_allEmpty
    (rawLine : (equation588CandidateRawIncidence sequence).Line)
    (allEmpty : Equation588PushoutLineAllOccurrencesEmpty sequence
      ((equation588PushoutLineEquivIdentity sequence).symm rawLine)) :
    (equation588CandidateRawIncidence sequence).FormsOrientedLinePath
      (equation588CandidateRawIncidence_lineEndWellFormed sequence)
      rawLine := by
  let owner := (equation588PushoutLineEquivIdentity sequence).symm rawLine
  let line : Equation588AllEmptyPushoutLine sequence := ⟨owner, allEmpty⟩
  have lineName : equation588PushoutLineEquivIdentity sequence line.1 =
      rawLine :=
    (equation588PushoutLineEquivIdentity sequence).apply_symm_apply rawLine
  rw [← lineName]
  exact equation588CandidateRaw_formsOrientedLinePath_allEmpty sequence line

end

end Section15StructuralEngine

/-! Compatibility API: original regular types and computational entry points
are retained; their proofs and implementation reuse the structural engine. -/

open Boltzmann.Molecule

theorem equation588CandidateRaw_allEmpty_bottomEndOf :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (line :
      @Equation588AllEmptyPushoutLine parameters ell H
        sequence),
    Eq.{1}
      (Subtype.val.{1}
        (RawIncidence.LineEndWellFormed.bottomEndOf
          (@equation588CandidateRawIncidence_lineEndWellFormed parameters ell H
            sequence)
          (DFunLike.coe.{1, 1, 1}
            (@equation588PushoutLineEquivIdentity parameters ell H
              sequence)
            (Subtype.val.{1} line))))
      (@equation588CandidateRawAllEmptyEdge parameters ell H
        sequence line) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateRaw_allEmpty_bottomEndOf parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRaw_allEmpty_bottomEndOf_eq_topEndOf :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (line :
      @Equation588AllEmptyPushoutLine parameters ell H
        sequence),
    Eq.{1}
      (Subtype.val.{1}
        (RawIncidence.LineEndWellFormed.bottomEndOf
          (@equation588CandidateRawIncidence_lineEndWellFormed parameters ell H
            sequence)
          (DFunLike.coe.{1, 1, 1}
            (@equation588PushoutLineEquivIdentity parameters ell H
              sequence)
            (Subtype.val.{1} line))))
      (Subtype.val.{1}
        (RawIncidence.LineEndWellFormed.topEndOf
          (@equation588CandidateRawIncidence_lineEndWellFormed parameters ell H
            sequence)
          (DFunLike.coe.{1, 1, 1}
            (@equation588PushoutLineEquivIdentity parameters ell H
              sequence)
            (Subtype.val.{1} line)))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateRaw_allEmpty_bottomEndOf_eq_topEndOf parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588CandidateRaw_allEmpty_bottomEndOf_form :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (line :
      @Equation588AllEmptyPushoutLine parameters ell H
        sequence),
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
              (Subtype.val.{1} line)))))
      EdgeForm.emptyEnd :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateRaw_allEmpty_bottomEndOf_form parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRaw_allEmpty_topEndOf :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (line :
      @Equation588AllEmptyPushoutLine parameters ell H
        sequence),
    Eq.{1}
      (Subtype.val.{1}
        (RawIncidence.LineEndWellFormed.topEndOf
          (@equation588CandidateRawIncidence_lineEndWellFormed parameters ell H
            sequence)
          (DFunLike.coe.{1, 1, 1}
            (@equation588PushoutLineEquivIdentity parameters ell H
              sequence)
            (Subtype.val.{1} line))))
      (@equation588CandidateRawAllEmptyEdge parameters ell H
        sequence line) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateRaw_allEmpty_topEndOf parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588CandidateRaw_allEmpty_topEndOf_form :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (line :
      @Equation588AllEmptyPushoutLine parameters ell H
        sequence),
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
              (Subtype.val.{1} line)))))
      EdgeForm.emptyEnd :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateRaw_allEmpty_topEndOf_form parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRaw_formsOrientedLinePath_allEmpty :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (line :
      @Equation588AllEmptyPushoutLine parameters ell H
        sequence),
    RawIncidence.FormsOrientedLinePath
      (@equation588CandidateRawIncidence parameters ell H
        sequence)
      (@equation588CandidateRawIncidence_lineEndWellFormed parameters ell H
        sequence)
      (DFunLike.coe.{1, 1, 1}
        (@equation588PushoutLineEquivIdentity parameters ell H
          sequence)
        (Subtype.val.{1} line)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateRaw_formsOrientedLinePath_allEmpty parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRaw_formsOrientedLinePath_of_decoded_allEmpty :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (rawLine :
      RawIncidence.Line
        (@equation588CandidateRawIncidence parameters ell H
          sequence)),
    @Equation588PushoutLineAllOccurrencesEmpty parameters ell H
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
    @Section15StructuralEngine.equation588CandidateRaw_formsOrientedLinePath_of_decoded_allEmpty parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

end Boltzmann.HardSphere
