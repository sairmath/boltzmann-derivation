module

public import Boltzmann.HardSphere.Equation588CandidateLineEndWellFormed

/-!
# Equation (5.88): candidate mixed endpoint forms

For every pushout line with a nonempty occurrence, this module identifies the
candidate raw line-end selectors with the surviving bottom edge of the first
nonempty source occurrence and the surviving top edge of the last nonempty
source occurrence.  Their literal source endpoint forms are transported
through the explicit global edge-slot equivalence.

The incidence representation has no side-indexed crossing-end constructor.
Its exact form conclusion is `EdgeForm.nonemptyEnd status`; the bottom/top
orientation is retained separately by the selectors' `IsBottomEnd` and
`IsTopEnd` subtype certificates and by the exact unique bottom-side and
top-side port theorems.  Port uniqueness is transported pointwise through
`equation588SourcePortsOfEdgeOnSideEquivCandidateRaw`, never inferred from
an aggregate cardinality identity.

This module does not fold source traversal segments or compression bonds,
prove ordered-list or owned-edge coverage, construct a `LineTraversal`, prove
`LinePathWellFormed`, add layer or molecule data, or assert equation (5.88).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
namespace Section15StructuralEngine

open Boltzmann.Molecule

noncomputable section

/-- The surviving first-occurrence bottom slot retains its literal nonempty
source-end form. -/
theorem equation588CandidateRawFirstBottomEdge_exists_nonemptyEndForm
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (owner : Equation588PushoutLine sequence)
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    ∃ status : EndStatus,
      (equation588CandidateRawIncidence sequence).edgeForm
          (equation588CandidateRawFirstBottomEdge owner hasNonempty) =
        .nonemptyEnd status := by
  let occurrence :=
    equation588FirstNonemptyOccurrence sequence owner hasNonempty
  let M := (sequence.pieces occurrence.1.1).1
  have bottomEnd :
      (M.wellFormed.lineEndWellFormed.bottomEndOf occurrence.1.2).1 ∈
        M.data.incidence.endEdges :=
    (M.data.incidence.mem_bottomEndEdges _).mp
      (M.wellFormed.lineEndWellFormed.bottomEndOf occurrence.1.2).2 |>.1
  have bottomNonempty : M.data.incidence.edgeForm
      (M.wellFormed.lineEndWellFormed.bottomEndOf occurrence.1.2).1 ≠
        .emptyEnd := by
    simpa [Equation588PushoutLineOccurrenceIsEmpty,
      equation588TaggedEdgeForm, equation588PushoutLineOccurrenceBottomEdge,
      occurrence, M] using
        (equation588FirstNonemptyOccurrence_nonempty
          sequence owner hasNonempty)
  rcases equation588_nonemptyEndForm_of_end_of_not_empty
      M.data.incidence _ bottomEnd bottomNonempty with ⟨status, form⟩
  refine ⟨status, ?_⟩
  rw [equation588CandidateRawFirstBottomEdge,
    equation588CandidateRawIncidence_edgeForm_naming,
    equation588GlobalEdgeSlotForm_source]
  change M.data.incidence.edgeForm
      (M.wellFormed.lineEndWellFormed.bottomEndOf occurrence.1.2).1 =
        .nonemptyEnd status
  exact form

/-- The surviving last-occurrence top slot retains its literal nonempty
source-end form. -/
theorem equation588CandidateRawLastTopEdge_exists_nonemptyEndForm
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (owner : Equation588PushoutLine sequence)
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    ∃ status : EndStatus,
      (equation588CandidateRawIncidence sequence).edgeForm
          (equation588CandidateRawLastTopEdge owner hasNonempty) =
        .nonemptyEnd status := by
  let occurrence :=
    equation588LastNonemptyOccurrence sequence owner hasNonempty
  let M := (sequence.pieces occurrence.1.1).1
  have bottomNonempty : M.data.incidence.edgeForm
      (M.wellFormed.lineEndWellFormed.bottomEndOf occurrence.1.2).1 ≠
        .emptyEnd := by
    simpa [Equation588PushoutLineOccurrenceIsEmpty,
      equation588TaggedEdgeForm, equation588PushoutLineOccurrenceBottomEdge,
      occurrence, M] using
        (equation588LastNonemptyOccurrence_nonempty
          sequence owner hasNonempty)
  have topNonempty : M.data.incidence.edgeForm
      (M.wellFormed.lineEndWellFormed.topEndOf occurrence.1.2).1 ≠
        .emptyEnd :=
    (M.wellFormed.linePathWellFormed
      |>.exists_traversal_of_bottom_not_emptyEnd
        occurrence.1.2 bottomNonempty).1
  have topEnd :
      (M.wellFormed.lineEndWellFormed.topEndOf occurrence.1.2).1 ∈
        M.data.incidence.endEdges :=
    (M.data.incidence.mem_topEndEdges _).mp
      (M.wellFormed.lineEndWellFormed.topEndOf occurrence.1.2).2 |>.1
  rcases equation588_nonemptyEndForm_of_end_of_not_empty
      M.data.incidence _ topEnd topNonempty with ⟨status, form⟩
  refine ⟨status, ?_⟩
  rw [equation588CandidateRawLastTopEdge,
    equation588CandidateRawIncidence_edgeForm_naming,
    equation588GlobalEdgeSlotForm_source]
  change M.data.incidence.edgeForm
      (M.wellFormed.lineEndWellFormed.topEndOf occurrence.1.2).1 =
        .nonemptyEnd status
  exact form

/-- On a mixed owner, the candidate line-end selector is exactly the encoded
first nonempty occurrence's surviving bottom edge. -/
theorem equation588CandidateRaw_mixed_bottomEndOf_eq_firstBottom
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (owner : Equation588PushoutLine sequence)
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    (equation588CandidateRawIncidence_lineEndWellFormed sequence
        |>.bottomEndOf
          (equation588PushoutLineEquivIdentity sequence owner)).1 =
      equation588CandidateRawFirstBottomEdge owner hasNonempty := by
  apply equation588CandidateRaw_bottomEnd_eq_firstBottom
    owner hasNonempty
  · exact (equation588CandidateRawIncidence_lineEndWellFormed sequence
      |>.bottomEndOf
        (equation588PushoutLineEquivIdentity sequence owner)).2
  · exact equation588CandidateRawIncidence_lineEndWellFormed sequence
      |>.lineOfEdge_bottomEndOf
        (equation588PushoutLineEquivIdentity sequence owner)

/-- On a mixed owner, the candidate line-end selector is exactly the encoded
last nonempty occurrence's surviving top edge. -/
theorem equation588CandidateRaw_mixed_topEndOf_eq_lastTop
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (owner : Equation588PushoutLine sequence)
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    (equation588CandidateRawIncidence_lineEndWellFormed sequence
        |>.topEndOf
          (equation588PushoutLineEquivIdentity sequence owner)).1 =
      equation588CandidateRawLastTopEdge owner hasNonempty := by
  apply equation588CandidateRaw_topEnd_eq_lastTop owner hasNonempty
  · exact (equation588CandidateRawIncidence_lineEndWellFormed sequence
      |>.topEndOf
        (equation588PushoutLineEquivIdentity sequence owner)).2
  · exact equation588CandidateRawIncidence_lineEndWellFormed sequence
      |>.lineOfEdge_topEndOf
        (equation588PushoutLineEquivIdentity sequence owner)

/-- The selected candidate bottom end of a mixed owner has the exact
nonempty-end form carried by its first source occurrence. -/
theorem equation588CandidateRaw_mixed_bottomEndOf_exists_nonemptyEndForm
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (owner : Equation588PushoutLine sequence)
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    ∃ status : EndStatus,
      (equation588CandidateRawIncidence sequence).edgeForm
          (equation588CandidateRawIncidence_lineEndWellFormed sequence
            |>.bottomEndOf
              (equation588PushoutLineEquivIdentity sequence owner)).1 =
        .nonemptyEnd status := by
  rw [equation588CandidateRaw_mixed_bottomEndOf_eq_firstBottom
    owner hasNonempty]
  exact equation588CandidateRawFirstBottomEdge_exists_nonemptyEndForm
    owner hasNonempty

/-- The selected candidate top end of a mixed owner has the exact
nonempty-end form carried by its last source occurrence. -/
theorem equation588CandidateRaw_mixed_topEndOf_exists_nonemptyEndForm
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (owner : Equation588PushoutLine sequence)
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    ∃ status : EndStatus,
      (equation588CandidateRawIncidence sequence).edgeForm
          (equation588CandidateRawIncidence_lineEndWellFormed sequence
            |>.topEndOf
              (equation588PushoutLineEquivIdentity sequence owner)).1 =
        .nonemptyEnd status := by
  rw [equation588CandidateRaw_mixed_topEndOf_eq_lastTop owner hasNonempty]
  exact equation588CandidateRawLastTopEdge_exists_nonemptyEndForm
    owner hasNonempty

/-- The selected mixed bottom end has one literal bottom-side raw port.  The
uniqueness is transported from the first source occurrence through the exact
side-resolved port-fiber equivalence, not inferred from a cardinality. -/
theorem equation588CandidateRaw_mixed_bottomEndOf_existsUnique_bottomPort
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (owner : Equation588PushoutLine sequence)
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    ∃! port : (equation588CandidateRawIncidence sequence).Port,
      port ∈ (equation588CandidateRawIncidence sequence).portsOfEdge
          (equation588CandidateRawIncidence_lineEndWellFormed sequence
            |>.bottomEndOf
              (equation588PushoutLineEquivIdentity sequence owner)).1 ∧
        (equation588CandidateRawIncidence sequence).portSide port =
          .bottom := by
  rw [equation588CandidateRaw_mixed_bottomEndOf_eq_firstBottom
    owner hasNonempty]
  let occurrence :=
    equation588FirstNonemptyOccurrence sequence owner hasNonempty
  let source :=
    equation588FirstNonemptyBottomSurvivingEdge owner hasNonempty
  let sourceIncidence := (sequence.pieces occurrence.1.1).1.data.incidence
  have sourceUnique : ∃! port : sourceIncidence.Port,
      port ∈ sourceIncidence.portsOfEdge source.1.2 ∧
        sourceIncidence.portSide port = .bottom := by
    have occurrenceUnique :=
      equation588PushoutLineOccurrence_existsUnique_bottomPort occurrence
        (equation588FirstNonemptyOccurrence_nonempty
          sequence owner hasNonempty)
    change ∃! port : sourceIncidence.Port,
      port ∈ sourceIncidence.portsOfEdge source.1.2 ∧
        sourceIncidence.portSide port = .bottom at occurrenceUnique
    exact occurrenceUnique
  have sourceSideUnique : ∃! port : sourceIncidence.Port,
      port ∈ sourceIncidence.portsOfEdgeOnSide source.1.2 .bottom := by
    refine (existsUnique_congr (fun port => ?_)).mp sourceUnique
    constructor
    · rintro ⟨portMem, portSide⟩
      exact (sourceIncidence.mem_portsOfEdgeOnSide
        source.1.2 .bottom port).mpr
        ⟨(sourceIncidence.mem_portsOfEdge source.1.2 port).mp portMem,
          portSide⟩
    · intro sideMem
      have facts :=
        (sourceIncidence.mem_portsOfEdgeOnSide
          source.1.2 .bottom port).mp sideMem
      exact ⟨(sourceIncidence.mem_portsOfEdge source.1.2 port).mpr facts.1,
        facts.2⟩
  have rawSideUnique :
      ∃! port : (equation588CandidateRawIncidence sequence).Port,
        port ∈ (equation588CandidateRawIncidence sequence).portsOfEdgeOnSide
          (equation588CandidateRawFirstBottomEdge owner hasNonempty)
          .bottom := by
    exact (equation588SourcePortsOfEdgeOnSideEquivCandidateRaw
      source .bottom).existsUnique_subtype_congr.mp sourceSideUnique
  refine (existsUnique_congr (fun port => ?_)).mpr rawSideUnique
  constructor
  · rintro ⟨portMem, portSide⟩
    exact ((equation588CandidateRawIncidence sequence)
      |>.mem_portsOfEdgeOnSide
        (equation588CandidateRawFirstBottomEdge owner hasNonempty)
        .bottom port).mpr
      ⟨((equation588CandidateRawIncidence sequence).mem_portsOfEdge
        (equation588CandidateRawFirstBottomEdge owner hasNonempty) port).mp
          portMem, portSide⟩
  · intro sideMem
    have facts := ((equation588CandidateRawIncidence sequence)
      |>.mem_portsOfEdgeOnSide
        (equation588CandidateRawFirstBottomEdge owner hasNonempty)
        .bottom port).mp sideMem
    exact ⟨((equation588CandidateRawIncidence sequence).mem_portsOfEdge
      (equation588CandidateRawFirstBottomEdge owner hasNonempty) port).mpr
        facts.1, facts.2⟩

/-- The selected mixed top end has one literal top-side raw port.  The
uniqueness is transported from the last source occurrence through the exact
side-resolved port-fiber equivalence, not inferred from a cardinality. -/
theorem equation588CandidateRaw_mixed_topEndOf_existsUnique_topPort
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (owner : Equation588PushoutLine sequence)
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    ∃! port : (equation588CandidateRawIncidence sequence).Port,
      port ∈ (equation588CandidateRawIncidence sequence).portsOfEdge
          (equation588CandidateRawIncidence_lineEndWellFormed sequence
            |>.topEndOf
              (equation588PushoutLineEquivIdentity sequence owner)).1 ∧
        (equation588CandidateRawIncidence sequence).portSide port = .top := by
  rw [equation588CandidateRaw_mixed_topEndOf_eq_lastTop owner hasNonempty]
  let occurrence :=
    equation588LastNonemptyOccurrence sequence owner hasNonempty
  let source :=
    equation588LastNonemptyTopSurvivingEdge owner hasNonempty
  let sourceIncidence := (sequence.pieces occurrence.1.1).1.data.incidence
  have sourceUnique : ∃! port : sourceIncidence.Port,
      port ∈ sourceIncidence.portsOfEdge source.1.2 ∧
        sourceIncidence.portSide port = .top := by
    have occurrenceUnique :=
      equation588PushoutLineOccurrence_existsUnique_topPort occurrence
        (equation588LastNonemptyOccurrence_nonempty
          sequence owner hasNonempty)
    change ∃! port : sourceIncidence.Port,
      port ∈ sourceIncidence.portsOfEdge source.1.2 ∧
        sourceIncidence.portSide port = .top at occurrenceUnique
    exact occurrenceUnique
  have sourceSideUnique : ∃! port : sourceIncidence.Port,
      port ∈ sourceIncidence.portsOfEdgeOnSide source.1.2 .top := by
    refine (existsUnique_congr (fun port => ?_)).mp sourceUnique
    constructor
    · rintro ⟨portMem, portSide⟩
      exact (sourceIncidence.mem_portsOfEdgeOnSide
        source.1.2 .top port).mpr
        ⟨(sourceIncidence.mem_portsOfEdge source.1.2 port).mp portMem,
          portSide⟩
    · intro sideMem
      have facts :=
        (sourceIncidence.mem_portsOfEdgeOnSide
          source.1.2 .top port).mp sideMem
      exact ⟨(sourceIncidence.mem_portsOfEdge source.1.2 port).mpr facts.1,
        facts.2⟩
  have rawSideUnique :
      ∃! port : (equation588CandidateRawIncidence sequence).Port,
        port ∈ (equation588CandidateRawIncidence sequence).portsOfEdgeOnSide
          (equation588CandidateRawLastTopEdge owner hasNonempty) .top := by
    exact (equation588SourcePortsOfEdgeOnSideEquivCandidateRaw
      source .top).existsUnique_subtype_congr.mp sourceSideUnique
  refine (existsUnique_congr (fun port => ?_)).mpr rawSideUnique
  constructor
  · rintro ⟨portMem, portSide⟩
    exact ((equation588CandidateRawIncidence sequence)
      |>.mem_portsOfEdgeOnSide
        (equation588CandidateRawLastTopEdge owner hasNonempty)
        .top port).mpr
      ⟨((equation588CandidateRawIncidence sequence).mem_portsOfEdge
        (equation588CandidateRawLastTopEdge owner hasNonempty) port).mp
          portMem, portSide⟩
  · intro sideMem
    have facts := ((equation588CandidateRawIncidence sequence)
      |>.mem_portsOfEdgeOnSide
        (equation588CandidateRawLastTopEdge owner hasNonempty)
        .top port).mp sideMem
    exact ⟨((equation588CandidateRawIncidence sequence).mem_portsOfEdge
      (equation588CandidateRawLastTopEdge owner hasNonempty) port).mpr
        facts.1, facts.2⟩

end

end Section15StructuralEngine

/-! Compatibility API: original regular types and computational entry points
are retained; their proofs and implementation reuse the structural engine. -/

open Boltzmann.Molecule

theorem equation588CandidateRaw_mixed_bottomEndOf_eq_firstBottom :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner),
    Eq.{1}
      (Subtype.val.{1}
        (RawIncidence.LineEndWellFormed.bottomEndOf
          (@equation588CandidateRawIncidence_lineEndWellFormed parameters ell H
            sequence)
          (DFunLike.coe.{1, 1, 1}
            (@equation588PushoutLineEquivIdentity parameters ell H
              sequence)
            owner)))
      (@equation588CandidateRawFirstBottomEdge parameters ell H
        sequence owner hasNonempty) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRaw_mixed_bottomEndOf_eq_firstBottom parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRaw_mixed_bottomEndOf_exists_nonemptyEndForm :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence),
    @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner →
      Exists.{1} fun (status : EndStatus) =>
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
          (EdgeForm.nonemptyEnd status) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRaw_mixed_bottomEndOf_exists_nonemptyEndForm parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRaw_mixed_bottomEndOf_existsUnique_bottomPort :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence),
    @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner →
      ExistsUnique.{1}
        fun
          (port :
            RawIncidence.Port
              (@equation588CandidateRawIncidence parameters ell H
                sequence)) =>
        Membership.mem.{0, 0}
            (RawIncidence.portsOfEdge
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
            port ∧
          Eq.{1}
            (RawIncidence.portSide
              (@equation588CandidateRawIncidence parameters ell H
                sequence)
              port)
            Side.bottom :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRaw_mixed_bottomEndOf_existsUnique_bottomPort parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRaw_mixed_topEndOf_eq_lastTop :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner),
    Eq.{1}
      (Subtype.val.{1}
        (RawIncidence.LineEndWellFormed.topEndOf
          (@equation588CandidateRawIncidence_lineEndWellFormed parameters ell H
            sequence)
          (DFunLike.coe.{1, 1, 1}
            (@equation588PushoutLineEquivIdentity parameters ell H
              sequence)
            owner)))
      (@equation588CandidateRawLastTopEdge parameters ell H
        sequence owner hasNonempty) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRaw_mixed_topEndOf_eq_lastTop parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRaw_mixed_topEndOf_exists_nonemptyEndForm :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence),
    @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner →
      Exists.{1} fun (status : EndStatus) =>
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
          (EdgeForm.nonemptyEnd status) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRaw_mixed_topEndOf_exists_nonemptyEndForm parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRaw_mixed_topEndOf_existsUnique_topPort :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence),
    @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner →
      ExistsUnique.{1}
        fun
          (port :
            RawIncidence.Port
              (@equation588CandidateRawIncidence parameters ell H
                sequence)) =>
        Membership.mem.{0, 0}
            (RawIncidence.portsOfEdge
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
            port ∧
          Eq.{1}
            (RawIncidence.portSide
              (@equation588CandidateRawIncidence parameters ell H
                sequence)
              port)
            Side.top :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRaw_mixed_topEndOf_existsUnique_topPort parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRawFirstBottomEdge_exists_nonemptyEndForm :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner),
    Exists.{1} fun (status : EndStatus) =>
      Eq.{1}
        (RawIncidence.edgeForm
          (@equation588CandidateRawIncidence parameters ell H
            sequence)
          (@equation588CandidateRawFirstBottomEdge parameters ell H
            sequence owner hasNonempty))
        (EdgeForm.nonemptyEnd status) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawFirstBottomEdge_exists_nonemptyEndForm parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRawLastTopEdge_exists_nonemptyEndForm :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner),
    Exists.{1} fun (status : EndStatus) =>
      Eq.{1}
        (RawIncidence.edgeForm
          (@equation588CandidateRawIncidence parameters ell H
            sequence)
          (@equation588CandidateRawLastTopEdge parameters ell H
            sequence owner hasNonempty))
        (EdgeForm.nonemptyEnd status) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawLastTopEdge_exists_nonemptyEndForm parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

end Boltzmann.HardSphere
