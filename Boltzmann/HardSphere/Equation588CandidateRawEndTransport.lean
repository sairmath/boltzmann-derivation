module

public import Boltzmann.HardSphere.Equation588GlobalLineEdgeFiber

/-!
# Equation (5.88): candidate raw endpoint transport

This module transports endpoint predicates for the candidate raw incidence
pointwise through the exact source-slot representation.  A surviving source
slot is on a raw side exactly when its literal piece-local edge is on that
side; the proof carries each port witness through the established
side-resolved port-fiber equivalence.  It never derives a termwise endpoint
fact from a cardinality identity.

The resulting bottom- and top-end predicates are also identified with the
unique literal endpoint edge of the source occurrence.  Compression-bond
slots are excluded from both endpoint classes, while the distinguished edge
of an all-empty pushout line belongs to both by the paper's empty-end
convention.

These pointwise classifications do not select the first or last nonempty
occurrence of a global pushout line.  Consequently this module proves no
global uniqueness of line ends, no `LineEndWellFormed`, no
`LinePathWellFormed`, no layer data or molecule package, and does not assert
equation (5.88).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
namespace Section15StructuralEngine

open Boltzmann.Molecule

noncomputable section

/-! ## Exact source-end transport -/

/-- A surviving source edge is on a candidate side exactly when its literal
piece-local source edge is on that side.  The port witness is transported
through the explicit side-resolved port-fiber equivalence. -/
theorem equation588CandidateRaw_source_isEndOnSide_iff
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (edge : Equation588SurvivingTaggedEdge sequence) (side : Side) :
    (equation588CandidateRawIncidence sequence).IsEndOnSide side
        (equation588GlobalEdgeSlotEquivIdentity sequence (Sum.inl edge)) ↔
      (sequence.pieces edge.1.1).1.data.incidence.IsEndOnSide side edge.1.2 := by
  rw [(equation588CandidateRawIncidence sequence).isEndOnSide_iff,
    (sequence.pieces edge.1.1).1.data.incidence.isEndOnSide_iff]
  have formEq :
      (equation588CandidateRawIncidence sequence).edgeForm
          (equation588GlobalEdgeSlotEquivIdentity sequence (Sum.inl edge)) =
        (sequence.pieces edge.1.1).1.data.incidence.edgeForm edge.1.2 := by
    rw [equation588CandidateRawIncidence_edgeForm_naming,
      equation588GlobalEdgeSlotForm_source]
    rfl
  constructor
  · rintro ⟨rawEnd, rawEmpty | ⟨rawPort, rawPortMem, rawSide⟩⟩
    · refine ⟨?_, Or.inl ?_⟩
      · simpa [formEq] using rawEnd
      · simpa [formEq] using rawEmpty
    · have rawSideMem : rawPort ∈
          (equation588CandidateRawIncidence sequence).portsOfEdgeOnSide
            (equation588GlobalEdgeSlotEquivIdentity sequence (Sum.inl edge))
            side :=
        ((equation588CandidateRawIncidence sequence).mem_portsOfEdgeOnSide
          _ side rawPort).mpr ⟨
            ((equation588CandidateRawIncidence sequence).mem_portsOfEdge
              _ rawPort).mp rawPortMem,
            rawSide⟩
      let localPort :=
        (equation588SourcePortsOfEdgeOnSideEquivCandidateRaw edge side).symm
          ⟨rawPort, rawSideMem⟩
      have localFacts :=
        ((sequence.pieces edge.1.1).1.data.incidence.mem_portsOfEdgeOnSide
          edge.1.2 side localPort.1).mp localPort.2
      refine ⟨by simpa [formEq] using rawEnd, Or.inr ⟨localPort.1, ?_,
        localFacts.2⟩⟩
      exact ((sequence.pieces edge.1.1).1.data.incidence.mem_portsOfEdge
        edge.1.2 localPort.1).mpr localFacts.1
  · rintro ⟨localEnd, localEmpty | ⟨localPort, localPortMem, localSide⟩⟩
    · refine ⟨?_, Or.inl ?_⟩
      · simpa [formEq] using localEnd
      · simpa [formEq] using localEmpty
    · have localSideMem : localPort ∈
          (sequence.pieces edge.1.1).1.data.incidence.portsOfEdgeOnSide
            edge.1.2 side :=
        ((sequence.pieces edge.1.1).1.data.incidence.mem_portsOfEdgeOnSide
          edge.1.2 side localPort).mpr ⟨
            ((sequence.pieces edge.1.1).1.data.incidence.mem_portsOfEdge
              edge.1.2 localPort).mp localPortMem,
            localSide⟩
      let rawPort :=
        equation588SourcePortsOfEdgeOnSideEquivCandidateRaw edge side
          ⟨localPort, localSideMem⟩
      have rawFacts :=
        ((equation588CandidateRawIncidence sequence).mem_portsOfEdgeOnSide
          (equation588GlobalEdgeSlotEquivIdentity sequence (Sum.inl edge))
          side rawPort.1).mp rawPort.2
      refine ⟨by simpa [formEq] using localEnd, Or.inr ⟨rawPort.1, ?_,
        rawFacts.2⟩⟩
      exact ((equation588CandidateRawIncidence sequence).mem_portsOfEdge
        _ rawPort.1).mpr rawFacts.1

/-- A surviving source slot is a raw bottom end exactly when its literal
piece-local edge is a bottom end. -/
theorem equation588CandidateRaw_source_isBottomEnd_iff
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (edge : Equation588SurvivingTaggedEdge sequence) :
    (equation588CandidateRawIncidence sequence).IsBottomEnd
        (equation588GlobalEdgeSlotEquivIdentity sequence (Sum.inl edge)) ↔
      (sequence.pieces edge.1.1).1.data.incidence.IsBottomEnd edge.1.2 := by
  exact equation588CandidateRaw_source_isEndOnSide_iff edge .bottom

/-- A surviving source slot is a raw top end exactly when its literal
piece-local edge is a top end. -/
theorem equation588CandidateRaw_source_isTopEnd_iff
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (edge : Equation588SurvivingTaggedEdge sequence) :
    (equation588CandidateRawIncidence sequence).IsTopEnd
        (equation588GlobalEdgeSlotEquivIdentity sequence (Sum.inl edge)) ↔
      (sequence.pieces edge.1.1).1.data.incidence.IsTopEnd edge.1.2 := by
  exact equation588CandidateRaw_source_isEndOnSide_iff edge .top

/-- Pointwise bottom-end classification for a surviving source slot: it is
the unique literal bottom end of its own source occurrence. -/
theorem equation588CandidateRaw_source_isBottomEnd_iff_eq_occurrenceBottom
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (edge : Equation588SurvivingTaggedEdge sequence) :
    (equation588CandidateRawIncidence sequence).IsBottomEnd
        (equation588GlobalEdgeSlotEquivIdentity sequence (Sum.inl edge)) ↔
      edge.1 = equation588PushoutLineOccurrenceBottomEdge
        (equation588TaggedEdgeOccurrence sequence edge.1) := by
  rw [equation588CandidateRaw_source_isBottomEnd_iff]
  constructor
  · intro localBottom
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      let M := (sequence.pieces edge.1.1).1
      have unique := M.wellFormed.lineEndWellFormed.bottomEndOf_lineOfEdge
        (⟨edge.1.2, localBottom⟩ : M.data.incidence.BottomEnd)
      exact (congrArg Subtype.val unique).symm
  · intro taggedEq
    have localEq : edge.1.2 =
        ((sequence.pieces edge.1.1).1.wellFormed.lineEndWellFormed
          |>.bottomEndOf
            ((sequence.pieces edge.1.1).1.data.incidence.lineOfEdge
              edge.1.2)).1 := by
      exact eq_of_heq (Sigma.mk.inj_iff.mp taggedEq).2
    rw [localEq]
    exact ((sequence.pieces edge.1.1).1.wellFormed.lineEndWellFormed
      |>.bottomEndOf
        ((sequence.pieces edge.1.1).1.data.incidence.lineOfEdge
          edge.1.2)).2

/-- Pointwise top-end classification for a surviving source slot: it is the
unique literal top end of its own source occurrence. -/
theorem equation588CandidateRaw_source_isTopEnd_iff_eq_occurrenceTop
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (edge : Equation588SurvivingTaggedEdge sequence) :
    (equation588CandidateRawIncidence sequence).IsTopEnd
        (equation588GlobalEdgeSlotEquivIdentity sequence (Sum.inl edge)) ↔
      edge.1 = equation588PushoutLineOccurrenceTopEdge
        (equation588TaggedEdgeOccurrence sequence edge.1) := by
  rw [equation588CandidateRaw_source_isTopEnd_iff]
  constructor
  · intro localTop
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      let M := (sequence.pieces edge.1.1).1
      have unique := M.wellFormed.lineEndWellFormed.topEndOf_lineOfEdge
        (⟨edge.1.2, localTop⟩ : M.data.incidence.TopEnd)
      exact (congrArg Subtype.val unique).symm
  · intro taggedEq
    have localEq : edge.1.2 =
        ((sequence.pieces edge.1.1).1.wellFormed.lineEndWellFormed
          |>.topEndOf
            ((sequence.pieces edge.1.1).1.data.incidence.lineOfEdge
              edge.1.2)).1 := by
      exact eq_of_heq (Sigma.mk.inj_iff.mp taggedEq).2
    rw [localEq]
    exact ((sequence.pieces edge.1.1).1.wellFormed.lineEndWellFormed
      |>.topEndOf
        ((sequence.pieces edge.1.1).1.data.incidence.lineOfEdge
          edge.1.2)).2

/-! ## Compression-bond and all-empty endpoint classification -/

/-- A compression-bond slot is not an end on either side. -/
theorem equation588CandidateRaw_compression_not_isEndOnSide
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (bond : Equation588GlobalCompressionBond sequence) (side : Side) :
    ¬ (equation588CandidateRawIncidence sequence).IsEndOnSide side
        (equation588GlobalEdgeSlotEquivIdentity sequence
          (Sum.inr (Sum.inl bond))) := by
  rw [(equation588CandidateRawIncidence sequence).isEndOnSide_iff,
    equation588CandidateRawIncidence_edgeForm_naming,
    equation588GlobalEdgeSlotForm_bond]
  simp

/-- A compression-bond slot is not a bottom end. -/
theorem equation588CandidateRaw_compression_not_isBottomEnd
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (bond : Equation588GlobalCompressionBond sequence) :
    ¬ (equation588CandidateRawIncidence sequence).IsBottomEnd
        (equation588GlobalEdgeSlotEquivIdentity sequence
          (Sum.inr (Sum.inl bond))) :=
  equation588CandidateRaw_compression_not_isEndOnSide bond .bottom

/-- A compression-bond slot is not a top end. -/
theorem equation588CandidateRaw_compression_not_isTopEnd
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (bond : Equation588GlobalCompressionBond sequence) :
    ¬ (equation588CandidateRawIncidence sequence).IsTopEnd
        (equation588GlobalEdgeSlotEquivIdentity sequence
          (Sum.inr (Sum.inl bond))) :=
  equation588CandidateRaw_compression_not_isEndOnSide bond .top

/-- The distinguished all-empty edge is a bottom end pointwise. -/
theorem equation588CandidateRaw_allEmpty_isBottomEnd
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (line : Equation588AllEmptyPushoutLine sequence) :
    (equation588CandidateRawIncidence sequence).IsBottomEnd
      (equation588CandidateRawAllEmptyEdge line) := by
  exact (equation588CandidateRawIncidence sequence).isBottomEnd_of_emptyEnd
    (equation588CandidateRawAllEmptyEdge_form line)

/-- The distinguished all-empty edge is a top end pointwise. -/
theorem equation588CandidateRaw_allEmpty_isTopEnd
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (line : Equation588AllEmptyPushoutLine sequence) :
    (equation588CandidateRawIncidence sequence).IsTopEnd
      (equation588CandidateRawAllEmptyEdge line) := by
  exact (equation588CandidateRawIncidence sequence).isTopEnd_of_emptyEnd
    (equation588CandidateRawAllEmptyEdge_form line)

end

end Section15StructuralEngine

/-! Compatibility API: original regular types and computational entry points
are retained; their proofs and implementation reuse the structural engine. -/

open Boltzmann.Molecule

theorem equation588CandidateRaw_allEmpty_isBottomEnd :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (line :
      @Equation588AllEmptyPushoutLine parameters ell H
        sequence),
    RawIncidence.IsBottomEnd
      (@equation588CandidateRawIncidence parameters ell H
        sequence)
      (@equation588CandidateRawAllEmptyEdge parameters ell H
        sequence line) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRaw_allEmpty_isBottomEnd parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRaw_allEmpty_isTopEnd :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (line :
      @Equation588AllEmptyPushoutLine parameters ell H
        sequence),
    RawIncidence.IsTopEnd
      (@equation588CandidateRawIncidence parameters ell H
        sequence)
      (@equation588CandidateRawAllEmptyEdge parameters ell H
        sequence line) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRaw_allEmpty_isTopEnd parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRaw_compression_not_isBottomEnd :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (bond :
      @Equation588GlobalCompressionBond parameters ell H
        sequence),
    ¬RawIncidence.IsBottomEnd
        (@equation588CandidateRawIncidence parameters ell H
          sequence)
        (DFunLike.coe.{1, 1, 1}
          (@equation588GlobalEdgeSlotEquivIdentity parameters ell H
            sequence)
          (Sum.inr.{0, 0} (Sum.inl.{0, 0} bond))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRaw_compression_not_isBottomEnd parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRaw_compression_not_isEndOnSide :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (bond :
      @Equation588GlobalCompressionBond parameters ell H
        sequence)
    (side : Side),
    ¬RawIncidence.IsEndOnSide
        (@equation588CandidateRawIncidence parameters ell H
          sequence)
        side
        (DFunLike.coe.{1, 1, 1}
          (@equation588GlobalEdgeSlotEquivIdentity parameters ell H
            sequence)
          (Sum.inr.{0, 0} (Sum.inl.{0, 0} bond))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRaw_compression_not_isEndOnSide parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRaw_compression_not_isTopEnd :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (bond :
      @Equation588GlobalCompressionBond parameters ell H
        sequence),
    ¬RawIncidence.IsTopEnd
        (@equation588CandidateRawIncidence parameters ell H
          sequence)
        (DFunLike.coe.{1, 1, 1}
          (@equation588GlobalEdgeSlotEquivIdentity parameters ell H
            sequence)
          (Sum.inr.{0, 0} (Sum.inl.{0, 0} bond))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRaw_compression_not_isTopEnd parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRaw_source_isBottomEnd_iff :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (edge :
      @Equation588SurvivingTaggedEdge parameters ell H
        sequence),
    RawIncidence.IsBottomEnd
        (@equation588CandidateRawIncidence parameters ell H
          sequence)
        (DFunLike.coe.{1, 1, 1}
          (@equation588GlobalEdgeSlotEquivIdentity parameters ell H
            sequence)
          (Sum.inl.{0, 0} edge)) ↔
      RawIncidence.IsBottomEnd
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence
                (Sigma.fst.{0, 0} (Subtype.val.{1} edge))))))
        (Sigma.snd.{0, 0} (Subtype.val.{1} edge)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRaw_source_isBottomEnd_iff parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRaw_source_isBottomEnd_iff_eq_occurrenceBottom :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (edge :
      @Equation588SurvivingTaggedEdge parameters ell H
        sequence),
    RawIncidence.IsBottomEnd
        (@equation588CandidateRawIncidence parameters ell H
          sequence)
        (DFunLike.coe.{1, 1, 1}
          (@equation588GlobalEdgeSlotEquivIdentity parameters ell H
            sequence)
          (Sum.inl.{0, 0} edge)) ↔
      Eq.{1} (Subtype.val.{1} edge)
        (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
          sequence
          (@equation588PushoutLineMk parameters ell H
            sequence
            (@equation588TaggedEdgeOwner parameters ell H
              sequence
              (Subtype.val.{1} edge)))
          (@equation588TaggedEdgeOccurrence parameters ell H
            sequence
            (Subtype.val.{1} edge))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRaw_source_isBottomEnd_iff_eq_occurrenceBottom parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRaw_source_isEndOnSide_iff :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (edge :
      @Equation588SurvivingTaggedEdge parameters ell H
        sequence)
    (side : Side),
    RawIncidence.IsEndOnSide
        (@equation588CandidateRawIncidence parameters ell H
          sequence)
        side
        (DFunLike.coe.{1, 1, 1}
          (@equation588GlobalEdgeSlotEquivIdentity parameters ell H
            sequence)
          (Sum.inl.{0, 0} edge)) ↔
      RawIncidence.IsEndOnSide
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence
                (Sigma.fst.{0, 0} (Subtype.val.{1} edge))))))
        side (Sigma.snd.{0, 0} (Subtype.val.{1} edge)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRaw_source_isEndOnSide_iff parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRaw_source_isTopEnd_iff :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (edge :
      @Equation588SurvivingTaggedEdge parameters ell H
        sequence),
    RawIncidence.IsTopEnd
        (@equation588CandidateRawIncidence parameters ell H
          sequence)
        (DFunLike.coe.{1, 1, 1}
          (@equation588GlobalEdgeSlotEquivIdentity parameters ell H
            sequence)
          (Sum.inl.{0, 0} edge)) ↔
      RawIncidence.IsTopEnd
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence
                (Sigma.fst.{0, 0} (Subtype.val.{1} edge))))))
        (Sigma.snd.{0, 0} (Subtype.val.{1} edge)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRaw_source_isTopEnd_iff parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRaw_source_isTopEnd_iff_eq_occurrenceTop :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (edge :
      @Equation588SurvivingTaggedEdge parameters ell H
        sequence),
    RawIncidence.IsTopEnd
        (@equation588CandidateRawIncidence parameters ell H
          sequence)
        (DFunLike.coe.{1, 1, 1}
          (@equation588GlobalEdgeSlotEquivIdentity parameters ell H
            sequence)
          (Sum.inl.{0, 0} edge)) ↔
      Eq.{1} (Subtype.val.{1} edge)
        (@equation588PushoutLineOccurrenceTopEdge parameters ell H
          sequence
          (@equation588PushoutLineMk parameters ell H
            sequence
            (@equation588TaggedEdgeOwner parameters ell H
              sequence
              (Subtype.val.{1} edge)))
          (@equation588TaggedEdgeOccurrence parameters ell H
            sequence
            (Subtype.val.{1} edge))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRaw_source_isTopEnd_iff_eq_occurrenceTop parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

end Boltzmann.HardSphere
