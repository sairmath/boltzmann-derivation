module

public import Boltzmann.HardSphere.Equation588CandidateLayerData
public import Boltzmann.HardSphere.Equation588ExactRegularPregluingData
public import Boltzmann.HardSphere.Equation588CandidateLineEndWellFormed

/-!
# Equation (5.88) candidate initial-link data

Every tagged initial-link identity is forced into the first selected
equation-(5.87) source piece.  This module gives an explicit equivalence from
the implemented candidate link carrier to that first-piece carrier, transports
the literal unordered source endpoint pair through an injective bottom-end
map, and proves the three Definition 3.1(3) well-formedness fields.

The endpoint start-layer proof uses an actual first-piece literal occurrence
and the minimum of the full pushout-occurrence carrier.  It does not replace
that carrier by the nonempty traversal occurrences and makes no cardinality
inference.  This module does not yet package `MoleculeData`, a well-formed
merged molecule, or equation (5.88).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
namespace Section15StructuralEngine

open Boltzmann.Molecule

noncomputable section

/-- Every tagged initial-link identity belongs to the first selected piece.
All later pieces are single-layer molecules above layer one, so their
well-formed initial-link carriers are empty. -/
theorem equation588TaggedLink_piece_eq_first
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (link : Equation588TaggedLink sequence) :
    link.1 = equation588FirstPositiveLayer ell := by
  apply Subtype.ext
  simp only [equation588FirstPositiveLayer_value]
  by_contra notOne
  have singleLayer :
      Definition57IsSingleLayerAt link.1.1 (sequence.pieces link.1).1 :=
    sequence.piece_singleLayer link.1
  have lowerNeOne :
      (sequence.pieces link.1).1.data.layers.bounds.ellLo ≠ 1 := by
    rw [singleLayer.1]
    have positive : 1 ≤ link.1.1 := (Finset.mem_Icc.mp link.1.2).1
    omega
  have linksEmpty :=
    (sequence.pieces link.1).1.wellFormed.initialLinkWellFormed
      |>.linkFinset_eq_empty_of_ellLo_ne_one lowerNeOne
  have linkMem :=
    (sequence.pieces link.1).1.data.incidence.mem_linkFinset link.2
  rw [linksEmpty] at linkMem
  simp at linkMem

/-- Forget the forced first-piece tag on an equation-(5.88) tagged link.
This is an explicit carrier equivalence, not a cardinality identification. -/
def equation588TaggedLinkEquivFirstPieceLink
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :
    Equation588TaggedLink sequence ≃
      (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Link := by
  let first := equation588FirstPositiveLayer ell
  let target :=
    (sequence.pieces first).1.data.incidence.Link
  let forgetTag : Equation588TaggedLink sequence → target := fun link =>
    cast
      (congrArg
        (fun piece : PositiveCumulantLayerIndex ell.1 =>
          (sequence.pieces piece).1.data.incidence.Link)
        (equation588TaggedLink_piece_eq_first link))
      link.2
  exact Equiv.ofBijective forgetTag ⟨by
    intro firstLink secondLink equal
    rcases firstLink with ⟨firstPiece, firstLocal⟩
    rcases secondLink with ⟨secondPiece, secondLocal⟩
    have firstPieceEq : firstPiece = first :=
      equation588TaggedLink_piece_eq_first ⟨firstPiece, firstLocal⟩
    have secondPieceEq : secondPiece = first :=
      equation588TaggedLink_piece_eq_first ⟨secondPiece, secondLocal⟩
    subst firstPiece
    subst secondPiece
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      simpa [forgetTag] using equal,
    by
      intro localLink
      refine ⟨⟨first, localLink⟩, ?_⟩
      simp [forgetTag]⟩

/-- The quotient projection is injective on the line carrier of each fixed
source piece.  Equality is reflected through the quotient's inherited label
and the source piece's literal line-label embedding. -/
theorem equation588PushoutLineMk_injective_at_piece
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (piece : PositiveCumulantLayerIndex ell.1) :
    Function.Injective (fun line :
        (sequence.pieces piece).1.data.incidence.Line =>
      equation588PushoutLineMk sequence ⟨piece, line⟩) := by
  intro first second equal
  apply (sequence.pieces piece).1.labels.injective
  have labelEqual := congrArg (equation588PushoutLineLabel sequence) equal
  simpa [equation588TaggedLineLabel] using labelEqual

/-- Encode a first-piece line in the implemented candidate raw line carrier
through the exact pushout projection and its explicit implementation
equivalence. -/
def equation588FirstPieceLineToCandidateRaw
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (line :
      (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Line) :
    (equation588CandidateRawIncidence sequence).Line :=
  equation588PushoutLineEquivIdentity sequence
    (equation588PushoutLineMk sequence
      ⟨equation588FirstPositiveLayer ell, line⟩)

/-- First-piece line encoding is injective pointwise. -/
theorem equation588FirstPieceLineToCandidateRaw_injective
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H} :
    Function.Injective (equation588FirstPieceLineToCandidateRaw sequence) := by
  intro first second equal
  apply equation588PushoutLineMk_injective_at_piece
    (sequence := sequence) (equation588FirstPositiveLayer ell)
  apply (equation588PushoutLineEquivIdentity sequence).injective
  exact equal

/-- Map a first-piece bottom end to the unique candidate bottom end of its
encoded pushout line.  This definition uniformly covers nonempty and empty
source ends. -/
def equation588FirstPieceBottomEndToCandidateRaw
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (endEdge :
      (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.BottomEnd) :
    (equation588CandidateRawIncidence sequence).BottomEnd :=
  (equation588CandidateRawIncidence_lineEndWellFormed sequence).bottomEndOf
    (equation588FirstPieceLineToCandidateRaw sequence
      ((sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence
        |>.lineOfEdge endEdge.1))

/-- The candidate line owning a transported first-piece bottom end is exactly
the explicitly transported source line. -/
@[simp] theorem equation588FirstPieceBottomEndToCandidateRaw_lineOfEdge
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (endEdge :
      (sequence.pieces
        (equation588FirstPositiveLayer ell)).1.data.incidence.BottomEnd) :
    (equation588CandidateRawIncidence sequence).lineOfEdge
        (equation588FirstPieceBottomEndToCandidateRaw sequence endEdge).1 =
      equation588FirstPieceLineToCandidateRaw sequence
        ((sequence.pieces
          (equation588FirstPositiveLayer ell)).1.data.incidence.lineOfEdge
            endEdge.1) := by
  exact (equation588CandidateRawIncidence_lineEndWellFormed sequence)
    |>.lineOfEdge_bottomEndOf _

/-- The first-piece bottom-end map is injective.  The proof reflects equality
through the candidate and source line/end bijections, without comparing
endpoint cardinalities. -/
theorem equation588FirstPieceBottomEndToCandidateRaw_injective
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H} :
    Function.Injective
      (equation588FirstPieceBottomEndToCandidateRaw sequence) := by
  intro first second equal
  let source :=
    (sequence.pieces (equation588FirstPositiveLayer ell)).1
  let target := equation588CandidateRawIncidence sequence
  have lineEqual :
      equation588FirstPieceLineToCandidateRaw sequence
          (source.data.incidence.lineOfEdge first.1) =
        equation588FirstPieceLineToCandidateRaw sequence
          (source.data.incidence.lineOfEdge second.1) := by
    have := congrArg (fun endEdge : target.BottomEnd =>
      target.lineOfEdge endEdge.1) equal
    simpa [equation588FirstPieceBottomEndToCandidateRaw, source, target] using this
  have sourceLineEqual :
      source.data.incidence.lineOfEdge first.1 =
        source.data.incidence.lineOfEdge second.1 :=
    equation588FirstPieceLineToCandidateRaw_injective lineEqual
  calc
    first = source.wellFormed.lineEndWellFormed.bottomEndOf
        (source.data.incidence.lineOfEdge first.1) :=
      (source.wellFormed.lineEndWellFormed.bottomEndOf_lineOfEdge first).symm
    _ = source.wellFormed.lineEndWellFormed.bottomEndOf
        (source.data.incidence.lineOfEdge second.1) :=
      congrArg source.wellFormed.lineEndWellFormed.bottomEndOf sourceLineEqual
    _ = second :=
      source.wellFormed.lineEndWellFormed.bottomEndOf_lineOfEdge second

/-- Explicit equivalence between the implemented candidate link carrier and
the first selected piece's unchanged link carrier. -/
def equation588CandidateRawLinkEquivFirstPieceLink
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :
    (equation588CandidateRawIncidence sequence).Link ≃
      (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Link :=
  (equation588TaggedLinkEquivIdentity sequence).symm.trans
    (equation588TaggedLinkEquivFirstPieceLink sequence)

/-- Candidate initial-link endpoints are the first piece's literal unordered
endpoint pairs transported through the injective first-piece bottom-end map. -/
def equation588CandidateInitialLinkData
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :
    InitialLinkData (equation588CandidateRawIncidence sequence) where
  linkEnds link := Sym2.map
    (equation588FirstPieceBottomEndToCandidateRaw sequence)
    ((sequence.pieces (equation588FirstPositiveLayer ell)).1.data.links.linkEnds
      (equation588CandidateRawLinkEquivFirstPieceLink sequence link))

/-- Naming law for the transported unordered endpoint pair. -/
@[simp] theorem equation588CandidateInitialLinkData_linkEnds
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (link : (equation588CandidateRawIncidence sequence).Link) :
    (equation588CandidateInitialLinkData sequence).linkEnds link =
      Sym2.map (equation588FirstPieceBottomEndToCandidateRaw sequence)
        ((sequence.pieces
            (equation588FirstPositiveLayer ell)).1.data.links.linkEnds
          (equation588CandidateRawLinkEquivFirstPieceLink sequence link)) :=
  rfl

/-- The candidate endpoint presentation is injective, transported entirely
through explicit link and bottom-end carrier maps. -/
theorem equation588CandidateInitialLinkData_linkEnds_injective
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :
    Function.Injective (equation588CandidateInitialLinkData sequence).linkEnds := by
  intro first second equal
  apply (equation588CandidateRawLinkEquivFirstPieceLink sequence).injective
  apply (sequence.pieces (equation588FirstPositiveLayer ell)).1.wellFormed
    |>.initialLinkWellFormed.linkEnds_injective
  apply Sym2.map.injective
    equation588FirstPieceBottomEndToCandidateRaw_injective
  exact equal

/-- If a pushout owner has a literal first-piece occurrence, then its least
literal occurrence index is exactly physical layer one. -/
theorem equation588FirstOccurrenceIndex_eq_one_of_firstPiece_occurrence
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (owner : Equation588PushoutLine sequence)
    (line :
      (sequence.pieces
        (equation588FirstPositiveLayer ell)).1.data.incidence.Line)
    (ownerName : equation588PushoutLineMk sequence
      ⟨equation588FirstPositiveLayer ell, line⟩ = owner) :
    (equation588FirstOccurrenceIndex sequence owner).1.1 = 1 := by
  let occurrence : Equation588PushoutLineOccurrence sequence owner :=
    ⟨⟨equation588FirstPositiveLayer ell, line⟩, ownerName⟩
  let index : Equation588PushoutLineOccurrenceIndex sequence owner :=
    equation588PushoutLineOccurrenceEquivIndex sequence owner occurrence
  have firstLe : equation588FirstOccurrenceIndex sequence owner ≤ index :=
    equation588FirstOccurrenceIndex_le sequence owner index
  have firstValueLe :
      (equation588FirstOccurrenceIndex sequence owner).1.1 ≤ 1 := by
    change (equation588FirstOccurrenceIndex sequence owner).1.1 ≤ index.1.1
      at firstLe
    rw [equation588PushoutLineOccurrenceEquivIndex_piece] at firstLe
    simpa [occurrence, equation588FirstPositiveLayer_value] using firstLe
  have oneLeFirstValue :
      1 ≤ (equation588FirstOccurrenceIndex sequence owner).1.1 :=
    (Finset.mem_Icc.mp
      (equation588FirstOccurrenceIndex sequence owner).1.2).1
  exact Nat.le_antisymm firstValueLe oneLeFirstValue

/-- Every line already present in the first source piece starts at candidate
layer one.  The proof uses its literal first-piece occurrence and the minimum
of the full occurrence carrier, not a nonempty-traversal selector. -/
theorem equation588FirstPieceLineToCandidateRaw_startLayer_eq_one
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (line :
      (sequence.pieces
      (equation588FirstPositiveLayer ell)).1.data.incidence.Line) :
    ((equation588CandidateLayerData sequence).startLayer
      (equation588FirstPieceLineToCandidateRaw sequence line)).1 = 1 := by
  let owner : Equation588PushoutLine sequence :=
    equation588PushoutLineMk sequence
      ⟨equation588FirstPositiveLayer ell, line⟩
  have firstValueEq :
      (equation588FirstOccurrenceIndex sequence owner).1.1 = 1 :=
    equation588FirstOccurrenceIndex_eq_one_of_firstPiece_occurrence
      sequence owner line rfl
  change ((equation588CandidateLayerData sequence).startLayer
    (equation588PushoutLineEquivIdentity sequence owner)).1 = 1
  rw [equation588CandidateStartLayer_owner]
  exact firstValueEq

/-- Every transported first-piece bottom end starts at physical layer one. -/
theorem equation588FirstPieceBottomEndToCandidateRaw_startsAtOne
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (endEdge :
      (sequence.pieces
        (equation588FirstPositiveLayer ell)).1.data.incidence.BottomEnd) :
    InitialLinkData.BottomEndStartsAtOne
      (equation588CandidateLayerData sequence)
      (equation588FirstPieceBottomEndToCandidateRaw sequence endEdge) := by
  unfold InitialLinkData.BottomEndStartsAtOne
  unfold LayerData.startLayerOfBottomEnd
  rw [equation588FirstPieceBottomEndToCandidateRaw_lineOfEdge]
  exact equation588FirstPieceLineToCandidateRaw_startLayer_eq_one sequence _

/-- Every endpoint incident to a candidate initial link starts at physical
layer one.  Membership is reflected through the literal unordered source
pair before using the first-piece occurrence theorem. -/
theorem equation588CandidateInitialLinkData_endpoints_start_at_one
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :
    ∀ link : (equation588CandidateRawIncidence sequence).Link,
      (equation588CandidateInitialLinkData sequence).LinkStartsAtOne
        (equation588CandidateLayerData sequence) link := by
  intro link endEdge incident
  unfold InitialLinkData.EndIncident at incident
  rw [equation588CandidateInitialLinkData_linkEnds, Sym2.mem_map] at incident
  rcases incident with ⟨sourceEnd, _sourceIncident, sourceEndName⟩
  rw [← sourceEndName]
  exact equation588FirstPieceBottomEndToCandidateRaw_startsAtOne
    sequence sourceEnd

/-- The candidate physical layer interval begins definitionally at one. -/
theorem equation588CandidateInitialLinkData_ellLo_eq_one
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (_link : (equation588CandidateRawIncidence sequence).Link) :
    (equation588CandidateLayerData sequence).bounds.ellLo = 1 :=
  rfl

/-- Complete Definition 3.1(3) initial-link well-formedness for the candidate
raw incidence and its full-occurrence layer data. -/
theorem equation588CandidateInitialLinkData_wellFormed
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :
    (equation588CandidateInitialLinkData sequence).WellFormed
      (equation588CandidateLayerData sequence) where
  linkEnds_injective :=
    equation588CandidateInitialLinkData_linkEnds_injective sequence
  ellLo_eq_one :=
    equation588CandidateInitialLinkData_ellLo_eq_one sequence
  endpoints_start_at_one :=
    equation588CandidateInitialLinkData_endpoints_start_at_one sequence

end

end Section15StructuralEngine

/-! Compatibility API: original regular types and computational entry points
are retained; their proofs and implementation reuse the structural engine. -/

open Boltzmann.Molecule

noncomputable abbrev equation588CandidateInitialLinkData :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          InitialLinkData
            (@equation588CandidateRawIncidence parameters ell H
              sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateInitialLinkData parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateInitialLinkData_ellLo_eq_one :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (_link :
      RawIncidence.Link
        (@equation588CandidateRawIncidence parameters ell H
          sequence)),
    Eq.{1}
      (LayerBounds.ellLo
        (LayerData.bounds
          (@equation588CandidateLayerData parameters ell H
            sequence)))
      (OfNat.ofNat.{0} 1) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateInitialLinkData_ellLo_eq_one parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateInitialLinkData_endpoints_start_at_one :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (link :
      RawIncidence.Link
        (@equation588CandidateRawIncidence parameters ell H
          sequence)),
    InitialLinkData.LinkStartsAtOne
      (@equation588CandidateInitialLinkData parameters ell H
        sequence)
      (@equation588CandidateLayerData parameters ell H
        sequence)
      link :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateInitialLinkData_endpoints_start_at_one parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateInitialLinkData_linkEnds_injective :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H),
    Function.Injective.{1, 1}
      (InitialLinkData.linkEnds
        (@equation588CandidateInitialLinkData parameters ell H
          sequence)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateInitialLinkData_linkEnds_injective parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateInitialLinkData_wellFormed :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H),
    InitialLinkData.WellFormed
      (@equation588CandidateInitialLinkData parameters ell H
        sequence)
      (@equation588CandidateLayerData parameters ell H
        sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateInitialLinkData_wellFormed parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588CandidateRawLinkEquivFirstPieceLink :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          Equiv.{1, 1}
            (RawIncidence.Link
              (@equation588CandidateRawIncidence parameters ell H
                sequence))
            (RawIncidence.Link
              (MoleculeData.incidence
                (LabeledMolecule.data
                  (Subtype.val.{1}
                    (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                      sequence
                      (@equation588FirstPositiveLayer parameters ell)))))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateRawLinkEquivFirstPieceLink parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588FirstOccurrenceIndex_eq_one_of_firstPiece_occurrence :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (line :
      RawIncidence.Line
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence
                (@equation588FirstPositiveLayer parameters ell)))))),
    Eq.{1}
        (@equation588PushoutLineMk parameters ell H
          sequence
          (Sigma.mk.{0, 0} (@equation588FirstPositiveLayer parameters ell) line))
        owner →
      Eq.{1}
        (Subtype.val.{1}
          (Subtype.val.{1}
            (@equation588FirstOccurrenceIndex parameters ell H
              sequence owner)))
        (OfNat.ofNat.{0} 1) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588FirstOccurrenceIndex_eq_one_of_firstPiece_occurrence parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588FirstPieceBottomEndToCandidateRaw :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          RawIncidence.BottomEnd
              (MoleculeData.incidence
                (LabeledMolecule.data
                  (Subtype.val.{1}
                    (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                      sequence
                      (@equation588FirstPositiveLayer parameters ell))))) →
            RawIncidence.BottomEnd
              (@equation588CandidateRawIncidence parameters ell H
                sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588FirstPieceBottomEndToCandidateRaw parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588CandidateInitialLinkData_linkEnds :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (link :
      RawIncidence.Link
        (@equation588CandidateRawIncidence parameters ell H
          sequence)),
    Eq.{1}
      (InitialLinkData.linkEnds
        (@equation588CandidateInitialLinkData parameters ell H
          sequence)
        link)
      (Sym2.map.{0, 0}
        (@equation588FirstPieceBottomEndToCandidateRaw parameters ell H
          sequence)
        (InitialLinkData.linkEnds
          (MoleculeData.links
            (LabeledMolecule.data
              (Subtype.val.{1}
                (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                  sequence
                  (@equation588FirstPositiveLayer parameters ell)))))
          (DFunLike.coe.{1, 1, 1}
            (@equation588CandidateRawLinkEquivFirstPieceLink parameters ell H
              sequence)
            link))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateInitialLinkData_linkEnds parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588FirstPieceBottomEndToCandidateRaw_injective :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H},
    Function.Injective.{1, 1}
      (@equation588FirstPieceBottomEndToCandidateRaw parameters ell H
        sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588FirstPieceBottomEndToCandidateRaw_injective parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588FirstPieceBottomEndToCandidateRaw_startsAtOne :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (endEdge :
      RawIncidence.BottomEnd
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence
                (@equation588FirstPositiveLayer parameters ell)))))),
    InitialLinkData.BottomEndStartsAtOne
      (@equation588CandidateLayerData parameters ell H
        sequence)
      (@equation588FirstPieceBottomEndToCandidateRaw parameters ell H
        sequence endEdge) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588FirstPieceBottomEndToCandidateRaw_startsAtOne parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588FirstPieceLineToCandidateRaw :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          RawIncidence.Line
              (MoleculeData.incidence
                (LabeledMolecule.data
                  (Subtype.val.{1}
                    (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                      sequence
                      (@equation588FirstPositiveLayer parameters ell))))) →
            RawIncidence.Line
              (@equation588CandidateRawIncidence parameters ell H
                sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588FirstPieceLineToCandidateRaw parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588FirstPieceBottomEndToCandidateRaw_lineOfEdge :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (endEdge :
      RawIncidence.BottomEnd
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence
                (@equation588FirstPositiveLayer parameters ell)))))),
    Eq.{1}
      (RawIncidence.lineOfEdge
        (@equation588CandidateRawIncidence parameters ell H
          sequence)
        (Subtype.val.{1}
          (@equation588FirstPieceBottomEndToCandidateRaw parameters ell H
            sequence endEdge)))
      (@equation588FirstPieceLineToCandidateRaw parameters ell H
        sequence
        (RawIncidence.lineOfEdge
          (MoleculeData.incidence
            (LabeledMolecule.data
              (Subtype.val.{1}
                (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                  sequence
                  (@equation588FirstPositiveLayer parameters ell)))))
          (Subtype.val.{1} endEdge))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588FirstPieceBottomEndToCandidateRaw_lineOfEdge parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588FirstPieceLineToCandidateRaw_injective :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H},
    Function.Injective.{1, 1}
      (@equation588FirstPieceLineToCandidateRaw parameters ell H
        sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588FirstPieceLineToCandidateRaw_injective parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588FirstPieceLineToCandidateRaw_startLayer_eq_one :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (line :
      RawIncidence.Line
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence
                (@equation588FirstPositiveLayer parameters ell)))))),
    Eq.{1}
      (Subtype.val.{1}
        (LayerData.startLayer
          (@equation588CandidateLayerData parameters ell H
            sequence)
          (@equation588FirstPieceLineToCandidateRaw parameters ell H
            sequence line)))
      (OfNat.ofNat.{0} 1) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588FirstPieceLineToCandidateRaw_startLayer_eq_one parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588PushoutLineMk_injective_at_piece :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)),
    Function.Injective.{1, 1}
      fun
        (line :
          RawIncidence.Line
            (MoleculeData.incidence
              (LabeledMolecule.data
                (Subtype.val.{1}
                  (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                    sequence piece))))) =>
      @equation588PushoutLineMk parameters ell H
        sequence
        (Sigma.mk.{0, 0} piece line) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588PushoutLineMk_injective_at_piece parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588TaggedLink_piece_eq_first :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (link :
      @Equation588TaggedLink parameters ell H
        sequence),
    Eq.{1} (Sigma.fst.{0, 0} link) (@equation588FirstPositiveLayer parameters ell) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588TaggedLink_piece_eq_first parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588TaggedLinkEquivFirstPieceLink :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          Equiv.{1, 1}
            (@Equation588TaggedLink parameters ell H
              sequence)
            (RawIncidence.Link
              (MoleculeData.incidence
                (LabeledMolecule.data
                  (Subtype.val.{1}
                    (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                      sequence
                      (@equation588FirstPositiveLayer parameters ell)))))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588TaggedLinkEquivFirstPieceLink parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

end Boltzmann.HardSphere
