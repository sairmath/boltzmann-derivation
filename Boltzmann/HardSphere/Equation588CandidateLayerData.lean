import Boltzmann.HardSphere.Equation588CandidateParentAcyclic

/-!
# Equation (5.88) candidate layer and lifespan compatibility

This module assigns the global physical layer interval `[1, ell]`
to the equation-(5.88) candidate incidence.  A tagged atom retains its exact
source-piece index.  A pushout line starts at its least literal occurrence;
its finish constructor is inherited from its greatest literal occurrence,
with a physical finish re-embedded at that occurrence's exact piece index.

The main certificate proves the precise Definition 3.1(5c) atom-lifespan
condition pointwise through the explicit atom, port, occurrence/index, and
pushout-line equivalences.  It makes no all-line lifespan, parent acyclicity,
initial-link, molecule, or equation-(5.88) claim.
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

/-- The exact global physical layer interval of the merged candidate. -/
def equation588CandidateLayerBounds : LayerBounds where
  ellLo := 1
  ellHi := ell.1
  nonempty := (Finset.mem_Icc.mp ell.2).1

/-- Every selected equation-(5.87) source piece has exactly its displayed
absolute layer as both source layer bounds. -/
theorem equation588Piece_singleLayerAt
    (piece : PositiveCumulantLayerIndex ell.1) :
    Definition57IsSingleLayerAt piece.1 (sequence.pieces piece).1 :=
  (sequence.pieces piece).2.1.2.1

/-- Every pushout line has a literal source occurrence, obtained from its
quotient representative. -/
def equation588PushoutLineSourceOccurrence
    (owner : Equation588PushoutLine sequence) :
    Equation588PushoutLineOccurrence sequence owner :=
  ⟨Quotient.out owner, Quotient.out_eq owner⟩

/-- The exact occurrence-index carrier of a pushout line is nonempty. -/
theorem equation588PushoutLineOccurrenceIndex_nonempty
    (owner : Equation588PushoutLine sequence) :
    (Finset.univ :
      Finset (Equation588PushoutLineOccurrenceIndex sequence owner)).Nonempty := by
  exact ⟨equation588PushoutLineOccurrenceEquivIndex sequence owner
      (equation588PushoutLineSourceOccurrence sequence owner),
    Finset.mem_univ _⟩

/-- Least literal occurrence index of one pushout line. -/
def equation588FirstOccurrenceIndex
    (owner : Equation588PushoutLine sequence) :
    Equation588PushoutLineOccurrenceIndex sequence owner :=
  (Finset.univ :
    Finset (Equation588PushoutLineOccurrenceIndex sequence owner)).min'
      (equation588PushoutLineOccurrenceIndex_nonempty sequence owner)

/-- Greatest literal occurrence index of one pushout line. -/
def equation588LastOccurrenceIndex
    (owner : Equation588PushoutLine sequence) :
    Equation588PushoutLineOccurrenceIndex sequence owner :=
  (Finset.univ :
    Finset (Equation588PushoutLineOccurrenceIndex sequence owner)).max'
      (equation588PushoutLineOccurrenceIndex_nonempty sequence owner)

/-- Every exact occurrence follows the selected first occurrence. -/
theorem equation588FirstOccurrenceIndex_le
    (owner : Equation588PushoutLine sequence)
    (index : Equation588PushoutLineOccurrenceIndex sequence owner) :
    equation588FirstOccurrenceIndex sequence owner ≤ index := by
  apply Finset.min'_le
  exact Finset.mem_univ index

/-- Every exact occurrence precedes the selected last occurrence. -/
theorem equation588LastOccurrenceIndex_ge
    (owner : Equation588PushoutLine sequence)
    (index : Equation588PushoutLineOccurrenceIndex sequence owner) :
    index ≤ equation588LastOccurrenceIndex sequence owner := by
  apply Finset.le_max'
  exact Finset.mem_univ index

/-- A candidate atom keeps the exact absolute layer of its tagged source
piece through the explicit raw-atom equivalence. -/
def equation588CandidateAtomLayer
    (atom : (equation588CandidateRawIncidence sequence).Atom) :
    AtomLayer (equation588CandidateLayerBounds (ell := ell)) :=
  let tagged := (equation588TaggedAtomEquivIdentity sequence).symm atom
  ⟨tagged.1.1, tagged.1.2⟩

/-- A candidate line starts at the least exact source-piece occurrence of
its decoded pushout owner. -/
def equation588CandidateStartLayer
    (line : (equation588CandidateRawIncidence sequence).Line) :
    AtomLayer (equation588CandidateLayerBounds (ell := ell)) :=
  let owner := (equation588PushoutLineEquivIdentity sequence).symm line
  let first := equation588FirstOccurrenceIndex sequence owner
  ⟨first.1.1, first.1.2⟩

/-- The last source occurrence of a decoded candidate line. -/
def equation588CandidateLastOccurrence
    (line : (equation588CandidateRawIncidence sequence).Line) :
    Equation588PushoutLineOccurrence sequence
      ((equation588PushoutLineEquivIdentity sequence).symm line) :=
  (equation588PushoutLineOccurrenceEquivIndex sequence
    ((equation588PushoutLineEquivIdentity sequence).symm line)).symm
      (equation588LastOccurrenceIndex sequence
        ((equation588PushoutLineEquivIdentity sequence).symm line))

/-- A candidate line inherits the finish kind of its greatest literal source
occurrence.  A physical finish is re-embedded at that occurrence's exact
absolute piece index; the root sentinel remains the root sentinel. -/
def equation588CandidateFinishLayer
    (line : (equation588CandidateRawIncidence sequence).Line) :
    FinishLayer (equation588CandidateLayerBounds (ell := ell)) :=
  let occurrence := equation588CandidateLastOccurrence sequence line
  match (sequence.pieces occurrence.1.1).1.data.layers.finishLayer
      occurrence.1.2 with
  | .physical _ => .physical ⟨occurrence.1.1.1, occurrence.1.1.2⟩
  | .rootSentinel => .rootSentinel

/-- Faithful candidate layer and lifespan data on the implemented raw
incidence carrier. -/
def equation588CandidateLayerData :
    LayerData (equation588CandidateRawIncidence sequence) where
  bounds := equation588CandidateLayerBounds (ell := ell)
  atomLayer := equation588CandidateAtomLayer sequence
  startLayer := equation588CandidateStartLayer sequence
  finishLayer := equation588CandidateFinishLayer sequence

/-- Naming law for the exact layer of an encoded tagged source atom. -/
@[simp] theorem equation588CandidateAtomLayer_tagged
    (atom : Equation588TaggedAtom sequence) :
    (equation588CandidateLayerData sequence).atomLayer
        (equation588TaggedAtomEquivIdentity sequence atom) =
      ⟨atom.1.1, atom.1.2⟩ := by
  apply Subtype.ext
  simp [equation588CandidateLayerData, equation588CandidateAtomLayer]

/-- Naming law for the start layer of an encoded mathematical pushout owner. -/
@[simp] theorem equation588CandidateStartLayer_owner
    (owner : Equation588PushoutLine sequence) :
    (equation588CandidateLayerData sequence).startLayer
        (equation588PushoutLineEquivIdentity sequence owner) =
      ⟨(equation588FirstOccurrenceIndex sequence owner).1.1,
        (equation588FirstOccurrenceIndex sequence owner).1.2⟩ := by
  have ownerEq :
      (equation588PushoutLineEquivIdentity sequence).symm
          (equation588PushoutLineEquivIdentity sequence owner) = owner :=
    (equation588PushoutLineEquivIdentity sequence).symm_apply_apply owner
  apply Subtype.ext
  simp only [equation588CandidateLayerData, equation588CandidateStartLayer]
  rw [ownerEq]

/-- Pointwise incidence recovery: if an encoded tagged atom lies on an
encoded pushout line, then that owner has a literal occurrence in the atom's
exact source piece. -/
theorem equation588CandidateAtomOnLine_exists_occurrence
    (atom : Equation588TaggedAtom sequence)
    (owner : Equation588PushoutLine sequence)
    (onLine : (equation588CandidateRawIncidence sequence).AtomOnLine
      (equation588TaggedAtomEquivIdentity sequence atom)
      (equation588PushoutLineEquivIdentity sequence owner)) :
    ∃ occurrence : Equation588PushoutLineOccurrence sequence owner,
      occurrence.1.1 = atom.1 := by
  rcases onLine with ⟨rawPort, rawAtomEqual, rawOwnerEqual⟩
  let taggedPort :=
    (equation588TaggedPortEquivIdentity sequence).symm rawPort
  have rawPortName :
      equation588CandidateRawPort taggedPort.1 taggedPort.2 = rawPort := by
    exact (equation588TaggedPortEquivIdentity sequence).apply_symm_apply
      rawPort
  have rawAtomEqual' :
      (equation588CandidateRawIncidence sequence).portAtom rawPort =
        equation588TaggedAtomEquivIdentity sequence atom :=
    rawAtomEqual
  have rawOwnerEqual' :
      (equation588CandidateRawIncidence sequence).lineOfEdge
          ((equation588CandidateRawIncidence sequence).portEdge rawPort) =
        equation588PushoutLineEquivIdentity sequence owner :=
    rawOwnerEqual
  have taggedAtomEqual :
      equation588TaggedPortAtom sequence taggedPort = atom := by
    have encodedAtomEqual :
        equation588TaggedAtomEquivIdentity sequence
            (equation588TaggedPortAtom sequence taggedPort) =
          equation588TaggedAtomEquivIdentity sequence atom := by
      have first :
          equation588TaggedAtomEquivIdentity sequence
              (equation588TaggedPortAtom sequence taggedPort) =
            (equation588CandidateRawIncidence sequence).portAtom
              (equation588CandidateRawPort taggedPort.1 taggedPort.2) := by
        rw [equation588CandidateRawPort_atom]
        rfl
      have second :
          (equation588CandidateRawIncidence sequence).portAtom
              (equation588CandidateRawPort taggedPort.1 taggedPort.2) =
            (equation588CandidateRawIncidence sequence).portAtom rawPort :=
        congrArg (equation588CandidateRawIncidence sequence).portAtom
          rawPortName
      exact first.trans (second.trans rawAtomEqual')
    exact (equation588TaggedAtomEquivIdentity sequence).injective
      encodedAtomEqual
  have sourceOwnerEqual :
      equation588PushoutLineMk sequence
          (equation588TaggedEdgeOwner sequence
            (equation588TaggedPortEdge sequence taggedPort)) = owner := by
    have encodedOwnerEqual :
        equation588PushoutLineEquivIdentity sequence
            (equation588PushoutLineMk sequence
              (equation588TaggedEdgeOwner sequence
                (equation588TaggedPortEdge sequence taggedPort))) =
          equation588PushoutLineEquivIdentity sequence owner := by
      have first :
          equation588PushoutLineEquivIdentity sequence
              (equation588PushoutLineMk sequence
                (equation588TaggedEdgeOwner sequence
                  (equation588TaggedPortEdge sequence taggedPort))) =
            (equation588CandidateRawIncidence sequence).lineOfEdge
              (equation588CandidateRawPortTargetEdge
                taggedPort.1 taggedPort.2) :=
        (equation588CandidateRawPortTargetEdge_owner
          taggedPort.1 taggedPort.2).symm
      have second :
          (equation588CandidateRawIncidence sequence).lineOfEdge
              (equation588CandidateRawPortTargetEdge
                taggedPort.1 taggedPort.2) =
            (equation588CandidateRawIncidence sequence).lineOfEdge
              ((equation588CandidateRawIncidence sequence).portEdge
                (equation588CandidateRawPort taggedPort.1 taggedPort.2)) := by
        rw [equation588CandidateRawPort_edge]
      have third :
          (equation588CandidateRawIncidence sequence).lineOfEdge
              ((equation588CandidateRawIncidence sequence).portEdge
                (equation588CandidateRawPort taggedPort.1 taggedPort.2)) =
            (equation588CandidateRawIncidence sequence).lineOfEdge
              ((equation588CandidateRawIncidence sequence).portEdge rawPort) := by
        rw [rawPortName]
      exact first.trans (second.trans (third.trans rawOwnerEqual'))
    exact (equation588PushoutLineEquivIdentity sequence).injective
      encodedOwnerEqual
  let occurrence : Equation588PushoutLineOccurrence sequence owner :=
    ⟨equation588TaggedEdgeOwner sequence
      (equation588TaggedPortEdge sequence taggedPort), sourceOwnerEqual⟩
  refine ⟨occurrence, ?_⟩
  exact congrArg Sigma.fst taggedAtomEqual

/-- Carrier-general form of the pointwise incidence recovery theorem.  Both
raw names are decoded only by the registered explicit equivalences. -/
theorem equation588CandidateRawAtomOnLine_exists_occurrence
    (rawAtom : (equation588CandidateRawIncidence sequence).Atom)
    (rawLine : (equation588CandidateRawIncidence sequence).Line)
    (onLine : (equation588CandidateRawIncidence sequence).AtomOnLine
      rawAtom rawLine) :
    ∃ occurrence : Equation588PushoutLineOccurrence sequence
        ((equation588PushoutLineEquivIdentity sequence).symm rawLine),
      occurrence.1.1 =
        ((equation588TaggedAtomEquivIdentity sequence).symm rawAtom).1 := by
  let atom := (equation588TaggedAtomEquivIdentity sequence).symm rawAtom
  let owner := (equation588PushoutLineEquivIdentity sequence).symm rawLine
  have atomName :
      equation588TaggedAtomEquivIdentity sequence atom = rawAtom :=
    (equation588TaggedAtomEquivIdentity sequence).apply_symm_apply rawAtom
  have ownerName :
      equation588PushoutLineEquivIdentity sequence owner = rawLine :=
    (equation588PushoutLineEquivIdentity sequence).apply_symm_apply rawLine
  have encodedOnLine :
      (equation588CandidateRawIncidence sequence).AtomOnLine
        (equation588TaggedAtomEquivIdentity sequence atom)
        (equation588PushoutLineEquivIdentity sequence owner) := by
    rw [atomName, ownerName]
    exact onLine
  exact equation588CandidateAtomOnLine_exists_occurrence sequence atom owner
    encodedOnLine

/-- Exact Definition 3.1(5c) lifespan compatibility for every candidate atom
lying on a candidate line.  The start and finish are the least and greatest
literal occurrences, including empty prefixes and suffixes. -/
theorem equation588CandidateLayerData_atomsWithinLifespans :
    (equation588CandidateLayerData sequence).AtomsWithinLifespans := by
  intro rawAtom rawLine onLine
  let atom := (equation588TaggedAtomEquivIdentity sequence).symm rawAtom
  let owner := (equation588PushoutLineEquivIdentity sequence).symm rawLine
  rcases equation588CandidateRawAtomOnLine_exists_occurrence sequence
      rawAtom rawLine onLine with ⟨occurrence, occurrencePiece⟩
  let index :=
    equation588PushoutLineOccurrenceEquivIndex sequence owner occurrence
  have firstOrder : equation588FirstOccurrenceIndex sequence owner ≤ index :=
    equation588FirstOccurrenceIndex_le sequence owner index
  have lastOrder : index ≤ equation588LastOccurrenceIndex sequence owner :=
    equation588LastOccurrenceIndex_ge sequence owner index
  constructor
  · change (equation588FirstOccurrenceIndex sequence owner).1.1 ≤ atom.1.1
    change (equation588FirstOccurrenceIndex sequence owner).1.1 ≤ index.1.1 at firstOrder
    rw [equation588PushoutLineOccurrenceEquivIndex_piece] at firstOrder
    exact firstOrder.trans_eq (congrArg Subtype.val occurrencePiece)
  · change (equation588CandidateFinishLayer sequence rawLine).Contains
      (equation588CandidateAtomLayer sequence rawAtom)
    unfold equation588CandidateFinishLayer equation588CandidateLastOccurrence
    dsimp only [owner] at lastOrder ⊢
    let lastOccurrence :=
      (equation588PushoutLineOccurrenceEquivIndex sequence
        ((equation588PushoutLineEquivIdentity sequence).symm rawLine)).symm
          (equation588LastOccurrenceIndex sequence
            ((equation588PushoutLineEquivIdentity sequence).symm rawLine))
    generalize finishEq :
        (sequence.pieces lastOccurrence.1.1).1.data.layers.finishLayer
          lastOccurrence.1.2 = finish
    cases finish with
    | physical sourceFinish =>
      simp only [FinishLayer.Contains]
      change atom.1.1 ≤ lastOccurrence.1.1.1
      change index.1.1 ≤
        (equation588LastOccurrenceIndex sequence owner).1.1 at lastOrder
      rw [equation588PushoutLineOccurrenceEquivIndex_piece] at lastOrder
      rw [equation588PushoutLineOccurrenceEquivIndex_symm_piece]
      exact (congrArg Subtype.val occurrencePiece).symm.trans_le lastOrder
    | rootSentinel =>
      simp only [FinishLayer.Contains]

/-- Candidate atom layers are literally the first component of the existing
dependent tagged-atom representation used by the parent classification. -/
theorem equation588CandidateAtomLayer_eq_parentPSigma_piece
    (rawAtom : (equation588CandidateRawIncidence sequence).Atom) :
    ((equation588CandidateLayerData sequence).atomLayer rawAtom).1 =
      (equation588CandidateRawAtomPSigma sequence rawAtom).fst.1 := by
  rfl

/-- Forget only the first-component order from the established dependent
lexicographic parent-step relation. -/
theorem equation588CandidateParentLex_piece_le
    {parent child : Equation588CandidateRawTaggedAtomPSigma sequence}
    (step : Equation588CandidateParentLex sequence parent child) :
    child.fst.1 ≤ parent.fst.1 := by
  cases step with
  | left parentPSigma childPSigma pieceStep =>
      exact Nat.le_of_lt pieceStep
  | right piece sourceStep =>
      exact le_rfl

/-- Exact Definition 3.1(5c) parent-layer monotonicity.  A surviving source
parent step stays in one piece; a compression parent step moves from its
lower child piece to its strictly later upper parent piece, as recorded by
the established dependent lexicographic classification. -/
theorem equation588CandidateLayerData_parentLayersMonotone :
    (equation588CandidateLayerData sequence).ParentLayersMonotone := by
  intro parent child parentStep
  rw [equation588CandidateAtomLayer_eq_parentPSigma_piece,
    equation588CandidateAtomLayer_eq_parentPSigma_piece]
  exact equation588CandidateParentLex_piece_le sequence
    (equation588CandidateRaw_parent_mapsToLex sequence parentStep)

/-- Complete layer-data well-formedness certificate for the candidate raw
incidence, containing exactly the two Definition 3.1(5c) obligations. -/
theorem equation588CandidateLayerData_wellFormed :
    (equation588CandidateLayerData sequence).WellFormed where
  parentLayersMonotone :=
    equation588CandidateLayerData_parentLayersMonotone sequence
  atomsWithinLifespans :=
    equation588CandidateLayerData_atomsWithinLifespans sequence

end

end Boltzmann.HardSphere
