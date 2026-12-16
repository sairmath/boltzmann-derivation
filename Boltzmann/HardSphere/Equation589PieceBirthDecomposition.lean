module

public import Boltzmann.HardSphere.Equation588ExactRegularPregluingData
public import Boltzmann.HardSphere.Equation588TaggedLinePushout

/-!
# Piece-birth decomposition in equation (5.89)

The second carrier identity in equation (5.89), printed page 58, writes the
particle lines of the merged molecule as the tagged disjoint union of
`p(M_k) \ H_{k - 1}` over the selected one-layer pieces, together with
`H_0`.  Before the equation-(5.88) incidence gluing exists, the exact left
carrier available in the library is the adjacent-interface line pushout.
This file proves the corresponding representation-level carrier equivalence.

The piece index and raw line identity are retained on every piece-birth
summand.  The `H_0` summand remains a literal natural-label subtype and is
mapped through the unique first-piece label pullback only at the pushout
boundary.  A structural first-appearance normalizer follows exactly the
adjacent interface equivalences toward smaller piece indices.  Consequently,
unrelated lines in different pieces are not identified merely because their
natural labels agree.

No cardinality identity is used to infer a termwise fact.  This file does not
construct a `RawIncidence`, glue edge or port carriers, turn interfaces into
bonds, construct the merged Definition-3.20 molecule, or prove equation
(5.88).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- The sequence projection used by the pregluing data. -/
abbrev Equation589PieceBirthSequence
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H) :=
  data.toEquation587ExactRegularRepresentativeSequence

/-- The tagged piece lines in `p(M_k) \ H_{k-1}`. -/
abbrev Equation589RetainedPieceLine
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H) :=
  Σ k : PositiveCumulantLayerIndex ell.1,
    {line : (data.pieces k).1.data.incidence.Line //
      (data.pieces k).1.labels line ∉
        data.roots (equation587PreviousRootIndex k)}

/-- The literal `H_0` boundary, deliberately not identified with a raw line. -/
abbrev Equation589InitialBoundaryLabel
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H) :=
  {label : ℕ // label ∈ data.roots (equation588ZeroRootIndex ell)}

/-- The source-exact tagged disjoint union on the right of the second
identity in equation (5.89). -/
abbrev Equation589PieceBirthCarrier
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H) :=
  Equation589RetainedPieceLine data ⊕
    Equation589InitialBoundaryLabel data

/-- Literal natural label on the tagged right-hand carrier. -/
def equation589PieceBirthCarrierLabel
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H) :
    Equation589PieceBirthCarrier data → ℕ
  | .inl retained => (data.pieces retained.1).1.labels retained.2.1
  | .inr initial => initial.1

/-- The displayed `H_0` lies in the literal label set of the first piece. -/
theorem equation589InitialBoundary_subset_firstPieceLabelSet
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H) :
    data.roots (equation588ZeroRootIndex ell) ⊆
      (data.pieces (equation588FirstPositiveLayer ell)).1.labels.labelSet := by
  rw [← equation588PreviousRootIndex_first_eq_zeroRootIndex ell]
  exact (Equation589PieceBirthSequence data).previousRoot_subset_labelSet
    (equation588FirstPositiveLayer ell)

/-- The exact first-piece raw line carrying one displayed `H_0` label. -/
def equation589InitialBoundaryLine
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (label : Equation589InitialBoundaryLabel data) :
    (data.pieces
      (equation588FirstPositiveLayer ell)).1.data.incidence.Line :=
  (((data.pieces (equation588FirstPositiveLayer ell)).1.labels.linesLabeledByEquiv
    (data.roots (equation588ZeroRootIndex ell))
    (equation589InitialBoundary_subset_firstPieceLabelSet data)).symm label).1

@[simp] theorem equation589InitialBoundaryLine_label
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (label : Equation589InitialBoundaryLabel data) :
    (data.pieces (equation588FirstPositiveLayer ell)).1.labels
        (equation589InitialBoundaryLine data label) =
      label.1 := by
  exact (data.pieces
    (equation588FirstPositiveLayer ell)).1.labels.linesLabeledByEquiv_symm_label
    (data.roots (equation588ZeroRootIndex ell))
    (equation589InitialBoundary_subset_firstPieceLabelSet data) label

/-- Inject the paper's tagged right-hand summands into the pregluing tagged
line carrier, preserving the piece tag on every retained summand. -/
def equation589PieceBirthCarrierTaggedLine
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H) :
    Equation589PieceBirthCarrier data →
      Equation588TaggedLine (Equation589PieceBirthSequence data)
  | .inl retained => ⟨retained.1, retained.2.1⟩
  | .inr initial =>
      ⟨equation588FirstPositiveLayer ell,
        equation589InitialBoundaryLine data initial⟩

@[simp] theorem equation589PieceBirthCarrierTaggedLine_retained
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (retained : Equation589RetainedPieceLine data) :
    equation589PieceBirthCarrierTaggedLine data (.inl retained) =
      ⟨retained.1, retained.2.1⟩ :=
  rfl

@[simp] theorem equation589PieceBirthCarrierTaggedLine_initial_layer
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (initial : Equation589InitialBoundaryLabel data) :
    (equation589PieceBirthCarrierTaggedLine data (.inr initial)).1 =
      equation588FirstPositiveLayer ell :=
  rfl

@[simp] theorem equation589PieceBirthCarrierTaggedLine_label
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (carrier : Equation589PieceBirthCarrier data) :
    equation588TaggedLineLabel (Equation589PieceBirthSequence data)
        (equation589PieceBirthCarrierTaggedLine data carrier) =
      equation589PieceBirthCarrierLabel data carrier := by
  cases carrier with
  | inl retained => rfl
  | inr initial =>
      exact equation589InitialBoundaryLine_label data initial

/-- Canonical projection of the tagged right-hand carrier into the exact
adjacent-interface pushout. -/
def equation589PieceBirthCarrierToPushoutLine
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H) :
    Equation589PieceBirthCarrier data →
      Equation588PushoutLine (Equation589PieceBirthSequence data) :=
  fun carrier => equation588PushoutLineMk (Equation589PieceBirthSequence data)
    (equation589PieceBirthCarrierTaggedLine data carrier)

@[simp] theorem equation589PieceBirthCarrierToPushoutLine_label
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (carrier : Equation589PieceBirthCarrier data) :
    equation588PushoutLineLabel (Equation589PieceBirthSequence data)
        (equation589PieceBirthCarrierToPushoutLine data carrier) =
      equation589PieceBirthCarrierLabel data carrier := by
  exact equation589PieceBirthCarrierTaggedLine_label data carrier

/-! ## Exact predecessor supplied by one adjacent interface -/

/-- The preceding positive piece index for a non-first piece. -/
def equation589PieceBirthPreviousPositiveLayer {ell : ℕ}
    (k : PositiveCumulantLayerIndex ell) (hk : k.1 ≠ 1) :
    PositiveCumulantLayerIndex ell :=
  ⟨k.1 - 1, Finset.mem_Icc.mpr ⟨by
    have hkLower := (Finset.mem_Icc.mp k.2).1
    omega
  , by
    have hkUpper := (Finset.mem_Icc.mp k.2).2
    omega⟩⟩

@[simp] theorem equation589PieceBirthPreviousPositiveLayer_value {ell : ℕ}
    (k : PositiveCumulantLayerIndex ell) (hk : k.1 ≠ 1) :
    (equation589PieceBirthPreviousPositiveLayer k hk).1 = k.1 - 1 :=
  rfl

theorem equation589PieceBirthPreviousPositiveLayer_succ {ell : ℕ}
    (k : PositiveCumulantLayerIndex ell) (hk : k.1 ≠ 1) :
    (equation589PieceBirthPreviousPositiveLayer k hk).1 + 1 = k.1 := by
  change k.1 - 1 + 1 = k.1
  have hkLower := (Finset.mem_Icc.mp k.2).1
  omega

theorem equation589PieceBirthPreviousCurrentRootIndex_eq {ell : ℕ}
    (k : PositiveCumulantLayerIndex ell) (hk : k.1 ≠ 1) :
    equation587CurrentRootIndex
        (equation589PieceBirthPreviousPositiveLayer k hk) =
      equation587PreviousRootIndex k := by
  exact equation587CurrentRootIndex_eq_previousRootIndex_of_succ
    (equation589PieceBirthPreviousPositiveLayer k hk) k
      (equation589PieceBirthPreviousPositiveLayer_succ k hk)

/-- A non-first tagged line whose label lies in `H_{k-1}` has the unique
predecessor root line supplied by the exact adjacent interface equivalence. -/
def equation589PieceBirthPredecessorRootLine
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (k : PositiveCumulantLayerIndex ell.1) (hk : k.1 ≠ 1)
    (line : (data.pieces k).1.data.incidence.Line)
    (hprevious : (data.pieces k).1.labels line ∈
      data.roots (equation587PreviousRootIndex k)) :
    RootLine
      (data.pieces (equation589PieceBirthPreviousPositiveLayer k hk)).1.data.layers :=
  let previous := equation589PieceBirthPreviousPositiveLayer k hk
  let hnext := equation589PieceBirthPreviousPositiveLayer_succ k hk
  let target : {target : (data.pieces k).1.data.incidence.Line //
      target ∈ (data.pieces k).1.labels.linesLabeledBy
        (data.roots (equation587CurrentRootIndex previous))} :=
    ⟨line, ((data.pieces k).1.labels.mem_linesLabeledBy _ line).mpr (by
      rw [equation589PieceBirthPreviousCurrentRootIndex_eq k hk]
      exact hprevious)⟩
  ((Equation589PieceBirthSequence data).interfaceLineEquiv
    previous k hnext).symm target

@[simp] theorem equation589PieceBirthPredecessorRootLine_label
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (k : PositiveCumulantLayerIndex ell.1) (hk : k.1 ≠ 1)
    (line : (data.pieces k).1.data.incidence.Line)
    (hprevious : (data.pieces k).1.labels line ∈
      data.roots (equation587PreviousRootIndex k)) :
    (data.pieces (equation589PieceBirthPreviousPositiveLayer k hk)).1.labels
        (equation589PieceBirthPredecessorRootLine data k hk line hprevious).1 =
      (data.pieces k).1.labels line := by
  let previous := equation589PieceBirthPreviousPositiveLayer k hk
  let hnext := equation589PieceBirthPreviousPositiveLayer_succ k hk
  let target : {target : (data.pieces k).1.data.incidence.Line //
      target ∈ (data.pieces k).1.labels.linesLabeledBy
        (data.roots (equation587CurrentRootIndex previous))} :=
    ⟨line, ((data.pieces k).1.labels.mem_linesLabeledBy _ line).mpr (by
      rw [equation589PieceBirthPreviousCurrentRootIndex_eq k hk]
      exact hprevious)⟩
  have hlabel := (Equation589PieceBirthSequence data).interfaceLineEquiv_label
    previous k hnext
      (((Equation589PieceBirthSequence data).interfaceLineEquiv
        previous k hnext).symm target)
  simpa [equation589PieceBirthPredecessorRootLine, previous, hnext, target] using
    hlabel.symm

/-- The predecessor and the displayed current line form exactly one
generator of the C194 pushout relation. -/
theorem equation589PieceBirthPredecessor_interfaceStep
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (k : PositiveCumulantLayerIndex ell.1) (hk : k.1 ≠ 1)
    (line : (data.pieces k).1.data.incidence.Line)
    (hprevious : (data.pieces k).1.labels line ∈
      data.roots (equation587PreviousRootIndex k)) :
    Equation588TaggedLineInterfaceStep (Equation589PieceBirthSequence data)
      ⟨equation589PieceBirthPreviousPositiveLayer k hk,
        (equation589PieceBirthPredecessorRootLine data k hk line hprevious).1⟩
      ⟨k, line⟩ := by
  let previous := equation589PieceBirthPreviousPositiveLayer k hk
  let hnext := equation589PieceBirthPreviousPositiveLayer_succ k hk
  let target : {target : (data.pieces k).1.data.incidence.Line //
      target ∈ (data.pieces k).1.labels.linesLabeledBy
        (data.roots (equation587CurrentRootIndex previous))} :=
    ⟨line, ((data.pieces k).1.labels.mem_linesLabeledBy _ line).mpr (by
      rw [equation589PieceBirthPreviousCurrentRootIndex_eq k hk]
      exact hprevious)⟩
  let predecessor :=
    ((Equation589PieceBirthSequence data).interfaceLineEquiv
      previous k hnext).symm target
  refine ⟨previous, k, hnext, predecessor, rfl, ?_⟩
  have himage := ((Equation589PieceBirthSequence data).interfaceLineEquiv
    previous k hnext).apply_symm_apply target
  have hraw :
      ((Equation589PieceBirthSequence data).interfaceLineEquiv
        previous k hnext predecessor).1 = line :=
    congrArg Subtype.val himage
  rw [hraw]

/-- Exact coverage obligation for the second carrier in (5.89): every
tagged source line is interface-equivalent to one displayed summand. -/
def Equation589PieceBirthComponentCoverage
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H) : Prop :=
  ∀ line : Equation588TaggedLine (Equation589PieceBirthSequence data),
    ∃ carrier : Equation589PieceBirthCarrier data,
      Relation.EqvGen
        (Equation588TaggedLineInterfaceStep (Equation589PieceBirthSequence data))
        (equation589PieceBirthCarrierTaggedLine data carrier) line

/-- Exact no-collision obligation: two displayed summands lie in the same
interface component only when their tagged disjoint-union identities agree. -/
def Equation589PieceBirthComponentKernel
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H) : Prop :=
  ∀ first second : Equation589PieceBirthCarrier data,
    Relation.EqvGen
        (Equation588TaggedLineInterfaceStep (Equation589PieceBirthSequence data))
        (equation589PieceBirthCarrierTaggedLine data first)
        (equation589PieceBirthCarrierTaggedLine data second) →
      first = second

/-- Coverage is forced by the existing exact interfaces.  The proof follows
the unique predecessor of a line carrying an `H_{k-1}` label and strictly
decreases the positive piece index; at the first piece it uses the literal
`H_0` pullback. -/
theorem equation589PieceBirthComponentCoverage
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H) :
    Equation589PieceBirthComponentCoverage data := by
  intro tagged
  rcases tagged with ⟨k, line⟩
  have hrec : ∀ n : ℕ,
      ∀ (current : PositiveCumulantLayerIndex ell.1), current.1 = n →
      ∀ currentLine : (data.pieces current).1.data.incidence.Line,
        ∃ carrier : Equation589PieceBirthCarrier data,
          Relation.EqvGen
            (Equation588TaggedLineInterfaceStep
              (Equation589PieceBirthSequence data))
            (equation589PieceBirthCarrierTaggedLine data carrier)
            ⟨current, currentLine⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro current hcurrentValue currentLine
        by_cases hprevious :
            (data.pieces current).1.labels currentLine ∈
              data.roots (equation587PreviousRootIndex current)
        · by_cases hfirst : current.1 = 1
          · have hcurrent : current = equation588FirstPositiveLayer ell :=
              Subtype.ext hfirst
            subst current
            let initial : Equation589InitialBoundaryLabel data :=
              ⟨(data.pieces (equation588FirstPositiveLayer ell)).1.labels
                  currentLine, by simpa using hprevious⟩
            have hraw : equation589InitialBoundaryLine data initial =
                currentLine := by
              apply (data.pieces
                (equation588FirstPositiveLayer ell)).1.labels.injective
              exact equation589InitialBoundaryLine_label data initial
            refine ⟨.inr initial, ?_⟩
            have htagged :
                equation589PieceBirthCarrierTaggedLine data (.inr initial) =
                  ⟨equation588FirstPositiveLayer ell, currentLine⟩ := by
              rw [equation589PieceBirthCarrierTaggedLine]
              rw [hraw]
            rw [htagged]
            exact Relation.EqvGen.refl _
          · let previous :=
              equation589PieceBirthPreviousPositiveLayer current hfirst
            let predecessor := equation589PieceBirthPredecessorRootLine data
              current hfirst currentLine hprevious
            have hlt : previous.1 < n := by
              dsimp [previous]
              rw [← hcurrentValue]
              have hcurrentLower := (Finset.mem_Icc.mp current.2).1
              omega
            obtain ⟨carrier, hcarrier⟩ :=
              ih previous.1 hlt previous rfl predecessor.1
            refine ⟨carrier, hcarrier.trans _ _ _ ?_⟩
            exact Relation.EqvGen.rel _ _
              (equation589PieceBirthPredecessor_interfaceStep data current
                hfirst currentLine hprevious)
        · refine ⟨.inl ⟨current, ⟨currentLine, hprevious⟩⟩, ?_⟩
          exact Relation.EqvGen.refl _
  exact hrec k.1 k rfl line

/-- Deterministic first-appearance normalization of an arbitrary tagged
piece line.  It recursively follows only the exact adjacent predecessor and
therefore never merges two lines merely because their natural labels agree. -/
def equation589NormalizeTaggedLineToBirth
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (tagged : Equation588TaggedLine (Equation589PieceBirthSequence data)) :
    Equation589PieceBirthCarrier data :=
  if hprevious :
      (data.pieces tagged.1).1.labels tagged.2 ∈
        data.roots (equation587PreviousRootIndex tagged.1) then
    if hfirst : tagged.1.1 = 1 then
      .inr ⟨(data.pieces tagged.1).1.labels tagged.2, by
        have hcurrent : tagged.1 = equation588FirstPositiveLayer ell :=
          Subtype.ext hfirst
        simpa [hcurrent] using hprevious⟩
    else
      equation589NormalizeTaggedLineToBirth data
        ⟨equation589PieceBirthPreviousPositiveLayer tagged.1 hfirst,
          (equation589PieceBirthPredecessorRootLine data tagged.1 hfirst
            tagged.2 hprevious).1⟩
  else
    .inl ⟨tagged.1, ⟨tagged.2, hprevious⟩⟩
termination_by tagged.1.1
decreasing_by
  change tagged.1.1 - 1 < tagged.1.1
  have hlower := (Finset.mem_Icc.mp tagged.1.2).1
  omega

@[simp] theorem equation589NormalizeTaggedLineToBirth_retained
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (retained : Equation589RetainedPieceLine data) :
    equation589NormalizeTaggedLineToBirth data
        (equation589PieceBirthCarrierTaggedLine data (.inl retained)) =
      .inl retained := by
  rcases retained with ⟨k, line, hprevious⟩
  simp [equation589NormalizeTaggedLineToBirth, hprevious,
    equation589PieceBirthCarrierTaggedLine]

@[simp] theorem equation589NormalizeTaggedLineToBirth_initial
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (initial : Equation589InitialBoundaryLabel data) :
    equation589NormalizeTaggedLineToBirth data
        (equation589PieceBirthCarrierTaggedLine data (.inr initial)) =
      .inr initial := by
  change equation589NormalizeTaggedLineToBirth data
      ⟨equation588FirstPositiveLayer ell,
        equation589InitialBoundaryLine data initial⟩ = .inr initial
  rw [equation589NormalizeTaggedLineToBirth]
  have hlabel := equation589InitialBoundaryLine_label data initial
  have hprevious :
      (data.pieces (equation588FirstPositiveLayer ell)).1.labels
          (equation589InitialBoundaryLine data initial) ∈
        data.roots
          (equation587PreviousRootIndex
            (equation588FirstPositiveLayer ell)) := by
    rw [equation588PreviousRootIndex_first_eq_zeroRootIndex]
    rw [hlabel]
    exact initial.2
  rw [dite_eq_left hprevious]
  simp only [equation588FirstPositiveLayer_value, dite_true]
  apply congrArg Sum.inr
  apply Subtype.ext
  exact hlabel

@[simp] theorem equation589NormalizeTaggedLineToBirth_canonical
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (carrier : Equation589PieceBirthCarrier data) :
    equation589NormalizeTaggedLineToBirth data
        (equation589PieceBirthCarrierTaggedLine data carrier) = carrier := by
  cases carrier with
  | inl retained =>
      exact equation589NormalizeTaggedLineToBirth_retained data retained
  | inr initial =>
      exact equation589NormalizeTaggedLineToBirth_initial data initial

theorem equation589NormalizeTaggedLineToBirth_of_previous
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (k : PositiveCumulantLayerIndex ell.1) (hk : k.1 ≠ 1)
    (line : (data.pieces k).1.data.incidence.Line)
    (hprevious : (data.pieces k).1.labels line ∈
      data.roots (equation587PreviousRootIndex k)) :
    equation589NormalizeTaggedLineToBirth data ⟨k, line⟩ =
      equation589NormalizeTaggedLineToBirth data
        ⟨equation589PieceBirthPreviousPositiveLayer k hk,
          (equation589PieceBirthPredecessorRootLine data k hk line hprevious).1⟩ := by
  rw [equation589NormalizeTaggedLineToBirth]
  simp [hprevious, hk]

/-- The right member of every displayed interface carries a label in the
literal preceding root set. -/
theorem equation589PieceBirthInterfaceTarget_mem_previousRoot
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (current next : PositiveCumulantLayerIndex ell.1)
    (hnext : current.1 + 1 = next.1)
    (line : RootLine (data.pieces current).1.data.layers) :
    (data.pieces next).1.labels
        ((Equation589PieceBirthSequence data).interfaceLineEquiv
          current next hnext line).1 ∈
      data.roots (equation587PreviousRootIndex next) := by
  have hrootLabel : (data.pieces current).1.labels line.1 ∈
      (data.pieces current).1.labels.rootLabelSet
        (data.pieces current).1.data.layers :=
    ((data.pieces current).1.labels.mem_rootLabelSet
    (data.pieces current).1.data.layers _).mpr
      ⟨line.1, line.2, rfl⟩
  have hcurrent : (data.pieces current).1.labels line.1 ∈
      data.roots (equation587CurrentRootIndex current) :=
    Eq.mp (congrArg
      (fun labels : Finset ℕ =>
        (data.pieces current).1.labels line.1 ∈ labels)
      ((Equation589PieceBirthSequence data).piece_rootLabelSet_eq current))
      hrootLabel
  rw [← equation587CurrentRootIndex_eq_previousRootIndex_of_succ
    current next hnext]
  rw [(Equation589PieceBirthSequence data).interfaceLineEquiv_label
    current next hnext line]
  exact hcurrent

/-- First-appearance normalization is invariant under one exact adjacent
interface generator. -/
theorem Equation588TaggedLineInterfaceStep.normalizeToBirth_eq
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {data : Equation588ExactRegularPregluingData parameters ell H}
    {first second : Equation588TaggedLine (Equation589PieceBirthSequence data)}
    (hstep : Equation588TaggedLineInterfaceStep
      (Equation589PieceBirthSequence data) first second) :
    equation589NormalizeTaggedLineToBirth data first =
      equation589NormalizeTaggedLineToBirth data second := by
  rcases hstep with ⟨current, next, hnext, line, rfl, rfl⟩
  let target := (Equation589PieceBirthSequence data).interfaceLineEquiv
    current next hnext line
  have hprevious : (data.pieces next).1.labels target.1 ∈
      data.roots (equation587PreviousRootIndex next) :=
    equation589PieceBirthInterfaceTarget_mem_previousRoot data
      current next hnext line
  have hnotFirst : next.1 ≠ 1 := by
    have hcurrentLower := (Finset.mem_Icc.mp current.2).1
    omega
  rw [equation589NormalizeTaggedLineToBirth_of_previous data next
    hnotFirst target.1 hprevious]
  have hindex : equation589PieceBirthPreviousPositiveLayer next hnotFirst =
      current := by
    apply Subtype.ext
    change next.1 - 1 = current.1
    omega
  have htagged :
      (⟨equation589PieceBirthPreviousPositiveLayer next hnotFirst,
        (equation589PieceBirthPredecessorRootLine data next hnotFirst
          target.1 hprevious).1⟩ :
        Equation588TaggedLine (Equation589PieceBirthSequence data)) =
      ⟨current, line.1⟩ := by
    cases hindex
    have hprelabel := equation589PieceBirthPredecessorRootLine_label data
      next hnotFirst target.1 hprevious
    have hinterface :=
      (Equation589PieceBirthSequence data).interfaceLineEquiv_label
        (equation589PieceBirthPreviousPositiveLayer next hnotFirst)
          next hnext line
    have hraw :
        (equation589PieceBirthPredecessorRootLine data next hnotFirst
          target.1 hprevious).1 = line.1 :=
      (data.pieces
        (equation589PieceBirthPreviousPositiveLayer next hnotFirst)).1.labels.injective
        (hprelabel.trans hinterface)
    rw [hraw]
  rw [htagged]

/-- First-appearance normalization is invariant under the entire generated
adjacent-interface equivalence relation. -/
theorem equation589TaggedLineEqv_normalizeToBirth_eq
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {data : Equation588ExactRegularPregluingData parameters ell H}
    {first second : Equation588TaggedLine (Equation589PieceBirthSequence data)}
    (hsame : Relation.EqvGen
      (Equation588TaggedLineInterfaceStep (Equation589PieceBirthSequence data))
        first second) :
    equation589NormalizeTaggedLineToBirth data first =
      equation589NormalizeTaggedLineToBirth data second := by
  induction hsame with
  | rel _ _ hstep => exact hstep.normalizeToBirth_eq
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ihfirst ihsecond => exact ihfirst.trans ihsecond

/-- The exact component kernel follows from structural first-appearance
normalization; no global injectivity of natural labels is assumed. -/
theorem equation589PieceBirthComponentKernel
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H) :
    Equation589PieceBirthComponentKernel data := by
  intro first second hsame
  have hnormalize := equation589TaggedLineEqv_normalizeToBirth_eq
    (data := data) hsame
  simpa using hnormalize

/-- The normal form selected by the recursive first-appearance map lies in
the same generated interface component as the original tagged line. -/
theorem equation589NormalizeTaggedLineToBirth_spec
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (line : Equation588TaggedLine (Equation589PieceBirthSequence data)) :
    Relation.EqvGen
        (Equation588TaggedLineInterfaceStep (Equation589PieceBirthSequence data))
        (equation589PieceBirthCarrierTaggedLine data
          (equation589NormalizeTaggedLineToBirth data line)) line := by
  obtain ⟨carrier, hcarrier⟩ := equation589PieceBirthComponentCoverage data line
  have hnormalize := equation589TaggedLineEqv_normalizeToBirth_eq
    (data := data) hcarrier
  have hcarrier_eq : carrier = equation589NormalizeTaggedLineToBirth data line := by
    simpa using hnormalize
  simpa [hcarrier_eq] using hcarrier

theorem equation589PieceBirthCarrierToPushoutLine_injective
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H) :
    Function.Injective (equation589PieceBirthCarrierToPushoutLine data) := by
  intro first second heq
  apply equation589PieceBirthComponentKernel data first second
  exact (equation588PushoutLineMk_eq_iff
    (Equation589PieceBirthSequence data) _ _).mp heq

theorem equation589PieceBirthCarrierToPushoutLine_surjective
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H) :
    Function.Surjective (equation589PieceBirthCarrierToPushoutLine data) := by
  intro target
  refine Quotient.inductionOn target ?_
  intro line
  obtain ⟨carrier, hcarrier⟩ :=
    equation589PieceBirthComponentCoverage data line
  refine ⟨carrier, ?_⟩
  exact (equation588PushoutLineMk_eq_iff
    (Equation589PieceBirthSequence data) _ _).mpr hcarrier

/-- The unconditional representation-level equivalence for the second
carrier identity in equation (5.89). -/
def equation589PieceBirthCarrierEquivPushoutLine
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H) :
    Equation589PieceBirthCarrier data ≃
      Equation588PushoutLine (Equation589PieceBirthSequence data) :=
  Equiv.ofBijective (equation589PieceBirthCarrierToPushoutLine data)
    ⟨equation589PieceBirthCarrierToPushoutLine_injective data,
      equation589PieceBirthCarrierToPushoutLine_surjective data⟩

/-- Paper-facing orientation from the abstract pregluing line carrier to the
piece-birth disjoint union. -/
def equation589PushoutLineEquivPieceBirthCarrier
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H) :
    Equation588PushoutLine (Equation589PieceBirthSequence data) ≃
      Equation589PieceBirthCarrier data :=
  (equation589PieceBirthCarrierEquivPushoutLine data).symm

@[simp] theorem equation589PieceBirthCarrierEquivPushoutLine_apply
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (carrier : Equation589PieceBirthCarrier data) :
    equation589PieceBirthCarrierEquivPushoutLine data carrier =
      equation589PieceBirthCarrierToPushoutLine data carrier :=
  rfl

/-- A retained summand keeps its literal piece owner and raw line identity. -/
@[simp] theorem equation589PieceBirthCarrierEquivPushoutLine_retained
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (retained : Equation589RetainedPieceLine data) :
    equation589PieceBirthCarrierEquivPushoutLine data (.inl retained) =
      equation588PushoutLineMk (Equation589PieceBirthSequence data)
        ⟨retained.1, retained.2.1⟩ :=
  rfl

/-- An `H_0` summand uses precisely its canonical first-piece pullback line. -/
@[simp] theorem equation589PieceBirthCarrierEquivPushoutLine_initial
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (initial : Equation589InitialBoundaryLabel data) :
    equation589PieceBirthCarrierEquivPushoutLine data (.inr initial) =
      equation588PushoutLineMk (Equation589PieceBirthSequence data)
        ⟨equation588FirstPositiveLayer ell,
          equation589InitialBoundaryLine data initial⟩ :=
  rfl

/-- Forward carrier transport preserves the literal natural label pointwise. -/
@[simp] theorem equation589PieceBirthCarrierEquivPushoutLine_label
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (carrier : Equation589PieceBirthCarrier data) :
    equation588PushoutLineLabel (Equation589PieceBirthSequence data)
        (equation589PieceBirthCarrierEquivPushoutLine data carrier) =
      equation589PieceBirthCarrierLabel data carrier :=
  equation589PieceBirthCarrierToPushoutLine_label data carrier

/-- Inverse transport selects a birth whose canonical pushout projection is
exactly the original abstract line. -/
theorem equation589PushoutLineEquivPieceBirthCarrier_projection
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (line : Equation588PushoutLine (Equation589PieceBirthSequence data)) :
    equation589PieceBirthCarrierToPushoutLine data
        (equation589PushoutLineEquivPieceBirthCarrier data line) = line :=
  (equation589PieceBirthCarrierEquivPushoutLine data).apply_symm_apply line

/-- On a concrete quotient constructor, inverse transport is the structural
first-appearance normalizer. -/
@[simp] theorem equation589PushoutLineEquivPieceBirthCarrier_mk
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (line : Equation588TaggedLine (Equation589PieceBirthSequence data)) :
    equation589PushoutLineEquivPieceBirthCarrier data
        (equation588PushoutLineMk (Equation589PieceBirthSequence data) line) =
      equation589NormalizeTaggedLineToBirth data line := by
  let equivalence := equation589PieceBirthCarrierEquivPushoutLine data
  have hquotient :
      equation588PushoutLineMk (Equation589PieceBirthSequence data)
          (equation589PieceBirthCarrierTaggedLine data
            (equation589NormalizeTaggedLineToBirth data line)) =
        equation588PushoutLineMk (Equation589PieceBirthSequence data) line :=
    (equation588PushoutLineMk_eq_iff
      (Equation589PieceBirthSequence data) _ _).mpr
        (equation589NormalizeTaggedLineToBirth_spec data line)
  change equivalence.symm
      (equation588PushoutLineMk (Equation589PieceBirthSequence data) line) =
    equation589NormalizeTaggedLineToBirth data line
  calc
    equivalence.symm
        (equation588PushoutLineMk (Equation589PieceBirthSequence data) line) =
      equivalence.symm
        (equation588PushoutLineMk (Equation589PieceBirthSequence data)
          (equation589PieceBirthCarrierTaggedLine data
            (equation589NormalizeTaggedLineToBirth data line))) := by
        rw [hquotient]
    _ = equation589NormalizeTaggedLineToBirth data line :=
      equivalence.symm_apply_apply _

/-- Inverse carrier transport also preserves the literal natural label. -/
theorem equation589PushoutLineEquivPieceBirthCarrier_label
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (line : Equation588PushoutLine (Equation589PieceBirthSequence data)) :
    equation589PieceBirthCarrierLabel data
        (equation589PushoutLineEquivPieceBirthCarrier data line) =
      equation588PushoutLineLabel (Equation589PieceBirthSequence data) line := by
  let equivalence := equation589PieceBirthCarrierEquivPushoutLine data
  have hlabel := equation589PieceBirthCarrierToPushoutLine_label data
    (equivalence.symm line)
  change equation589PieceBirthCarrierLabel data (equivalence.symm line) =
    equation588PushoutLineLabel (Equation589PieceBirthSequence data) line
  calc
    equation589PieceBirthCarrierLabel data (equivalence.symm line) =
        equation588PushoutLineLabel (Equation589PieceBirthSequence data)
          (equation589PieceBirthCarrierToPushoutLine data
            (equivalence.symm line)) := hlabel.symm
    _ = equation588PushoutLineLabel
        (Equation589PieceBirthSequence data) line := by
      rw [show equation589PieceBirthCarrierToPushoutLine data
          (equivalence.symm line) = line from equivalence.apply_symm_apply line]

/-- Inverse transport recovers each retained owner and raw line from its
canonical pushout image. -/
@[simp] theorem equation589PushoutLineEquivPieceBirthCarrier_retained
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (retained : Equation589RetainedPieceLine data) :
    equation589PushoutLineEquivPieceBirthCarrier data
        (equation588PushoutLineMk (Equation589PieceBirthSequence data)
          ⟨retained.1, retained.2.1⟩) =
      .inl retained :=
  (equation589PieceBirthCarrierEquivPushoutLine data).symm_apply_apply
    (.inl retained)

/-- Inverse transport recovers each literal `H_0` label from the pushout
image of its canonical first-piece pullback. -/
@[simp] theorem equation589PushoutLineEquivPieceBirthCarrier_initial
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (initial : Equation589InitialBoundaryLabel data) :
    equation589PushoutLineEquivPieceBirthCarrier data
        (equation588PushoutLineMk (Equation589PieceBirthSequence data)
          ⟨equation588FirstPositiveLayer ell,
            equation589InitialBoundaryLine data initial⟩) =
      .inr initial :=
  (equation589PieceBirthCarrierEquivPushoutLine data).symm_apply_apply
    (.inr initial)

end

end Boltzmann.HardSphere
