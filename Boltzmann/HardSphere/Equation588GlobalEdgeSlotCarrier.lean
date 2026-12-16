module

public import Boltzmann.HardSphere.Equation588MaximalEmptyGapIndex

/-!
# Global edge-slot carrier for equation (5.88)

This file packages the unconditional finite carrier on which the edge data of
the equation-(5.88) pushout must eventually be defined.  For every exact
pushout line it retains precisely three kinds of slots:

* literal source edges on nonempty occurrences, except the two source ends
  consumed by a consecutive-nonempty compression;
* one bond slot for every maximal gap between consecutive nonempty occurrence
  indices, including an adjacent nonempty/nonempty pair with empty strict
  interior;
* one empty-end slot for a pushout line all of whose occurrences are empty.

Thus empty prefix, suffix, and interior source edges are not final slots.  The
all-empty branch retains one singleton empty end rather than any chosen list
of its literal empty occurrences.  The explicit maximal-gap/compression
equivalence remains the representation bridge for the bond branch.

The carrier, its owner and edge-form functions, and the globally injective
selection of the two source ports of every compression bond are established
here.  No total source-port redirection and no `RawIncidence` are constructed.
In particular, this file makes no edge-arity, line-path, layer, link, or
molecule-well-formedness claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
namespace Section15StructuralEngine

open Boltzmann.Molecule

noncomputable section

/-! ## Global maximal-gap bond branch -/

/-- One global compression-bond slot for every pushout line and every maximal
gap between consecutive nonempty occurrence indices on that line. -/
abbrev Equation588GlobalCompressionBond
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :=
  Σ owner : Equation588PushoutLine sequence,
    Equation588MaximalEmptyGapIndex sequence owner

/-- Explicit global enumeration by nonterminal nonempty occurrence indices.
An adjacent nonempty/nonempty pair is included: its maximal gap has no empty
strict-interior witness, but it is still the image of its lower index. -/
def equation588GlobalNonterminalNonemptyIndexEquivCompressionBond
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :
    (Σ owner : Equation588PushoutLine sequence,
      Equation588PushoutLineNonterminalNonemptyIndex sequence owner) ≃
      Equation588GlobalCompressionBond sequence where
  toFun index :=
    ⟨index.1,
      equation588NonterminalNonemptyIndexEquivMaximalEmptyGapIndex
        sequence index.1 index.2⟩
  invFun bond :=
    ⟨bond.1,
      (equation588NonterminalNonemptyIndexEquivMaximalEmptyGapIndex
        sequence bond.1).symm bond.2⟩
  left_inv index := by
    rcases index with ⟨owner, lower⟩
    apply Sigma.ext
    · rfl
    · exact heq_of_eq
        ((equation588NonterminalNonemptyIndexEquivMaximalEmptyGapIndex
          sequence owner).left_inv lower)
  right_inv bond := by
    rcases bond with ⟨owner, gap⟩
    apply Sigma.ext
    · rfl
    · exact heq_of_eq
        ((equation588NonterminalNonemptyIndexEquivMaximalEmptyGapIndex
          sequence owner).right_inv gap)

/-- Explicit global representation bridge from maximal index gaps to the
existing occurrence-carrier compression structure. -/
def equation588GlobalCompressionBondEquivLocal
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :
    Equation588GlobalCompressionBond sequence ≃
      Σ owner : Equation588PushoutLine sequence,
        Equation588MaximalEmptyRunCompression sequence owner where
  toFun bond :=
    ⟨bond.1, equation588MaximalEmptyGapToCompression
      sequence bond.1 bond.2⟩
  invFun bond :=
    ⟨bond.1, equation588CompressionToMaximalEmptyGap
      sequence bond.1 bond.2⟩
  left_inv bond := by
    rcases bond with ⟨owner, gap⟩
    apply Sigma.ext
    · rfl
    · exact heq_of_eq
        ((equation588MaximalEmptyGapEquivCompression
          sequence owner).left_inv gap)
  right_inv bond := by
    rcases bond with ⟨owner, run⟩
    apply Sigma.ext
    · rfl
    · exact heq_of_eq
        ((equation588MaximalEmptyGapEquivCompression
          sequence owner).right_inv run)

/-- The occurrence-carrier compression represented by a global bond slot. -/
def equation588GlobalCompressionBondRun
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (bond : Equation588GlobalCompressionBond sequence) :
    Equation588MaximalEmptyRunCompression sequence bond.1 :=
  equation588MaximalEmptyGapToCompression sequence bond.1 bond.2

/-- Exact source occurrence carrying a tagged source edge. -/
def equation588TaggedEdgeOccurrence
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (edge : Equation588TaggedEdge sequence) :
    Equation588PushoutLineOccurrence sequence
      (equation588PushoutLineMk sequence
        (equation588TaggedEdgeOwner sequence edge)) :=
  ⟨equation588TaggedEdgeOwner sequence edge, rfl⟩

/-- A literal occurrence top edge has exactly that occurrence's tagged-line
owner. -/
@[simp] theorem equation588TaggedEdgeOwner_occurrenceTopEdge
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {owner : Equation588PushoutLine sequence}
    (occurrence : Equation588PushoutLineOccurrence sequence owner) :
    equation588TaggedEdgeOwner sequence
        (equation588PushoutLineOccurrenceTopEdge occurrence) =
      occurrence.1 := by
  apply Sigma.ext
  · rfl
  · exact heq_of_eq
      ((sequence.pieces occurrence.1.1).1.wellFormed.lineEndWellFormed
        |>.lineOfEdge_topEndOf occurrence.1.2)

/-- A literal occurrence bottom edge has exactly that occurrence's
tagged-line owner. -/
@[simp] theorem equation588TaggedEdgeOwner_occurrenceBottomEdge
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {owner : Equation588PushoutLine sequence}
    (occurrence : Equation588PushoutLineOccurrence sequence owner) :
    equation588TaggedEdgeOwner sequence
        (equation588PushoutLineOccurrenceBottomEdge occurrence) =
      occurrence.1 := by
  apply Sigma.ext
  · rfl
  · exact heq_of_eq
      ((sequence.pieces occurrence.1.1).1.wellFormed.lineEndWellFormed
        |>.lineOfEdge_bottomEndOf occurrence.1.2)

/-- The exact tagged source endpoint edge consumed by a global compression
bond, indexed by its endpoint role. -/
def equation588GlobalCompressionBoundaryEdgeByRole
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (bond : Equation588GlobalCompressionBond sequence) :
    Equation588MatchedEndRoleTag → Equation588TaggedEdge sequence
  | .leftTop => equation588PushoutLineOccurrenceTopEdge
      (equation588GlobalCompressionBondRun bond).lower
  | .rightBottom => equation588PushoutLineOccurrenceBottomEdge
      (equation588GlobalCompressionBondRun bond).upper

/-- The lower source endpoint of a global compression bond has the bond's
pushout-line owner. -/
@[simp] theorem equation588GlobalCompressionBoundaryEdgeByRole_leftTop_owner
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (bond : Equation588GlobalCompressionBond sequence) :
    equation588PushoutLineMk sequence
        (equation588TaggedEdgeOwner sequence
          (equation588GlobalCompressionBoundaryEdgeByRole
            bond .leftTop)) =
      bond.1 := by
  rw [equation588GlobalCompressionBoundaryEdgeByRole,
    equation588TaggedEdgeOwner_occurrenceTopEdge]
  exact (equation588GlobalCompressionBondRun bond).lower.2

/-- The upper source endpoint of a global compression bond has the bond's
pushout-line owner. -/
@[simp] theorem equation588GlobalCompressionBoundaryEdgeByRole_rightBottom_owner
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (bond : Equation588GlobalCompressionBond sequence) :
    equation588PushoutLineMk sequence
        (equation588TaggedEdgeOwner sequence
          (equation588GlobalCompressionBoundaryEdgeByRole
            bond .rightBottom)) =
      bond.1 := by
  rw [equation588GlobalCompressionBoundaryEdgeByRole,
    equation588TaggedEdgeOwner_occurrenceBottomEdge]
  exact (equation588GlobalCompressionBondRun bond).upper.2

/-! ## Global role-tagged source-port injection -/

/-- Globally role-tagged compression-bond endpoints. -/
abbrev Equation588GlobalCompressionBoundaryRole
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :=
  Equation588GlobalCompressionBond sequence ×
    Equation588MatchedEndRoleTag

/-- Exact selected source port for a globally role-tagged compression bond. -/
def equation588GlobalCompressionBoundaryPort
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (boundary : Equation588GlobalCompressionBoundaryRole sequence) :
    Equation588TaggedPort sequence :=
  equation588MaximalEmptyRunCompressionPortByRole
    (equation588GlobalCompressionBondRun boundary.1) boundary.2

/-- The selected source port lies on the exact endpoint edge named by its
global bond role. -/
@[simp] theorem equation588GlobalCompressionBoundaryPort_edge
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (boundary : Equation588GlobalCompressionBoundaryRole sequence) :
    equation588TaggedPortEdge sequence
        (equation588GlobalCompressionBoundaryPort boundary) =
      equation588GlobalCompressionBoundaryEdgeByRole
        boundary.1 boundary.2 := by
  cases boundary with
  | mk bond role =>
      cases role <;>
        exact equation588MaximalEmptyRunCompressionPortByRole_edge
          (equation588GlobalCompressionBondRun bond) _

/-- The selected source port has the exact side prescribed by its global
bond role. -/
@[simp] theorem equation588GlobalCompressionBoundaryPort_side
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (boundary : Equation588GlobalCompressionBoundaryRole sequence) :
    equation588TaggedPortSide sequence
        (equation588GlobalCompressionBoundaryPort boundary) =
      match boundary.2 with
      | .leftTop => .top
      | .rightBottom => .bottom := by
  exact equation588MaximalEmptyRunCompressionPortByRole_side
    (equation588GlobalCompressionBondRun boundary.1) boundary.2

/-- A global compression bond is determined by the literal tagged line of
its lower source occurrence. -/
theorem equation588GlobalCompressionBond_eq_of_lower_line_eq
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (first second : Equation588GlobalCompressionBond sequence)
    (lowerLineEq :
      (equation588GlobalCompressionBondRun first).lower.1 =
        (equation588GlobalCompressionBondRun second).lower.1) :
    first = second := by
  rcases first with ⟨firstOwner, firstGap⟩
  rcases second with ⟨secondOwner, secondGap⟩
  have ownerEq : firstOwner = secondOwner := by
    calc
      firstOwner = equation588PushoutLineMk sequence
          (equation588MaximalEmptyGapToCompression
            sequence firstOwner firstGap).lower.1 :=
        (equation588MaximalEmptyGapToCompression
          sequence firstOwner firstGap).lower.2.symm
      _ = equation588PushoutLineMk sequence
          (equation588MaximalEmptyGapToCompression
            sequence secondOwner secondGap).lower.1 :=
        congrArg (equation588PushoutLineMk sequence) lowerLineEq
      _ = secondOwner :=
        (equation588MaximalEmptyGapToCompression
          sequence secondOwner secondGap).lower.2
  subst secondOwner
  have lowerOccurrenceEq :
      (equation588MaximalEmptyGapToCompression
          sequence firstOwner firstGap).lower =
        (equation588MaximalEmptyGapToCompression
          sequence firstOwner secondGap).lower :=
    Subtype.ext lowerLineEq
  have lowerIndexEq : firstGap.lower = secondGap.lower := by
    have mapped := congrArg
      (equation588PushoutLineOccurrenceEquivIndex sequence firstOwner)
      lowerOccurrenceEq
    simpa using mapped
  have gapEq : firstGap = secondGap :=
    equation588MaximalEmptyGap_unique_of_lower_eq
      (Equation588PushoutLineOccurrenceIndexIsNonempty
        sequence firstOwner) firstGap secondGap lowerIndexEq
  exact Sigma.ext (by rfl) (heq_of_eq gapEq)

/-- A global compression bond is determined by the literal tagged line of
its upper source occurrence. -/
theorem equation588GlobalCompressionBond_eq_of_upper_line_eq
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (first second : Equation588GlobalCompressionBond sequence)
    (upperLineEq :
      (equation588GlobalCompressionBondRun first).upper.1 =
        (equation588GlobalCompressionBondRun second).upper.1) :
    first = second := by
  rcases first with ⟨firstOwner, firstGap⟩
  rcases second with ⟨secondOwner, secondGap⟩
  have ownerEq : firstOwner = secondOwner := by
    calc
      firstOwner = equation588PushoutLineMk sequence
          (equation588MaximalEmptyGapToCompression
            sequence firstOwner firstGap).upper.1 :=
        (equation588MaximalEmptyGapToCompression
          sequence firstOwner firstGap).upper.2.symm
      _ = equation588PushoutLineMk sequence
          (equation588MaximalEmptyGapToCompression
            sequence secondOwner secondGap).upper.1 :=
        congrArg (equation588PushoutLineMk sequence) upperLineEq
      _ = secondOwner :=
        (equation588MaximalEmptyGapToCompression
          sequence secondOwner secondGap).upper.2
  subst secondOwner
  have upperOccurrenceEq :
      (equation588MaximalEmptyGapToCompression
          sequence firstOwner firstGap).upper =
        (equation588MaximalEmptyGapToCompression
          sequence firstOwner secondGap).upper :=
    Subtype.ext upperLineEq
  have upperIndexEq : firstGap.upper = secondGap.upper := by
    have mapped := congrArg
      (equation588PushoutLineOccurrenceEquivIndex sequence firstOwner)
      upperOccurrenceEq
    simpa using mapped
  have gapEq : firstGap = secondGap :=
    equation588MaximalEmptyGap_unique_of_upper_eq
      (Equation588PushoutLineOccurrenceIndexIsNonempty
        sequence firstOwner) firstGap secondGap upperIndexEq
  exact Sigma.ext (by rfl) (heq_of_eq gapEq)

/-- Across all pushout lines and all consecutive nonempty gaps, each endpoint
role selects a distinct literal tagged source port. -/
theorem equation588GlobalCompressionBoundaryPort_injective
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H} :
    Function.Injective
      (@equation588GlobalCompressionBoundaryPort
        parameters ell H sequence) := by
  rintro ⟨firstBond, firstRole⟩ ⟨secondBond, secondRole⟩ equal
  cases firstRole with
  | leftTop =>
      cases secondRole with
      | leftTop =>
          have edgesEqual := congrArg
            (equation588TaggedPortEdge sequence) equal
          rw [equation588GlobalCompressionBoundaryPort_edge,
            equation588GlobalCompressionBoundaryPort_edge] at edgesEqual
          have linesEqual := congrArg
            (equation588TaggedEdgeOwner sequence) edgesEqual
          simp only [equation588GlobalCompressionBoundaryEdgeByRole,
            equation588TaggedEdgeOwner_occurrenceTopEdge] at linesEqual
          have bondsEqual :=
            equation588GlobalCompressionBond_eq_of_lower_line_eq
              firstBond secondBond linesEqual
          subst secondBond
          rfl
      | rightBottom =>
          have sidesEqual := congrArg
            (equation588TaggedPortSide sequence) equal
          rw [equation588GlobalCompressionBoundaryPort_side,
            equation588GlobalCompressionBoundaryPort_side] at sidesEqual
          exact False.elim (Side.noConfusion sidesEqual)
  | rightBottom =>
      cases secondRole with
      | leftTop =>
          have sidesEqual := congrArg
            (equation588TaggedPortSide sequence) equal
          rw [equation588GlobalCompressionBoundaryPort_side,
            equation588GlobalCompressionBoundaryPort_side] at sidesEqual
          exact False.elim (Side.noConfusion sidesEqual)
      | rightBottom =>
          have edgesEqual := congrArg
            (equation588TaggedPortEdge sequence) equal
          rw [equation588GlobalCompressionBoundaryPort_edge,
            equation588GlobalCompressionBoundaryPort_edge] at edgesEqual
          have linesEqual := congrArg
            (equation588TaggedEdgeOwner sequence) edgesEqual
          simp only [equation588GlobalCompressionBoundaryEdgeByRole,
            equation588TaggedEdgeOwner_occurrenceBottomEdge] at linesEqual
          have bondsEqual :=
            equation588GlobalCompressionBond_eq_of_upper_line_eq
              firstBond secondBond linesEqual
          subst secondBond
          rfl

/-! ## Exact unconditional edge-slot carrier -/

/-- A source edge is consumed exactly when it is one boundary endpoint of a
global compression bond. -/
def Equation588TaggedEdgeConsumed
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (edge : Equation588TaggedEdge sequence) : Prop :=
  ∃ (bond : Equation588GlobalCompressionBond sequence)
      (role : Equation588MatchedEndRoleTag),
    equation588GlobalCompressionBoundaryEdgeByRole bond role = edge

/-- A literal source edge survives exactly when its source occurrence is
nonempty and it is not an endpoint consumed by a compression bond. -/
def Equation588TaggedEdgeSurvives
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (edge : Equation588TaggedEdge sequence) : Prop :=
  ¬ Equation588PushoutLineOccurrenceIsEmpty
      (equation588TaggedEdgeOccurrence sequence edge) ∧
    ¬ Equation588TaggedEdgeConsumed edge

/-- Literal tagged source edges retained in the final slot carrier. -/
abbrev Equation588SurvivingTaggedEdge
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :=
  {edge : Equation588TaggedEdge sequence //
    Equation588TaggedEdgeSurvives edge}

/-- Exact three-way final edge-slot carrier: a surviving literal source edge,
a global consecutive-nonempty compression bond, or one retained empty end for
an all-empty pushout line. -/
abbrev Equation588GlobalEdgeSlot
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :=
  Equation588SurvivingTaggedEdge sequence ⊕
    (Equation588GlobalCompressionBond sequence ⊕
      Equation588AllEmptyPushoutLine sequence)

noncomputable instance equation588GlobalCompressionBondFintype
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :
    Fintype (Equation588GlobalCompressionBond sequence) :=
  Fintype.ofFinite _

noncomputable instance equation588SurvivingTaggedEdgeFintype
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :
    Fintype (Equation588SurvivingTaggedEdge sequence) :=
  Fintype.ofFinite _

noncomputable instance equation588AllEmptyPushoutLineFintype
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :
    Fintype (Equation588AllEmptyPushoutLine sequence) :=
  Fintype.ofFinite _

noncomputable instance equation588GlobalEdgeSlotFintype
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :
    Fintype (Equation588GlobalEdgeSlot sequence) :=
  Fintype.ofFinite _

/-- Explicit finite implementation bridge for the exact global edge-slot
carrier. -/
def equation588GlobalEdgeSlotEquivIdentity
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :
    Equation588GlobalEdgeSlot sequence ≃
      Identity .edge
        (Fintype.card (Equation588GlobalEdgeSlot sequence)) :=
  (Fintype.equivFin (Equation588GlobalEdgeSlot sequence)).trans
    Identity.equivFin.symm

/-- Pushout-line owner of every exact global edge slot. -/
def equation588GlobalEdgeSlotOwner
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :
    Equation588GlobalEdgeSlot sequence → Equation588PushoutLine sequence
  | .inl edge => equation588PushoutLineMk sequence
      (equation588TaggedEdgeOwner sequence edge.1)
  | .inr (.inl bond) => bond.1
  | .inr (.inr line) => line.1

@[simp] theorem equation588GlobalEdgeSlotOwner_source
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (edge : Equation588SurvivingTaggedEdge sequence) :
    equation588GlobalEdgeSlotOwner sequence (Sum.inl edge) =
      equation588PushoutLineMk sequence
        (equation588TaggedEdgeOwner sequence edge.1) :=
  rfl

@[simp] theorem equation588GlobalEdgeSlotOwner_bond
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (bond : Equation588GlobalCompressionBond sequence) :
    equation588GlobalEdgeSlotOwner sequence (Sum.inr (Sum.inl bond)) =
      bond.1 :=
  rfl

@[simp] theorem equation588GlobalEdgeSlotOwner_allEmpty
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (line : Equation588AllEmptyPushoutLine sequence) :
    equation588GlobalEdgeSlotOwner sequence (Sum.inr (Sum.inr line)) =
      line.1 :=
  rfl

/-- Exact candidate edge form on each global slot.  This does not assert any
incidence arity or construct a total port assignment. -/
def equation588GlobalEdgeSlotForm
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :
    Equation588GlobalEdgeSlot sequence → EdgeForm
  | .inl edge => equation588TaggedEdgeForm sequence edge.1
  | .inr (.inl _) => .bond
  | .inr (.inr _) => .emptyEnd

@[simp] theorem equation588GlobalEdgeSlotForm_source
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (edge : Equation588SurvivingTaggedEdge sequence) :
    equation588GlobalEdgeSlotForm sequence (Sum.inl edge) =
      equation588TaggedEdgeForm sequence edge.1 :=
  rfl

@[simp] theorem equation588GlobalEdgeSlotForm_bond
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (bond : Equation588GlobalCompressionBond sequence) :
    equation588GlobalEdgeSlotForm sequence (Sum.inr (Sum.inl bond)) =
      .bond :=
  rfl

@[simp] theorem equation588GlobalEdgeSlotForm_allEmpty
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (line : Equation588AllEmptyPushoutLine sequence) :
    equation588GlobalEdgeSlotForm sequence (Sum.inr (Sum.inr line)) =
      .emptyEnd :=
  rfl

/-- Every literal source edge is either retained, consumed by a compression
bond, or belongs to an empty source occurrence.  This is a pointwise logical
partition statement and does not use a cardinality identity. -/
theorem equation588TaggedEdge_survives_or_consumed_or_empty
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (edge : Equation588TaggedEdge sequence) :
    Equation588TaggedEdgeSurvives edge ∨
      Equation588TaggedEdgeConsumed edge ∨
      Equation588PushoutLineOccurrenceIsEmpty
        (equation588TaggedEdgeOccurrence sequence edge) := by
  by_cases empty : Equation588PushoutLineOccurrenceIsEmpty
      (equation588TaggedEdgeOccurrence sequence edge)
  · exact Or.inr (Or.inr empty)
  · by_cases consumed : Equation588TaggedEdgeConsumed edge
    · exact Or.inr (Or.inl consumed)
    · exact Or.inl ⟨empty, consumed⟩

end

end Section15StructuralEngine

/-! Compatibility API: original regular types and computational entry points
are retained; their proofs and implementation reuse the structural engine. -/

open Boltzmann.Molecule

noncomputable instance equation588AllEmptyPushoutLineFintype :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          Fintype.{0}
            (@Equation588AllEmptyPushoutLine parameters ell H
              sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588AllEmptyPushoutLineFintype parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588GlobalCompressionBond :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.Equation588GlobalCompressionBond parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable instance equation588GlobalCompressionBondFintype :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          Fintype.{0}
            (@Equation588GlobalCompressionBond parameters ell H
              sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588GlobalCompressionBondFintype parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588GlobalCompressionBondEquivLocal :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          Equiv.{1, 1}
            (@Equation588GlobalCompressionBond parameters ell H
              sequence)
            (Sigma.{0, 0}
              fun
                (owner :
                  @Equation588PushoutLine parameters ell H
                    sequence) =>
              @Equation588MaximalEmptyRunCompression parameters ell H
                sequence owner) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588GlobalCompressionBondEquivLocal parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588GlobalCompressionBondRun :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          (bond :
              @Equation588GlobalCompressionBond parameters ell H
                sequence) →
            @Equation588MaximalEmptyRunCompression parameters ell H
              sequence
              (Sigma.fst.{0, 0} bond) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588GlobalCompressionBondRun parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588GlobalCompressionBond_eq_of_lower_line_eq :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (first second :
      @Equation588GlobalCompressionBond parameters ell H
        sequence),
    Eq.{1}
        (Subtype.val.{1}
          (@Equation588MaximalEmptyRunCompression.lower parameters ell H
            sequence
            (Sigma.fst.{0, 0} first)
            (@equation588GlobalCompressionBondRun parameters ell H
              sequence first)))
        (Subtype.val.{1}
          (@Equation588MaximalEmptyRunCompression.lower parameters ell H
            sequence
            (Sigma.fst.{0, 0} second)
            (@equation588GlobalCompressionBondRun parameters ell H
              sequence second))) →
      Eq.{1} first second :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588GlobalCompressionBond_eq_of_lower_line_eq parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588GlobalCompressionBond_eq_of_upper_line_eq :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (first second :
      @Equation588GlobalCompressionBond parameters ell H
        sequence),
    Eq.{1}
        (Subtype.val.{1}
          (@Equation588MaximalEmptyRunCompression.upper parameters ell H
            sequence
            (Sigma.fst.{0, 0} first)
            (@equation588GlobalCompressionBondRun parameters ell H
              sequence first)))
        (Subtype.val.{1}
          (@Equation588MaximalEmptyRunCompression.upper parameters ell H
            sequence
            (Sigma.fst.{0, 0} second)
            (@equation588GlobalCompressionBondRun parameters ell H
              sequence second))) →
      Eq.{1} first second :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588GlobalCompressionBond_eq_of_upper_line_eq parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588GlobalCompressionBoundaryEdgeByRole :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          @Equation588GlobalCompressionBond parameters ell H
              sequence →
            Equation588MatchedEndRoleTag →
              @Equation588TaggedEdge parameters ell H
                sequence :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588GlobalCompressionBoundaryEdgeByRole parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588GlobalCompressionBoundaryEdgeByRole_leftTop_owner :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (bond :
      @Equation588GlobalCompressionBond parameters ell H
        sequence),
    Eq.{1}
      (@equation588PushoutLineMk parameters ell H
        sequence
        (@equation588TaggedEdgeOwner parameters ell H
          sequence
          (@equation588GlobalCompressionBoundaryEdgeByRole parameters ell H
            sequence bond
            Equation588MatchedEndRoleTag.leftTop)))
      (Sigma.fst.{0, 0} bond) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588GlobalCompressionBoundaryEdgeByRole_leftTop_owner parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588GlobalCompressionBoundaryEdgeByRole_rightBottom_owner :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (bond :
      @Equation588GlobalCompressionBond parameters ell H
        sequence),
    Eq.{1}
      (@equation588PushoutLineMk parameters ell H
        sequence
        (@equation588TaggedEdgeOwner parameters ell H
          sequence
          (@equation588GlobalCompressionBoundaryEdgeByRole parameters ell H
            sequence bond
            Equation588MatchedEndRoleTag.rightBottom)))
      (Sigma.fst.{0, 0} bond) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588GlobalCompressionBoundaryEdgeByRole_rightBottom_owner parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588GlobalCompressionBoundaryRole :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.Equation588GlobalCompressionBoundaryRole parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588GlobalCompressionBoundaryPort :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          @Equation588GlobalCompressionBoundaryRole parameters ell H
              sequence →
            @Equation588TaggedPort parameters ell H
              sequence :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588GlobalCompressionBoundaryPort parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588GlobalCompressionBoundaryPort_edge :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (boundary :
      @Equation588GlobalCompressionBoundaryRole parameters ell H
        sequence),
    Eq.{1}
      (@equation588TaggedPortEdge parameters ell H
        sequence
        (@equation588GlobalCompressionBoundaryPort parameters ell H
          sequence boundary))
      (@equation588GlobalCompressionBoundaryEdgeByRole parameters ell H
        sequence (Prod.fst.{0, 0} boundary)
        (Prod.snd.{0, 0} boundary)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588GlobalCompressionBoundaryPort_edge parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588GlobalCompressionBoundaryPort_injective :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H},
    Function.Injective.{1, 1}
      (@equation588GlobalCompressionBoundaryPort parameters ell H
        sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588GlobalCompressionBoundaryPort_injective parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588GlobalCompressionBoundaryPort_side :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (boundary :
      Equation588GlobalCompressionBoundaryRole
        sequence),
    Eq.{1}
      (equation588TaggedPortSide
        sequence
        (equation588GlobalCompressionBoundaryPort boundary))
      (match Prod.snd.{0, 0} boundary with
      | Equation588MatchedEndRoleTag.leftTop => Side.top
      | Equation588MatchedEndRoleTag.rightBottom => Side.bottom) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588GlobalCompressionBoundaryPort_side parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588GlobalEdgeSlot :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.Equation588GlobalEdgeSlot parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable instance equation588GlobalEdgeSlotFintype :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          Fintype.{0}
            (@Equation588GlobalEdgeSlot parameters ell H
              sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588GlobalEdgeSlotFintype parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588GlobalEdgeSlotEquivIdentity :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          Equiv.{1, 1}
            (@Equation588GlobalEdgeSlot parameters ell H
              sequence)
            (Identity CarrierKind.edge
              (Fintype.card.{0}
                (@Equation588GlobalEdgeSlot parameters ell H
                  sequence))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588GlobalEdgeSlotEquivIdentity parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588GlobalEdgeSlotForm :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          @Equation588GlobalEdgeSlot parameters ell H
              sequence →
            EdgeForm :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588GlobalEdgeSlotForm parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588GlobalEdgeSlotForm_allEmpty :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (line :
      @Equation588AllEmptyPushoutLine parameters ell H
        sequence),
    Eq.{1}
      (@equation588GlobalEdgeSlotForm parameters ell H
        sequence
        (Sum.inr.{0, 0} (Sum.inr.{0, 0} line)))
      EdgeForm.emptyEnd :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588GlobalEdgeSlotForm_allEmpty parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588GlobalEdgeSlotForm_bond :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (bond :
      @Equation588GlobalCompressionBond parameters ell H
        sequence),
    Eq.{1}
      (@equation588GlobalEdgeSlotForm parameters ell H
        sequence
        (Sum.inr.{0, 0} (Sum.inl.{0, 0} bond)))
      EdgeForm.bond :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588GlobalEdgeSlotForm_bond parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588GlobalEdgeSlotOwner :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          @Equation588GlobalEdgeSlot parameters ell H
              sequence →
            @Equation588PushoutLine parameters ell H
              sequence :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588GlobalEdgeSlotOwner parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588GlobalEdgeSlotOwner_allEmpty :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (line :
      @Equation588AllEmptyPushoutLine parameters ell H
        sequence),
    Eq.{1}
      (@equation588GlobalEdgeSlotOwner parameters ell H
        sequence
        (Sum.inr.{0, 0} (Sum.inr.{0, 0} line)))
      (Subtype.val.{1} line) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588GlobalEdgeSlotOwner_allEmpty parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588GlobalEdgeSlotOwner_bond :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (bond :
      @Equation588GlobalCompressionBond parameters ell H
        sequence),
    Eq.{1}
      (@equation588GlobalEdgeSlotOwner parameters ell H
        sequence
        (Sum.inr.{0, 0} (Sum.inl.{0, 0} bond)))
      (Sigma.fst.{0, 0} bond) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588GlobalEdgeSlotOwner_bond parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588GlobalNonterminalNonemptyIndexEquivCompressionBond :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          Equiv.{1, 1}
            (Sigma.{0, 0}
              fun
                (owner :
                  @Equation588PushoutLine parameters ell H
                    sequence) =>
              @Equation588PushoutLineNonterminalNonemptyIndex parameters ell H
                sequence owner)
            (@Equation588GlobalCompressionBond parameters ell H
              sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588GlobalNonterminalNonemptyIndexEquivCompressionBond parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588SurvivingTaggedEdge :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.Equation588SurvivingTaggedEdge parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable instance equation588SurvivingTaggedEdgeFintype :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          Fintype.{0}
            (@Equation588SurvivingTaggedEdge parameters ell H
              sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588SurvivingTaggedEdgeFintype parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588GlobalEdgeSlotForm_source :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (edge :
      @Equation588SurvivingTaggedEdge parameters ell H
        sequence),
    Eq.{1}
      (@equation588GlobalEdgeSlotForm parameters ell H
        sequence (Sum.inl.{0, 0} edge))
      (@equation588TaggedEdgeForm parameters ell H
        sequence (Subtype.val.{1} edge)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588GlobalEdgeSlotForm_source parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588GlobalEdgeSlotOwner_source :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (edge :
      @Equation588SurvivingTaggedEdge parameters ell H
        sequence),
    Eq.{1}
      (@equation588GlobalEdgeSlotOwner parameters ell H
        sequence (Sum.inl.{0, 0} edge))
      (@equation588PushoutLineMk parameters ell H
        sequence
        (@equation588TaggedEdgeOwner parameters ell H
          sequence (Subtype.val.{1} edge))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588GlobalEdgeSlotOwner_source parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588TaggedEdgeConsumed :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          @Equation588TaggedEdge parameters ell H
              sequence →
            Prop :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588TaggedEdgeConsumed parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588TaggedEdgeOccurrence :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (edge :
              @Equation588TaggedEdge parameters ell H
                sequence) →
            @Equation588PushoutLineOccurrence parameters ell H
              sequence
              (@equation588PushoutLineMk parameters ell H
                sequence
                (@equation588TaggedEdgeOwner parameters ell H
                  sequence edge)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588TaggedEdgeOccurrence parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588TaggedEdgeOwner_occurrenceBottomEdge :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {owner :
      @Equation588PushoutLine parameters ell H
        sequence}
    (occurrence :
      @Equation588PushoutLineOccurrence parameters ell H
        sequence owner),
    Eq.{1}
      (@equation588TaggedEdgeOwner parameters ell H
        sequence
        (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
          sequence owner occurrence))
      (Subtype.val.{1} occurrence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588TaggedEdgeOwner_occurrenceBottomEdge parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588TaggedEdgeOwner_occurrenceTopEdge :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {owner :
      @Equation588PushoutLine parameters ell H
        sequence}
    (occurrence :
      @Equation588PushoutLineOccurrence parameters ell H
        sequence owner),
    Eq.{1}
      (@equation588TaggedEdgeOwner parameters ell H
        sequence
        (@equation588PushoutLineOccurrenceTopEdge parameters ell H
          sequence owner occurrence))
      (Subtype.val.{1} occurrence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588TaggedEdgeOwner_occurrenceTopEdge parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588TaggedEdgeSurvives :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          @Equation588TaggedEdge parameters ell H
              sequence →
            Prop :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588TaggedEdgeSurvives parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588TaggedEdge_survives_or_consumed_or_empty :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (edge :
      @Equation588TaggedEdge parameters ell H
        sequence),
    @Equation588TaggedEdgeSurvives parameters ell H
        sequence edge ∨
      @Equation588TaggedEdgeConsumed parameters ell H
          sequence edge ∨
        @Equation588PushoutLineOccurrenceIsEmpty parameters ell H
          sequence
          (@equation588PushoutLineMk parameters ell H
            sequence
            (@equation588TaggedEdgeOwner parameters ell H
              sequence edge))
          (@equation588TaggedEdgeOccurrence parameters ell H
            sequence edge) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588TaggedEdge_survives_or_consumed_or_empty parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

end Boltzmann.HardSphere
