module

public import Boltzmann.HardSphere.Section5Equation588StructuralClassEquiv
public import Boltzmann.HardSphere.Equation588InitialForestRealizationCharacterization

/-!
# Independently selected literal initial forests in the native (5.87) index

Source: the separate initial-forest sum in (5.87), printed page 57, the
full-support forest after (5.71), page 54, and merge (5.88), pages 57--58,
arXiv:2408.07818v3. This domain selects an actual literal forest L before
gluing and requires its complete endpoint-pair realization on the selected
first piece. It is independent of candidate construction. Forest uniqueness
proves exactly one literal L for each admissible structural first piece.

The coherent relation is still specified by actual piece maps/interfaces,
not by equality of outputs. This identifies the literal initial-forest part
of the native source index; it does NOT yet identify the independently
normalized piece-class summation or prove its operator weights invariant.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5Equation588
open Boltzmann.Molecule
noncomputable section

/-- A literal source sequence with its independently selected forest L.
All structural conditions remain explicit and no label kernel is assumed. -/
structure LiteralInitialForestIndex (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (H : Finset ℕ)
    extends Equation587ExactRegularRepresentativeSequence parameters ell H where
  forest : Equation571InitialForestSummand (roots (equation588ZeroRootIndex ell))
  realizes : forest.Realizes (pieces (equation588FirstPositiveLayer ell)).1
  consumedFree : ∀ piece : PositiveCumulantLayerIndex ell.1,
    ∀ edge : (pieces piece).1.data.incidence.Edge,
      Equation588TaggedEdgeConsumed
        (sequence := toEquation587ExactRegularRepresentativeSequence) ⟨piece, edge⟩ →
      (pieces piece).1.data.incidence.edgeForm edge = .nonemptyEnd .free
  rootCaps : ∀ piece : PositiveCumulantLayerIndex ell.1,
    (roots (equation587CurrentRootIndex piece)).card ≤ parameters.A piece.1

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

namespace LiteralInitialForestIndex

/-- Literal forest data derive both the actual support and the bottom forest. -/
def toConsumedFree (input : LiteralInitialForestIndex parameters ell H) :
    ConsumedFreeIndex parameters ell H where
  toEquation588ExactRegularPregluingData :=
    equation588PregluingDataOfLiteralInitialForest
      input.toEquation587ExactRegularRepresentativeSequence input.forest input.realizes
  consumedFree := input.consumedFree
  rootCaps := input.rootCaps
  initialForest := input.forest.bottomInitialLinkGraphIsForest_of_realizes
    (input.pieces (equation588FirstPositiveLayer ell)).1 input.realizes
      (equation588Piece_singleLayerAt input.toEquation587ExactRegularRepresentativeSequence
        (equation588FirstPositiveLayer ell)).1

/-- The actual canonical literal forest, not a newly assumed existence. -/
def ofConsumedFree (input : ConsumedFreeIndex parameters ell H) :
    LiteralInitialForestIndex parameters ell H where
  toEquation587ExactRegularRepresentativeSequence := input.sequence
  forest := (equation571InitialForestRealizationOfSupportAndBottomForest
    (input.roots (equation588ZeroRootIndex ell))
    (input.pieces (equation588FirstPositiveLayer ell)).1
    (equation588Piece_singleLayerAt input.sequence (equation588FirstPositiveLayer ell)).1
    input.firstInitialLinkLabelSet_eq input.initialForest).1
  realizes := (equation571InitialForestRealizationOfSupportAndBottomForest
    (input.roots (equation588ZeroRootIndex ell))
    (input.pieces (equation588FirstPositiveLayer ell)).1
    (equation588Piece_singleLayerAt input.sequence (equation588FirstPositiveLayer ell)).1
    input.firstInitialLinkLabelSet_eq input.initialForest).2
  consumedFree := input.consumedFree
  rootCaps := input.rootCaps

/-- Equality of actual sequence data and actual literal forests determines
the whole input; the remaining fields are propositions. -/
theorem ext {source target : LiteralInitialForestIndex parameters ell H}
    (sequenceEq : source.toEquation587ExactRegularRepresentativeSequence =
      target.toEquation587ExactRegularRepresentativeSequence)
    (forestEq : HEq source.forest target.forest) : source = target := by
  cases source
  cases target
  cases sequenceEq
  cases forestEq
  rfl

theorem toConsumedFree_ofConsumedFree (input : ConsumedFreeIndex parameters ell H) :
    (ofConsumedFree input).toConsumedFree = input := by
  cases input
  rfl

/-- No extra forest multiplicity is introduced: the literal realization is
unique for this SAME first piece and SAME H0. -/
theorem ofConsumedFree_toConsumedFree (input : LiteralInitialForestIndex parameters ell H) :
    ofConsumedFree input.toConsumedFree = input := by
  apply ext (source := ofConsumedFree input.toConsumedFree) (target := input) rfl
  apply heq_of_eq
  exact Equation571InitialForestSummand.eq_of_realizes
    (input.pieces (equation588FirstPositiveLayer ell)).1
    (ofConsumedFree input.toConsumedFree).forest input.forest
    (ofConsumedFree input.toConsumedFree).realizes input.realizes

/-- A genuine raw source equivalence, including the independently selected L. -/
def equivConsumedFree :
    LiteralInitialForestIndex parameters ell H ≃ ConsumedFreeIndex parameters ell H where
  toFun := toConsumedFree
  invFun := ofConsumedFree
  left_inv := ofConsumedFree_toConsumedFree
  right_inv := toConsumedFree_ofConsumedFree

/-- The exact literal forest fiber has one element, not an unexplained
normalization factor or a proof-irrelevant forest placeholder. -/
abbrev forestFiberUnique (input : ConsumedFreeIndex parameters ell H) :
    Unique {forest : Equation571InitialForestSummand
      (input.roots (equation588ZeroRootIndex ell)) //
      forest.Realizes (input.pieces (equation588FirstPositiveLayer ell)).1} where
  default := ⟨(ofConsumedFree input).forest, (ofConsumedFree input).realizes⟩
  uniq _ := (Equation571InitialForestSummand.realization_subsingleton _ _).allEq _ _

/-- The relation is the independently defined coherent piece/interface
relation; no glued molecule or candidate equality occurs in it. -/
def setoid : Setoid (LiteralInitialForestIndex parameters ell H) :=
  Setoid.comap (fun input => input.toEquation587ExactRegularRepresentativeSequence) coherentSetoid

abbrev Class (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (H : Finset ℕ) :=
  Quotient (setoid (parameters := parameters) (ell := ell) (H := H))

/-- Taking coherent classes commutes with the exact forest-data equivalence. -/
def classEquivConsumedFree :
    Class parameters ell H ≃ ConsumedFreeIndex.Class parameters ell H :=
  Quotient.congr equivConsumedFree (fun _ _ => Iff.rfl)

/-- The literal-L coherent source classes genuinely cover and separate
the original exact-F classes over the SAME terminal H. This is still the
native coherent domain, not a claim of the full weighted printed sum. -/
def classEquivRootFiber : Class parameters ell H ≃
    Proposition325SourceExactFRootFiber parameters ell H :=
  classEquivConsumedFree.trans ConsumedFreeIndex.classEquivRootFiber

end LiteralInitialForestIndex
end
end Boltzmann.HardSphere.Section5Equation588
