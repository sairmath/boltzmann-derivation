module

public import Boltzmann.HardSphere.Definition57OneLayerDisjointUnionRealization

/-!
# Equation (5.14) at the literal coproduct, and the grouping law of (5.59)

Locked source: arXiv:2408.07818v3, Definition 5.7(2b) and Remark 5.8, printed
page 41, and Part 2 of the proof of Proposition 5.16, printed page 52.

Definition 5.7(2) is explicit that the artificial operator `(S o 1)^Pen_M` is
never used through its construction: "The exact definition is very complicated
and can be found in (5.29) (which is never used in the rest of this paper); in
the proof we will only rely on its several natural properties".  Remark 5.8
repeats this.  Equation (5.14) is one of those properties, namely that the
operator of a disconnected union is the ordered composition of the operators of
its summands.

`PenroseMolecules.lean` states (5.14) at an abstract predicate
`Definition57DisconnectedUnionRealizationBoundary`, with the caveat that "an
arbitrary predicate is not claimed to have the printed semantics".  This file
removes that caveat by instantiating the predicate with the genuine finite
coproduct `LabeledMolecule.disjointUnion`, through
`definition57OneLayerDisjointUnion`.

This realizes the carrier predicate only. Every operator grouping theorem
below still assumes the operator law `h514`; no actual Penrose family is
proved to satisfy (5.14), and no actual paper singles/retained decomposition
is constructed from the source molecule here.

It then proves the algebraic step that Part 2 of the proof of Proposition 5.16
performs, where equation (5.59)
`(S o 1)^Pen_{M_l} = prod_{r not in H_l} (S o 1)^Pen_{M_l(r)} o (S o 1)^Pen_{M'_l}`
is justified with the single phrase "by (5.14)": splitting the decomposition
list into the discarded single components followed by the retained molecule
turns (5.14) into that composition, with no commutativity and no further
property of the operator family.

Deliberate restrictions.  The literal predicate is not closed under labeled
molecule isomorphism.  Closing it that way would make (5.14) imply full
iso-invariance of `(S o 1)^Pen`, which is strictly stronger than the paper's
(5.15), where invariance is claimed only for relabelings preserving the order
of particle labels within each component.  Nothing here constructs the operator
family itself, proves (5.12), (5.13) or (5.15), converts the operator identity
into a pointwise product of component factors, or proves (5.58), (5.60) or
Proposition 5.16.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

/-- Literal iterated disconnected union of one-layer labeled molecules.

Each step is the genuine coproduct `definition57OneLayerDisjointUnion` of the
head summand with the union of the tail, so an inhabitant of
`Definition57IsLiteralDisjointUnion M parts` exhibits `M` itself as the
canonical additive coproduct carrier of `parts`, in the printed order.  No
isomorphism is inserted at any step. -/
inductive Definition57IsLiteralDisjointUnion {ell : ℕ} :
    Definition57OneLayerMolecule ell →
      List (Definition57OneLayerMolecule ell) → Prop
  | single (M : Definition57OneLayerMolecule ell) :
      Definition57IsLiteralDisjointUnion M [M]
  | cons (head tailUnion : Definition57OneLayerMolecule ell)
      (tail : List (Definition57OneLayerMolecule ell))
      (labelsDisjoint : Disjoint head.molecule.labels.labelSet
        tailUnion.molecule.labels.labelSet)
      (htail : Definition57IsLiteralDisjointUnion tailUnion tail) :
      Definition57IsLiteralDisjointUnion
        (definition57OneLayerDisjointUnion head tailUnion labelsDisjoint)
        (head :: tail)

/-- The genuine semantics for the equation-(5.14) realization boundary. -/
def definition57LiteralDisconnectedUnion (ell : ℕ) :
    Definition57DisconnectedUnionRealizationBoundary ell :=
  Definition57IsLiteralDisjointUnion

theorem definition57LiteralDisconnectedUnion_iff {ell : ℕ}
    (M : Definition57OneLayerMolecule ell)
    (parts : List (Definition57OneLayerMolecule ell)) :
    definition57LiteralDisconnectedUnion ell M parts ↔
      Definition57IsLiteralDisjointUnion M parts := Iff.rfl

namespace Definition57IsLiteralDisjointUnion

variable {ell : ℕ}

/-- A decomposition list is never empty, so the degenerate reading of (5.14)
that would force the operator to be the identity is unreachable. -/
theorem ne_nil {M : Definition57OneLayerMolecule ell}
    {parts : List (Definition57OneLayerMolecule ell)}
    (h : Definition57IsLiteralDisjointUnion M parts) : parts ≠ [] := by
  cases h <;> simp

/-- The coproduct carrier really is additive: the union's particle line count
is the sum of the summand line counts.  This is the faithfulness check that an
arbitrary boundary predicate cannot supply. -/
theorem lineCount_eq {M : Definition57OneLayerMolecule ell}
    {parts : List (Definition57OneLayerMolecule ell)}
    (h : Definition57IsLiteralDisjointUnion M parts) :
    M.molecule.data.incidence.lineCount =
      (parts.map fun part => part.molecule.data.incidence.lineCount).sum := by
  induction h with
  | single M => simp
  | cons head tailUnion tail labelsDisjoint htail ih =>
      rw [List.map_cons, List.sum_cons, ← ih]
      simp [MoleculeData.disjointUnionData]

/-- The same additivity for atoms. -/
theorem atomCount_eq {M : Definition57OneLayerMolecule ell}
    {parts : List (Definition57OneLayerMolecule ell)}
    (h : Definition57IsLiteralDisjointUnion M parts) :
    M.molecule.data.incidence.atomCount =
      (parts.map fun part => part.molecule.data.incidence.atomCount).sum := by
  induction h with
  | single M => simp
  | cons head tailUnion tail labelsDisjoint htail ih =>
      rw [List.map_cons, List.sum_cons, ← ih]
      simp [MoleculeData.disjointUnionData]

end Definition57IsLiteralDisjointUnion

/-- Every molecule is the one-summand literal union of itself. -/
theorem definition57IsLiteralDisjointUnion_self {ell : ℕ}
    (M : Definition57OneLayerMolecule ell) :
    Definition57IsLiteralDisjointUnion M [M] :=
  .single M

/-- The genuine binary coproduct of two label-disjoint one-layer molecules is
their literal two-summand union, in the printed order. -/
theorem definition57IsLiteralDisjointUnion_pair {ell : ℕ}
    (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet) :
    Definition57IsLiteralDisjointUnion
      (definition57OneLayerDisjointUnion left right labelsDisjoint)
      [left, right] :=
  .cons left right [right] labelsDisjoint
    (definition57IsLiteralDisjointUnion_self right)

/-! ## The grouping law that Part 2 of Proposition 5.16 calls "by (5.14)" -/

variable {ell : ℕ} {X : Type*}
  {penrose : Definition57OneLayerMolecule ell → Definition57LinearOperator X}
  {IsDisconnectedUnion : Definition57DisconnectedUnionRealizationBoundary ell}

/-- Splitting a decomposition list at any point splits equation (5.14) into
two ordered blocks.  Only the concatenation law for ordered composition is
used, so no two operators are commuted. -/
theorem definition57Equation514_append
    (h514 : Definition57Equation514AtRealizationBoundary penrose
      IsDisconnectedUnion)
    (M : Definition57OneLayerMolecule ell)
    (first second : List (Definition57OneLayerMolecule ell))
    (hM : IsDisconnectedUnion M (first ++ second)) :
    penrose M =
      (definition57ComposeOperators (first.map penrose)).comp
        (definition57ComposeOperators (second.map penrose)) := by
  rw [h514 M _ hM, List.map_append, definition57ComposeOperators_append]

/-- **Equation (5.59).**  If the molecule is the literal disconnected union of
the discarded single components, in order, followed by the retained molecule,
then its Penrose operator is the ordered composition of the single-component
operators followed by the retained operator.

This is exactly the displayed identity
`(S o 1)^Pen_{M_l} = prod_{r not in H_l} (S o 1)^Pen_{M_l(r)} o (S o 1)^Pen_{M'_l}`
of Part 2 of the proof of Proposition 5.16, and the proof uses nothing beyond
the property (5.14) that Definition 5.7(2b) postulates. -/
theorem definition57Equation559
    (h514 : Definition57Equation514AtRealizationBoundary penrose
      IsDisconnectedUnion)
    (M : Definition57OneLayerMolecule ell)
    (singles : List (Definition57OneLayerMolecule ell))
    (retained : Definition57OneLayerMolecule ell)
    (hM : IsDisconnectedUnion M (singles ++ [retained])) :
    penrose M =
      (definition57ComposeOperators (singles.map penrose)).comp
        (penrose retained) := by
  rw [definition57Equation514_append h514 M singles [retained] hM]
  simp

/-- Pointwise form of (5.59): the retained operator acts on the input first,
then the discarded single components act in the printed order. -/
theorem definition57Equation559_apply
    (h514 : Definition57Equation514AtRealizationBoundary penrose
      IsDisconnectedUnion)
    (M : Definition57OneLayerMolecule ell)
    (singles : List (Definition57OneLayerMolecule ell))
    (retained : Definition57OneLayerMolecule ell)
    (hM : IsDisconnectedUnion M (singles ++ [retained]))
    (f : Definition57Function X) :
    penrose M f =
      definition57ComposeOperators (singles.map penrose) (penrose retained f) := by
  rw [definition57Equation559 h514 M singles retained hM]
  rfl

/-- A one-summand decomposition carries no information: (5.14) then says only
that the operator of `M` is the operator of the single listed summand. -/
theorem definition57Equation514_singleton
    (h514 : Definition57Equation514AtRealizationBoundary penrose
      IsDisconnectedUnion)
    (M part : Definition57OneLayerMolecule ell)
    (hM : IsDisconnectedUnion M [part]) :
    penrose M = penrose part := by
  rw [h514 M _ hM]
  simp

/-- The literal coproduct instance of (5.59).  The hypothesis is the genuine
disconnected-union property of Definition 5.7(2b), stated at the real
coproduct carrier rather than at an abstract predicate. -/
theorem definition57Equation559_literal
    (h514 : Definition57Equation514AtRealizationBoundary penrose
      (definition57LiteralDisconnectedUnion ell))
    (M : Definition57OneLayerMolecule ell)
    (singles : List (Definition57OneLayerMolecule ell))
    (retained : Definition57OneLayerMolecule ell)
    (hM : Definition57IsLiteralDisjointUnion M (singles ++ [retained])) :
    penrose M =
      (definition57ComposeOperators (singles.map penrose)).comp
        (penrose retained) :=
  definition57Equation559 h514 M singles retained hM

/-- The binary case of (5.59) at the literal coproduct, with no decomposition
hypothesis at all: one discarded single component and one retained molecule. -/
theorem definition57Equation559_literal_pair
    (h514 : Definition57Equation514AtRealizationBoundary penrose
      (definition57LiteralDisconnectedUnion ell))
    (single retained : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint single.molecule.labels.labelSet
      retained.molecule.labels.labelSet) :
    penrose (definition57OneLayerDisjointUnion single retained labelsDisjoint) =
      (penrose single).comp (penrose retained) := by
  have hM : Definition57IsLiteralDisjointUnion
      (definition57OneLayerDisjointUnion single retained labelsDisjoint)
      ([single] ++ [retained]) :=
    definition57IsLiteralDisjointUnion_pair single retained labelsDisjoint
  rw [definition57Equation559_literal h514 _ [single] retained hM]
  simp

end Boltzmann.HardSphere
