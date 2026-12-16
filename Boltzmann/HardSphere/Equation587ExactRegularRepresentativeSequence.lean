module

public import Boltzmann.HardSphere.ExactDefinition57AtRootClasses
public import Boltzmann.Molecule.Equation588AdjacentInterface

/-!
# Exact regular representative sequences in equation (5.87)

Equation (5.87), printed page 57, sums over one Definition-5.11 regular
class for each absolute layer `k ∈ [1 : ell]`, together with literal root
sets `H_k` indexed by `[0 : ell]`.  Each selected piece has root set `H_k`,
uses the cap pair `(Lambda_k, Gamma)`, contains every label in `H_{k - 1}`
among its particle lines, and descends into that previous set.

The non-root labels in `H_{k - 1}` are not invariant under the current
coarse Definition-3.3 relation.  The faithful typed carrier below therefore
stores coherent representatives, while separately exposing their
arbitrary-root Definition-5.11 classes.  For adjacent selected pieces it
constructs the exact label-preserving line and end equivalences required by
the merge preceding equation (5.88).

This file does not quotient the coherent sequence, insert the merged bonds,
identify unrelated equal natural labels, prove the tagged decompositions in
(5.89), or construct the resulting corrected Definition-3.20 molecule.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

namespace Proposition325Parameters

/-- The exact Definition-5.7 cap pair at one absolute positive layer. -/
def definition57ParametersAt
    (parameters : Proposition325Parameters)
    (k : PositiveCumulantLayerIndex parameters.L) :
    HardSphere.Definition57Parameters where
  Lambda := parameters.Lambda k.1
  Gamma := parameters.Gamma

@[simp] theorem definition57ParametersAt_Lambda
    (parameters : Proposition325Parameters)
    (k : PositiveCumulantLayerIndex parameters.L) :
    (parameters.definition57ParametersAt k).Lambda =
      parameters.Lambda k.1 :=
  rfl

@[simp] theorem definition57ParametersAt_Gamma
    (parameters : Proposition325Parameters)
    (k : PositiveCumulantLayerIndex parameters.L) :
    (parameters.definition57ParametersAt k).Gamma = parameters.Gamma :=
  rfl

end Proposition325Parameters

end

end Boltzmann.Molecule

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- Regard a positive layer in `[1 : ell]` as the same absolute layer in
the ambient interval `[1 : L]`, where `ell ≤ L`. -/
def equation587AmbientPositiveLayer
    {parameters : Proposition325Parameters}
    (ell : PositiveCumulantLayerIndex parameters.L)
    (k : PositiveCumulantLayerIndex ell.1) :
    PositiveCumulantLayerIndex parameters.L :=
  ⟨k.1, Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp k.2).1,
      (Finset.mem_Icc.mp k.2).2.trans
        (Finset.mem_Icc.mp ell.2).2⟩⟩

@[simp] theorem equation587AmbientPositiveLayer_value
    {parameters : Proposition325Parameters}
    (ell : PositiveCumulantLayerIndex parameters.L)
    (k : PositiveCumulantLayerIndex ell.1) :
    (equation587AmbientPositiveLayer ell k).1 = k.1 :=
  rfl

/-- The terminal positive layer, regarded as the last member of the local
piece interval `[1 : ell]`. -/
def equation587TerminalPositiveLayer
    {parameters : Proposition325Parameters}
    (ell : PositiveCumulantLayerIndex parameters.L) :
    PositiveCumulantLayerIndex ell.1 :=
  ⟨ell.1, Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp ell.2).1, le_rfl⟩⟩

@[simp] theorem equation587TerminalPositiveLayer_value
    {parameters : Proposition325Parameters}
    (ell : PositiveCumulantLayerIndex parameters.L) :
    (equation587TerminalPositiveLayer ell).1 = ell.1 :=
  rfl

@[simp] theorem equation587AmbientPositiveLayer_terminal
    {parameters : Proposition325Parameters}
    (ell : PositiveCumulantLayerIndex parameters.L) :
    equation587AmbientPositiveLayer ell
        (equation587TerminalPositiveLayer ell) = ell := by
  exact Subtype.ext rfl

/-- The root-set index `k` corresponding to the piece at positive layer
`k`. -/
def equation587CurrentRootIndex {ell : ℕ}
    (k : PositiveCumulantLayerIndex ell) : CumulantLayerIndex ell :=
  ⟨k.1, Finset.mem_Icc.mpr
    ⟨Nat.zero_le k.1, (Finset.mem_Icc.mp k.2).2⟩⟩

@[simp] theorem equation587CurrentRootIndex_value {ell : ℕ}
    (k : PositiveCumulantLayerIndex ell) :
    (equation587CurrentRootIndex k).1 = k.1 :=
  rfl

/-- The root-set index `k - 1` required by root descent of the piece at
positive layer `k`. -/
def equation587PreviousRootIndex {ell : ℕ}
    (k : PositiveCumulantLayerIndex ell) : CumulantLayerIndex ell :=
  ⟨k.1 - 1, Finset.mem_Icc.mpr
    ⟨Nat.zero_le (k.1 - 1),
      (Nat.sub_le k.1 1).trans (Finset.mem_Icc.mp k.2).2⟩⟩

@[simp] theorem equation587PreviousRootIndex_value {ell : ℕ}
    (k : PositiveCumulantLayerIndex ell) :
    (equation587PreviousRootIndex k).1 = k.1 - 1 :=
  rfl

/-- Adjacent positive pieces use the same `H_k` as the current root set on
the left and the previous set on the right. -/
theorem equation587CurrentRootIndex_eq_previousRootIndex_of_succ
    {ell : ℕ} (current next : PositiveCumulantLayerIndex ell)
    (hnext : current.1 + 1 = next.1) :
    equation587CurrentRootIndex current =
      equation587PreviousRootIndex next := by
  apply Subtype.ext
  simp only [equation587CurrentRootIndex_value,
    equation587PreviousRootIndex_value]
  omega

/-- The terminal root-set index `ell` in the local interval `[0 : ell]`. -/
def equation587TerminalRootIndex
    {parameters : Proposition325Parameters}
    (ell : PositiveCumulantLayerIndex parameters.L) :
    CumulantLayerIndex ell.1 :=
  equation587CurrentRootIndex (equation587TerminalPositiveLayer ell)

@[simp] theorem equation587TerminalRootIndex_value
    {parameters : Proposition325Parameters}
    (ell : PositiveCumulantLayerIndex parameters.L) :
    (equation587TerminalRootIndex ell).1 = ell.1 :=
  rfl

@[simp] theorem equation587CurrentRootIndex_terminal
    {parameters : Proposition325Parameters}
    (ell : PositiveCumulantLayerIndex parameters.L) :
    equation587CurrentRootIndex (equation587TerminalPositiveLayer ell) =
      equation587TerminalRootIndex ell :=
  rfl

/-- Representative-level left carrier of equation (5.87).

The root-label family is indexed literally by `[0 : ell]`, while the
single-layer representatives are indexed literally by `[1 : ell]`.  The
piece at absolute layer `k` uses `(Lambda_k, Gamma)`, has root set `H_k`,
and descends into `H_{k - 1}`.  The label-level root-descent predicate keeps
the printed subset `H_{k - 1} ⊆ p(M_k)` as an explicit conjunct. -/
structure Equation587ExactRegularRepresentativeSequence
    (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (H : Finset ℕ) where
  roots : CumulantLayerIndex ell.1 → Finset ℕ
  pieces : ∀ k : PositiveCumulantLayerIndex ell.1,
    Definition57ExactFAtRoot
      (parameters.definition57ParametersAt
        (equation587AmbientPositiveLayer ell k))
      k.1 (roots (equation587CurrentRootIndex k))
  rootDescends : ∀ k : PositiveCumulantLayerIndex ell.1,
    Definition514RootDescendsIntoLabels
      (pieces k).1 (roots (equation587PreviousRootIndex k))
  terminalRoot_eq : roots (equation587TerminalRootIndex ell) = H

/-- Every selected piece has exactly the displayed current literal root
set. -/
theorem Equation587ExactRegularRepresentativeSequence.piece_rootLabelSet_eq
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (k : PositiveCumulantLayerIndex ell.1) :
    (sequence.pieces k).1.labels.rootLabelSet
        (sequence.pieces k).1.data.layers =
      sequence.roots (equation587CurrentRootIndex k) :=
  definition57ExactFAtRoot_rootLabelSet_eq (sequence.pieces k)

/-- The Definition-5.11 class represented by a selected coherent piece. -/
def Equation587ExactRegularRepresentativeSequence.pieceClass
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (k : PositiveCumulantLayerIndex ell.1) :
    Definition511FAtRoot
      (parameters.definition57ParametersAt
        (equation587AmbientPositiveLayer ell k))
      k.1 (sequence.roots (equation587CurrentRootIndex k)) :=
  definition511FAtRootClass _ _ _ (sequence.pieces k)

/-- The selected class retains the literal current root finset. -/
theorem Equation587ExactRegularRepresentativeSequence.pieceClass_rootLabelSet
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (k : PositiveCumulantLayerIndex ell.1) :
    classRootLabelSet (sequence.pieceClass k) =
      sequence.roots (equation587CurrentRootIndex k) :=
  classRootLabelSet_definition511FAtRoot _ _ _ _

/-- The printed subset premise for `H_{k - 1}` is recoverable without
discarding the root-descent conclusion. -/
theorem Equation587ExactRegularRepresentativeSequence.previousRoot_subset_labelSet
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (k : PositiveCumulantLayerIndex ell.1) :
    sequence.roots (equation587PreviousRootIndex k) ⊆
      (sequence.pieces k).1.labels.labelSet :=
  (sequence.rootDescends k).1

/-- Adjacent selected pieces have the exact label-preserving line matching
used by the equation-(5.88) merge. -/
noncomputable def Equation587ExactRegularRepresentativeSequence.interfaceLineEquiv
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (current next : PositiveCumulantLayerIndex ell.1)
    (hnext : current.1 + 1 = next.1) :
    RootLine (sequence.pieces current).1.data.layers ≃
      {line : (sequence.pieces next).1.data.incidence.Line //
        line ∈ (sequence.pieces next).1.labels.linesLabeledBy
          (sequence.roots (equation587CurrentRootIndex current))} :=
  LineLabeling.adjacentInterfaceLineEquiv
    (sequence.pieces current).1 (sequence.pieces next).1
    (sequence.roots (equation587CurrentRootIndex current))
    (sequence.piece_rootLabelSet_eq current)
    (by
      rw [equation587CurrentRootIndex_eq_previousRootIndex_of_succ
        current next hnext]
      exact sequence.previousRoot_subset_labelSet next)

@[simp] theorem Equation587ExactRegularRepresentativeSequence.interfaceLineEquiv_label
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (current next : PositiveCumulantLayerIndex ell.1)
    (hnext : current.1 + 1 = next.1)
    (line : RootLine (sequence.pieces current).1.data.layers) :
    (sequence.pieces next).1.labels
        ((sequence.interfaceLineEquiv current next hnext line).1) =
      (sequence.pieces current).1.labels line.1 := by
  exact LineLabeling.adjacentInterfaceLineEquiv_label _ _ _ _ _ line

/-- Adjacent selected pieces also have the exact top-end/bottom-end matching
which a future incidence gluing construction must consume. -/
def Equation587ExactRegularRepresentativeSequence.interfaceEndEquiv
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (current next : PositiveCumulantLayerIndex ell.1)
    (hnext : current.1 + 1 = next.1) :
    RootTopEnd (sequence.pieces current).1 ≃
      LinesLabeledByBottomEnd (sequence.pieces next).1
        (sequence.roots (equation587CurrentRootIndex current)) :=
  adjacentInterfaceEndEquiv
    (sequence.pieces current).1 (sequence.pieces next).1
    (sequence.roots (equation587CurrentRootIndex current))
    (sequence.piece_rootLabelSet_eq current)
    (by
      rw [equation587CurrentRootIndex_eq_previousRootIndex_of_succ
        current next hnext]
      exact sequence.previousRoot_subset_labelSet next)

@[simp] theorem Equation587ExactRegularRepresentativeSequence.interfaceEndEquiv_owner_label
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (current next : PositiveCumulantLayerIndex ell.1)
    (hnext : current.1 + 1 = next.1)
    (endEdge : RootTopEnd (sequence.pieces current).1) :
    (sequence.pieces next).1.labels
        ((sequence.pieces next).1.data.incidence.lineOfEdge
          ((sequence.interfaceEndEquiv current next hnext endEdge).1)) =
      (sequence.pieces current).1.labels
        ((sequence.pieces current).1.data.incidence.lineOfEdge endEdge.1) := by
  exact adjacentInterfaceEndEquiv_owner_label _ _ _ _ _ endEdge

/-- The terminal selected piece has the queried literal root set `H`. -/
theorem Equation587ExactRegularRepresentativeSequence.terminalPiece_rootLabelSet_eq
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H) :
    (sequence.pieces
        (equation587TerminalPositiveLayer ell)).1.labels.rootLabelSet
        (sequence.pieces
          (equation587TerminalPositiveLayer ell)).1.data.layers = H := by
  exact (sequence.piece_rootLabelSet_eq
    (equation587TerminalPositiveLayer ell)).trans sequence.terminalRoot_eq

/-- The terminal selected Definition-5.11 class has the queried literal
root set `H`. -/
theorem Equation587ExactRegularRepresentativeSequence.terminalPieceClass_rootLabelSet_eq
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H) :
    classRootLabelSet
        (sequence.pieceClass (equation587TerminalPositiveLayer ell)) = H := by
  exact (sequence.pieceClass_rootLabelSet
    (equation587TerminalPositiveLayer ell)).trans sequence.terminalRoot_eq

end

end Boltzmann.HardSphere
