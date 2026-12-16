module

public import Boltzmann.HardSphere.Equation587ExactRegularRepresentativeSequence

/-!
# First-piece initial-link boundary for equation (5.88)

The merge discussion following equation (5.87), printed pages 57--58,
identifies `H_0` with precisely the particle lines involved in initial links
of the first selected one-layer molecule.  This file isolates that boundary
without identifying labels with internal line identities.

The resulting structure is only exact pregluing input.  It does not
construct an incidence quotient, insert bonds, glue lifespans, prove global
clause (1d), or construct the molecule on the right-hand side of equation
(5.88).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- The literal first member `1` of the local positive interval
`[1 : ell]`. -/
def equation588FirstPositiveLayer
    {parameters : Proposition325Parameters}
    (ell : PositiveCumulantLayerIndex parameters.L) :
    PositiveCumulantLayerIndex ell.1 :=
  ⟨1, Finset.mem_Icc.mpr
    ⟨le_rfl, (Finset.mem_Icc.mp ell.2).1⟩⟩

@[simp] theorem equation588FirstPositiveLayer_value
    {parameters : Proposition325Parameters}
    (ell : PositiveCumulantLayerIndex parameters.L) :
    (equation588FirstPositiveLayer ell).1 = 1 :=
  rfl

/-- The literal zero member `0` of the local root-set interval
`[0 : ell]`. -/
def equation588ZeroRootIndex
    {parameters : Proposition325Parameters}
    (ell : PositiveCumulantLayerIndex parameters.L) :
    CumulantLayerIndex ell.1 :=
  ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le ell.1⟩⟩

@[simp] theorem equation588ZeroRootIndex_value
    {parameters : Proposition325Parameters}
    (ell : PositiveCumulantLayerIndex parameters.L) :
    (equation588ZeroRootIndex ell).1 = 0 :=
  rfl

/-- The previous root-set index of the first positive piece is literally
the zero root-set index. -/
@[simp] theorem equation588PreviousRootIndex_first_eq_zeroRootIndex
    {parameters : Proposition325Parameters}
    (ell : PositiveCumulantLayerIndex parameters.L) :
    equation587PreviousRootIndex (equation588FirstPositiveLayer ell) =
      equation588ZeroRootIndex ell := by
  exact Subtype.ext (by simp)

/-- A coherent equation-(5.87) representative sequence together with the
exact initial-link support boundary required before the equation-(5.88)
merge.

This structure deliberately records no merged incidence carrier and makes
no global clause-(1d) assertion. -/
structure Equation588ExactRegularPregluingData
    (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (H : Finset ℕ)
    extends Equation587ExactRegularRepresentativeSequence parameters ell H where
  firstInitialLinkLabelSet_eq :
    initialLinkLabelSet
        ((pieces (equation588FirstPositiveLayer ell)).1) =
      roots (equation588ZeroRootIndex ell)

/-- The first positive selected piece, kept as a named representative rather
than identified with any quotient class. -/
def Equation588ExactRegularPregluingData.firstPiece
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H) :
    LabeledMolecule :=
  (data.pieces (equation588FirstPositiveLayer ell)).1

/-- The stored `H_0` is exactly the literal initial-link label support of
the first selected representative. -/
theorem Equation588ExactRegularPregluingData.firstPiece_initialLinkLabelSet_eq
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H) :
    initialLinkLabelSet data.firstPiece =
      data.roots (equation588ZeroRootIndex ell) :=
  data.firstInitialLinkLabelSet_eq

/-- The sequence's existing first-piece root-descent field is exactly a
label-level descent into the displayed zero root set. -/
theorem Equation588ExactRegularPregluingData.firstPiece_rootDescendsIntoLabels
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H) :
    Definition514RootDescendsIntoLabels data.firstPiece
      (data.roots (equation588ZeroRootIndex ell)) := by
  simpa [Equation588ExactRegularPregluingData.firstPiece] using
    data.rootDescends (equation588FirstPositiveLayer ell)

/-- At the stored `H_0` boundary, label-level Definition 5.14 for the first
piece is equivalent to line-level descent into exactly the lines incident to
initial links. -/
theorem Equation588ExactRegularPregluingData.firstPiece_rootDescendsIntoLabels_iff
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H) :
    Definition514RootDescendsIntoLabels data.firstPiece
        (data.roots (equation588ZeroRootIndex ell)) ↔
      Definition514RootDescendsInto data.firstPiece.data
        (linesWithInitialLink data.firstPiece) := by
  exact definition514RootDescendsIntoLabels_of_initialLinkLabelSet_eq_iff
    data.firstPiece (data.roots (equation588ZeroRootIndex ell))
      data.firstPiece_initialLinkLabelSet_eq

/-- Consequently, the first selected representative descends at line level
into exactly its initial-link support.  This is a first-piece boundary fact,
not a global clause-(1d) or gluing theorem. -/
theorem Equation588ExactRegularPregluingData.firstPiece_rootDescendsIntoInitialLinks
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H) :
    Definition514RootDescendsInto data.firstPiece.data
      (linesWithInitialLink data.firstPiece) :=
  data.firstPiece_rootDescendsIntoLabels_iff.mp
    data.firstPiece_rootDescendsIntoLabels

end

end Boltzmann.HardSphere
