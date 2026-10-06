module

public import Boltzmann.HardSphere.Equation587OriginalTreePieceTransport
public import Boltzmann.HardSphere.Section5TerminalAnchoredCoherentIso

/-!
# The full original source equivalence preserves its actual glued output

Read the genuine piece isomorphisms from the recursive map. Their two
boundary laws prove every adjacent interface square, and the specified
identity on the final H fixes the terminal roots. Terminal anchoring and
the native candidate isomorphism then prove equality in the ORIGINAL
exact-F root fiber. No deletion family or consumed-free restriction occurs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Equation587OriginalGluedNaturality
open Classical Boltzmann.Molecule
open Equation587OriginalRecursiveChoices Equation587OriginalRecursiveRealization
open Equation587OriginalTreeRelabeling Equation587OriginalTreePieceTransport
open Equation587OriginalRootRelabeling
noncomputable section

variable {parameters : Proposition325Parameters} (first second : Sections parameters)
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (choice : SourceChoice first ell.1 H)

/-- The same complete original choice isomorphism at each actual layer. -/
def pieceIso (piece : PositiveCumulantLayerIndex ell.1) :
    MoleculeDataIso ((sequence first choice).pieces piece).1.data
      ((sequence second (sectionSourceChoiceEquiv first second ell.1 H choice)).pieces piece).1.data :=
  (pieceTransport first second (Equiv.refl _) choice.1 piece).dataIso

/-- Both sides of each adjacent square have the same actual target label,
by the common recursive boundary map. Target label injectivity gives the
identity of participants, without an assumed compatibility premise. -/
theorem interfaceCompatible :
    Equation588PiecewiseInterfaceCompatible (sequence first choice)
      (sequence second (sectionSourceChoiceEquiv first second ell.1 H choice))
      (pieceIso first second choice) := by
  intro current next adjacent line
  let source := sequence first choice
  let target := sequence second (sectionSourceChoiceEquiv first second ell.1 H choice)
  have indices := equation587CurrentRootIndex_eq_previousRootIndex_of_succ current next adjacent
  have currentMember : (source.pieces current).1.labels line.1 ∈
      source.roots (equation587CurrentRootIndex current) := by
    exact (congrArg (fun carrier => (source.pieces current).1.labels line.1 ∈ carrier)
      (source.piece_rootLabelSet_eq current)).mp
        (((source.pieces current).1.labels.mem_rootLabelSet _ _).mpr ⟨line.1, line.2, rfl⟩)
  have incoming : (source.pieces next).1.labels
      (source.interfaceLineEquiv current next adjacent line).1 ∈
      rootsAt first choice.1 (equation587PreviousRootIndex next) := by
    change _ ∈ source.roots _
    rw [source.interfaceLineEquiv_label, ← indices]
    exact currentMember
  have nextLabel := (pieceTransport first second (Equiv.refl _) choice.1 next).previousLabel
    (source.interfaceLineEquiv current next adjacent line).1 incoming
  have currentLabel := (pieceTransport first second (Equiv.refl _) choice.1 current).rootLabel
    line.1 line.2
  apply (target.pieces next).1.labels.injective
  change (target.pieces next).1.labels
    ((pieceIso first second choice next).incidenceIso.lineEquiv
      (source.interfaceLineEquiv current next adjacent line).1) = _
  change (target.pieces next).1.labels
    ((pieceIso first second choice next).incidenceIso.lineEquiv
      (source.interfaceLineEquiv current next adjacent line).1) =
      boundaryPermutation first second (Equiv.refl _) choice.1 (equation587PreviousRootIndex next)
        ((source.pieces next).1.labels (source.interfaceLineEquiv current next adjacent line).1) at nextLabel
  have boundaryLabel := congrArg₂
    (fun index label => boundaryPermutation first second (Equiv.refl _) choice.1 index label)
    indices.symm (source.interfaceLineEquiv_label current next adjacent line)
  exact nextLabel.trans (boundaryLabel.trans (currentLabel.symm.trans
    (target.interfaceLineEquiv_label current next adjacent
      ((pieceIso first second choice current).rootLineEquiv line)).symm))

/-- A genuine coherent isomorphism of the realized original sequences.
Only final root labels are fixed; intermediate boundary names may change. -/
def coherentIso : Section5Equation588.CoherentIso (sequence first choice)
    (sequence second (sectionSourceChoiceEquiv first second ell.1 H choice)) where
  pieceIso := pieceIso first second choice
  compatible := interfaceCompatible first second choice
  terminalRootLabel line root := by
    have label := (pieceTransport first second (Equiv.refl _) choice.1
      (equation587TerminalPositiveLayer ell)).rootLabel line root
    have final : boundaryPermutation first second (Equiv.refl _) choice.1
        (equation587CurrentRootIndex (equation587TerminalPositiveLayer ell)) =
        rootPermutation (Equiv.refl {label : ℕ // label ∈ H}) :=
      boundaryPermutation_terminal first second (Equiv.refl _) choice.1
    have belongs : ((sequence first choice).pieces (equation587TerminalPositiveLayer ell)).1.labels line ∈ H := by
      exact (congrArg (fun carrier =>
        ((sequence first choice).pieces (equation587TerminalPositiveLayer ell)).1.labels line ∈ carrier)
        (sequence first choice).terminalPiece_rootLabelSet_eq).mp
          ((((sequence first choice).pieces (equation587TerminalPositiveLayer ell)).1.labels.mem_rootLabelSet _ _).mpr
            ⟨line, root, rfl⟩)
    exact label.trans ((congrArg (fun sigma : Equiv.Perm ℕ =>
      sigma (((sequence first choice).pieces (equation587TerminalPositiveLayer ell)).1.labels line)) final).trans
        (rootPermutation_apply (Equiv.refl _) ⟨_, belongs⟩))

/-- Changing all original representative sections by the full recursive
bijection gives the SAME genuine glued root-fiber value. The proof uses
actual compatible piece maps and the complete native candidate isomorphism. -/
theorem glued_section (terminalCap : H.card ≤ parameters.A ell.1) :
    glued second terminalCap (sectionSourceChoiceEquiv first second ell.1 H choice) =
      glued first terminalCap choice := by
  apply Subtype.ext
  exact Quotient.sound ⟨(Section5TerminalAnchoredCoherentIso.candidateIso
    (coherentIso first second choice)).symm⟩

end
end Boltzmann.HardSphere.Equation587OriginalGluedNaturality
