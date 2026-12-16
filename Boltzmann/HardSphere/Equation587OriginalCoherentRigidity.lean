module

public import Boltzmann.HardSphere.Equation587OriginalSectionRigidity
public import Boltzmann.HardSphere.Equation587OriginalRecursiveRealization
public import Boltzmann.HardSphere.Section5Equation588CoherentInterfaces

/-!
# Coherent maps between original source choices preserve all piece labels

The terminal root labels are the only labels fixed in a coherent map.
Working backwards through its actual interface squares and using rigidity
of the SAME original representative section derives every other label law.
There is no extra hypothesis fixing intermediate roots or previous subsets.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Equation587OriginalCoherentRigidity
open Classical Boltzmann.Molecule
open Equation587OriginalClassSections Equation587OriginalRecursiveChoices
open Equation587OriginalRecursiveRealization Equation587OriginalSectionRigidity
noncomputable section

variable {parameters : Proposition325Parameters} (selectors : Sections parameters)

private theorem pieceAt_chosen :
    ∀ {layer : ℕ} {roots : Finset ℕ} (tree : Tree selectors layer roots)
      (piece : PositiveCumulantLayerIndex layer),
      ∃ c : Definition511FAtRoot (layerCaps parameters piece.1) piece.1
        (rootsAt selectors tree (equation587CurrentRootIndex piece)),
        pieceAt selectors tree piece =
          ((selectors piece.1 (rootsAt selectors tree (equation587CurrentRootIndex piece))).choose c).1
  | 0, _, _, piece => False.elim (by have bounds := Finset.mem_Icc.mp piece.2; omega)
  | layer + 1, roots, tree, piece => by
      by_cases lower : piece.1 ≤ layer
      · have read : rootsAt selectors tree (equation587CurrentRootIndex piece) =
            rootsAt selectors tree.2 ⟨piece.1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, lower⟩⟩ :=
          dite_eq_left lower
        rw [read]
        simp only [pieceAt, dite_eq_left lower]
        exact pieceAt_chosen tree.2
          ⟨piece.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp piece.2).1, lower⟩⟩
      · have top : piece.1 = layer + 1 := by have bound := (Finset.mem_Icc.mp piece.2).2; omega
        have read : rootsAt selectors tree (equation587CurrentRootIndex piece) = roots := dite_eq_right lower
        rw [read]
        rcases piece with ⟨value, bounds⟩
        dsimp only at top
        subst value
        simp only [pieceAt, dite_eq_right (Nat.not_succ_le_self layer)]
        exact ⟨tree.1.1, rfl⟩

private theorem piece_labels_fixed {layer : ℕ} {roots : Finset ℕ}
    (first second : Tree selectors layer roots) (piece : PositiveCumulantLayerIndex layer) :
    ∀ iso : LabeledMoleculeIso (pieceAt selectors first piece) (pieceAt selectors second piece),
      ∀ line, (pieceAt selectors second piece).labels (iso.dataIso.incidenceIso.lineEquiv line) =
        (pieceAt selectors first piece).labels line := by
  obtain ⟨firstClass, firstEq⟩ := pieceAt_chosen selectors first piece
  obtain ⟨secondClass, secondEq⟩ := pieceAt_chosen selectors second piece
  rw [firstEq, secondEq]
  intro iso
  exact chosen_labels_fixed_across_roots (selectors piece.1) firstClass secondClass iso

private theorem chosen_equal {caps : Definition57Parameters} {layer : ℕ}
    (sections : ∀ roots, RepresentativeSection caps layer roots)
    {firstRoots secondRoots : Finset ℕ}
    (first : Definition511FAtRoot caps layer firstRoots)
    (second : Definition511FAtRoot caps layer secondRoots)
    (iso : LabeledMoleculeIso ((sections firstRoots).choose first).1
      ((sections secondRoots).choose second).1) :
    ((sections firstRoots).choose first).1 = ((sections secondRoots).choose second).1 := by
  have rootsEq : firstRoots = secondRoots :=
    (definition57ExactFAtRoot_rootLabelSet_eq ((sections firstRoots).choose first)).symm.trans
      ((rootLabelSet_eq_of_labeledMoleculeIso iso).trans
        (definition57ExactFAtRoot_rootLabelSet_eq ((sections secondRoots).choose second)))
  subst secondRoots
  exact congrArg (fun c => ((sections firstRoots).choose c).1)
    (chosen_labels_fixed (sections firstRoots) first second iso).1

private theorem piece_equal {layer : ℕ} {roots : Finset ℕ}
    (first second : Tree selectors layer roots) (piece : PositiveCumulantLayerIndex layer) :
    LabeledMoleculeIso (pieceAt selectors first piece) (pieceAt selectors second piece) →
      pieceAt selectors first piece = pieceAt selectors second piece := by
  obtain ⟨firstClass, firstEq⟩ := pieceAt_chosen selectors first piece
  obtain ⟨secondClass, secondEq⟩ := pieceAt_chosen selectors second piece
  rw [firstEq, secondEq]
  exact chosen_equal (selectors piece.1) firstClass secondClass

variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (first second : SourceChoice selectors ell.1 H)
  (iso : Section5Equation588.CoherentIso (sequence selectors first) (sequence selectors second))

/-- The actual interface squares propagate the terminal root-label law
backwards; the original section's rooted rigidity then fixes every label
of each piece. No intermediate label condition is supplied. -/
theorem coherent_piece_labels (piece : PositiveCumulantLayerIndex ell.1) :
    ∀ line, ((sequence selectors second).pieces piece).1.labels
      ((iso.pieceIso piece).incidenceIso.lineEquiv line) =
        ((sequence selectors first).pieces piece).1.labels line := by
  have statement : ∀ distance : ℕ, ∀ current : PositiveCumulantLayerIndex ell.1,
      ell.1 - current.1 = distance →
      ∀ line, ((sequence selectors second).pieces current).1.labels
        ((iso.pieceIso current).incidenceIso.lineEquiv line) =
          ((sequence selectors first).pieces current).1.labels line := by
    intro distance
    induction distance using Nat.strong_induction_on with
    | h distance ih =>
      intro current currentDistance
      apply piece_labels_fixed selectors first.1 second.1 current
        ⟨iso.pieceIso current, ?_⟩
      intro line root
      by_cases final : current.1 = ell.1
      · have equal : current = equation587TerminalPositiveLayer ell := Subtype.ext final
        subst current
        exact iso.terminalRootLabel line root
      · have bounds := Finset.mem_Icc.mp current.2
        let next : PositiveCumulantLayerIndex ell.1 :=
          ⟨current.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        have nextLabels := ih (ell.1 - next.1) (by dsimp [next]; omega) next rfl
        let source := sequence selectors first
        let target := sequence selectors second
        let sourceRoot : RootLine (source.pieces current).1.data.layers := ⟨line, root⟩
        have square := congrArg (target.pieces next).1.labels
          (iso.compatible current next rfl sourceRoot)
        rw [target.interfaceLineEquiv_label] at square
        exact square.symm.trans ((nextLabels
          (source.interfaceLineEquiv current next rfl sourceRoot).1).trans
            (source.interfaceLineEquiv_label current next rfl sourceRoot))
  exact statement (ell.1 - piece.1) piece rfl

include iso in
/-- With the SAME original section family, coherent pieces are the same
selected representatives, including every nonroot label and endpoint. -/
theorem coherent_piece_eq (piece : PositiveCumulantLayerIndex ell.1) :
    ((sequence selectors first).pieces piece).1 = ((sequence selectors second).pieces piece).1 :=
  piece_equal selectors first.1 second.1 piece
    ⟨iso.pieceIso piece, fun line _ => coherent_piece_labels selectors first second iso piece line⟩

include iso in
/-- All numerical intermediate boundaries coincide. Positive boundaries
are the roots of the already equal pieces; the bottom boundary is the
complete support of the actual realizing forest. -/
theorem coherent_roots_eq (index : CumulantLayerIndex ell.1) :
    (sequence selectors first).roots index = (sequence selectors second).roots index := by
  let source := sequence selectors first
  let target := sequence selectors second
  by_cases zero : index.1 = 0
  · have only : index = equation588ZeroRootIndex ell := Subtype.ext zero
    subst index
    have sourceSupport := (forest selectors first).initialLinkLabelSet_eq_of_realizes
      (source.pieces (equation588FirstPositiveLayer ell)).1 (forest_realizes selectors first)
    have targetSupport := (forest selectors second).initialLinkLabelSet_eq_of_realizes
      (target.pieces (equation588FirstPositiveLayer ell)).1 (forest_realizes selectors second)
    exact sourceSupport.symm.trans
      ((congrArg initialLinkLabelSet (coherent_piece_eq selectors first second iso
        (equation588FirstPositiveLayer ell))).trans targetSupport)
  · let piece : PositiveCumulantLayerIndex ell.1 :=
      ⟨index.1, Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp index.2).2⟩⟩
    have sameIndex : equation587CurrentRootIndex piece = index := Subtype.ext rfl
    rw [← sameIndex]
    exact (source.piece_rootLabelSet_eq piece).symm.trans
      ((congrArg (fun M : LabeledMolecule => M.labels.rootLabelSet M.data.layers)
        (coherent_piece_eq selectors first second iso piece)).trans
          (target.piece_rootLabelSet_eq piece))

end
end Boltzmann.HardSphere.Equation587OriginalCoherentRigidity
