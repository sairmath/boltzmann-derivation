module

public import Boltzmann.HardSphere.Section5InitialGainRecursiveSource
public import Boltzmann.HardSphere.Section5InitialGainForestRelabeling
public import Boltzmann.HardSphere.Equation587OriginalSectionRigidity
public import Boltzmann.HardSphere.Section5Equation588CoherentInterfaces

/-!
# Faithfulness of the complete corrected source

The original representative-section rigidity and actual interface squares
recover every positive piece and boundary. The full zero-layer root set is
retained explicitly: its ordinary pairs then determine the corrected forest,
including all isolated vertices. This reader is consumed by decorated whole
source recovery, which must supply that full initial support identity.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5InitialGainSourceFaithfulness
open Classical Boltzmann.Molecule
open Equation587OriginalClassSections Equation587OriginalSectionRigidity
open Equation587OriginalRecursiveChoices (Sections layerCaps)
open Section5InitialGainRecursiveSource
noncomputable section
variable {parameters : Proposition325Parameters} (selectors : Sections parameters)

section CoherentReaders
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
/-- Positive boundaries follow from the actual chosen pieces. The zero
boundary is retained separately so isolated initial gains cannot disappear. -/
private theorem coherent_roots_eq
    (initialRoots : (sequence selectors first).roots (equation588ZeroRootIndex ell) =
      (sequence selectors second).roots (equation588ZeroRootIndex ell)) (index : CumulantLayerIndex ell.1) :
    (sequence selectors first).roots index = (sequence selectors second).roots index := by
  let source := sequence selectors first
  let target := sequence selectors second
  by_cases zero : index.1 = 0
  · have only : index = equation588ZeroRootIndex ell := Subtype.ext zero
    subst index
    exact initialRoots
  · let piece : PositiveCumulantLayerIndex ell.1 :=
      ⟨index.1, Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp index.2).2⟩⟩
    have sameIndex : equation587CurrentRootIndex piece = index := Subtype.ext rfl
    rw [← sameIndex]
    exact (source.piece_rootLabelSet_eq piece).symm.trans
      ((congrArg (fun M : LabeledMolecule => M.labels.rootLabelSet M.data.layers)
        (coherent_piece_eq selectors first second iso piece)).trans
          (target.piece_rootLabelSet_eq piece))

end CoherentReaders

private theorem gainForest_eq_of_realizes {roots : Finset ℕ} (M : LabeledMolecule)
    (first second : Equation571InitialGainForest roots)
    (firstRealizes : first.linkForest.Realizes M) (secondRealizes : second.linkForest.Realizes M) :
    first = second := by
  have labels : first.linkForest.labelPairs = second.linkForest.labelPairs :=
    firstRealizes.symm.trans secondRealizes
  rw [Section5InitialGainForestRelabeling.linkForest_labelPairs,
    Section5InitialGainForestRelabeling.linkForest_labelPairs] at labels
  have pairs : first.pairs = second.pairs :=
    Finset.image_injective (Sym2.map.injective Subtype.val_injective) labels
  cases first
  cases second
  cases pairs
  rfl

private theorem tree_eq_of_readers (layer : ℕ) (positive : 1 ≤ layer)
    {roots : Finset ℕ} (first second : Tree selectors layer roots)
    (firstGood : RealizesFirst selectors first) (secondGood : RealizesFirst selectors second)
    (rootEq : ∀ index, rootsAt selectors first index = rootsAt selectors second index)
    (pieceEq : ∀ piece, pieceAt selectors first piece = pieceAt selectors second piece) :
    first = second := by
  induction layer generalizing roots with
  | zero => omega
  | succ layer ih =>
    rcases first with ⟨firstChoice, firstTail⟩
    rcases second with ⟨secondChoice, secondTail⟩
    let selector := selectors (layer + 1) roots
    let top : PositiveCumulantLayerIndex (layer + 1) :=
      ⟨layer + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
    have selectedEq : (selector.choose firstChoice.1).1 = (selector.choose secondChoice.1).1 := by
      simpa only [pieceAt, top, dite_eq_right (Nat.not_succ_le_self layer)] using pieceEq top
    have classEq : firstChoice.1 = secondChoice.1 :=
      (selector.class_choose firstChoice.1).symm.trans
        ((congrArg (definition511FAtRootClass (layerCaps parameters (layer + 1))
          (layer + 1) roots) (Subtype.ext selectedEq)).trans
            (selector.class_choose secondChoice.1))
    have lowerEq : (choiceLiteralEquiv selector firstChoice).2.1 =
        (choiceLiteralEquiv selector secondChoice).2.1 := by
      have read := rootEq ⟨layer, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩⟩
      simp only [rootsAt, dite_eq_left (le_refl layer)] at read
      exact (rootsAt_terminal selectors firstTail).symm.trans
        (read.trans (rootsAt_terminal selectors secondTail))
    have upperEq : firstChoice = secondChoice := by
      apply (choiceLiteralEquiv selector).injective
      refine Sigma.ext classEq ?_
      cases firstChoice with
      | mk firstClass firstSelected =>
        cases secondChoice with
        | mk secondClass secondSelected =>
          dsimp at classEq
          subst secondClass
          exact heq_of_eq (Subtype.ext lowerEq)
    subst secondChoice
    have tails : firstTail = secondTail := by
      cases layer with
      | zero =>
        exact gainForest_eq_of_realizes (selector.choose firstChoice.1).1
          firstTail secondTail firstGood secondGood
      | succ layer =>
        apply ih (by omega) firstTail secondTail firstGood secondGood
        · intro index
          have bound := (Finset.mem_Icc.mp index.2).2
          have read := rootEq ⟨index.1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩⟩
          simpa only [rootsAt, dite_eq_left bound] using read
        · intro piece
          have bounds := Finset.mem_Icc.mp piece.2
          have read := pieceEq ⟨piece.1, Finset.mem_Icc.mpr ⟨bounds.1, by omega⟩⟩
          simpa only [pieceAt, dite_eq_left bounds.2] using read
    cases tails
    rfl

variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- Actual piece and boundary equality determines every original class,
every full previous-line subset, and the unique corrected realizing forest. -/
theorem sourceChoice_eq_of_readers (first second : SourceChoice selectors ell.1 H)
    (rootEq : ∀ index, (sequence selectors first).roots index = (sequence selectors second).roots index)
    (pieceEq : ∀ piece, ((sequence selectors first).pieces piece).1 =
      ((sequence selectors second).pieces piece).1) : first = second :=
  Subtype.ext (tree_eq_of_readers selectors ell.1 (Finset.mem_Icc.mp ell.2).1
    first.1 second.1 first.2 second.2 rootEq pieceEq)

/-- Coherent physical pieces together with their complete initial support
recover the actual corrected source, without forgetting isolated gains. -/
theorem sourceChoice_eq_of_coherent_and_initialRoots
    (first second : SourceChoice selectors ell.1 H)
    (iso : Section5Equation588.CoherentIso (sequence selectors first) (sequence selectors second))
    (initialRoots : (sequence selectors first).roots (equation588ZeroRootIndex ell) =
      (sequence selectors second).roots (equation588ZeroRootIndex ell)) : first = second :=
  sourceChoice_eq_of_readers selectors first second
    (coherent_roots_eq selectors first second iso initialRoots)
    (coherent_piece_eq selectors first second iso)

end
end Boltzmann.HardSphere.Section5InitialGainSourceFaithfulness
