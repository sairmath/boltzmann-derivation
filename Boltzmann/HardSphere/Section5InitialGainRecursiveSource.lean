module

public import Boltzmann.HardSphere.Equation587OriginalRecursiveChoices
public import Boltzmann.HardSphere.Equation571InitialGainLinkForest

/-!
# Corrected finite source choices and their actual regular sequence

Keep every original quotient and previous-label choice. Only the zero-layer
leaf changes to the author-corrected forest. Its ordinary edges are realized
on the first physical piece; the previous-label set still includes every
isolated gain. The physical sequence uses the existing exact carrier and
therefore enters the existing native gluing without rebuilding its dynamics.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5InitialGainRecursiveSource
open Classical Boltzmann.Molecule
open Equation587OriginalClassSections
open Equation587OriginalRecursiveChoices (Sections layerCaps)
noncomputable section

variable {parameters : Proposition325Parameters}

/-- Original recursive class/subset choices, with the corrected initial leaf. -/
def Tree (selectors : Sections parameters) : ℕ → Finset ℕ → Type
  | 0, roots => Equation571InitialGainForest roots
  | layer + 1, roots =>
      Σ choice : Choice (selectors (layer + 1) roots),
        Tree selectors layer ((choiceLiteralEquiv (selectors (layer + 1) roots) choice).2.1)

/-- Every real initial edge is realized on the actual first selected piece.
The previous-label subset, including gains, remains part of the source. -/
def RealizesFirst (selectors : Sections parameters) :
    {layer : ℕ} → {roots : Finset ℕ} → Tree selectors layer roots → Prop
  | 0, _, _ => True
  | 1, roots, tree => tree.2.linkForest.Realizes ((selectors 1 roots).choose tree.1.1).1
  | layer + 2, _, tree => RealizesFirst selectors (layer := layer + 1) tree.2

/-- Finite corrected source identity, before any gluing or source grouping. -/
def SourceChoice (selectors : Sections parameters) (layer : ℕ) (roots : Finset ℕ) :=
  {tree : Tree selectors layer roots // RealizesFirst selectors tree}

/-- Finiteness is derived from the original class choices and actual pairs. -/
theorem tree_finite (selectors : Sections parameters) (layer : ℕ) (roots : Finset ℕ) :
    Finite (Tree selectors layer roots) := by
  induction layer generalizing roots with
  | zero =>
      change Finite (Equation571InitialGainForest roots)
      infer_instance
  | succ layer ih =>
      letI : Finite (Choice (selectors (layer + 1) roots)) := choice_finite _
      letI (previous : Finset ℕ) : Finite (Tree selectors layer previous) := ih previous
      unfold Tree
      infer_instance

/-- Restricting to actual first-piece edge realization preserves finiteness. -/
theorem sourceChoice_finite (selectors : Sections parameters) (layer : ℕ) (roots : Finset ℕ) :
    Finite (SourceChoice selectors layer roots) := by
  letI : Finite (Tree selectors layer roots) := tree_finite selectors layer roots
  unfold SourceChoice
  infer_instance

variable (selectors : Sections parameters)

private def zeroIndex (layer : ℕ) : CumulantLayerIndex layer :=
  ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le layer⟩⟩

private def terminalIndex (layer : ℕ) : CumulantLayerIndex layer :=
  ⟨layer, Finset.mem_Icc.mpr ⟨Nat.zero_le layer, le_rfl⟩⟩

/-- The literal boundary reader on every original recursive tree. -/
def rootsAt : {layer : ℕ} → {roots : Finset ℕ} → Tree selectors layer roots →
    CumulantLayerIndex layer → Finset ℕ
  | 0, roots, _, _ => roots
  | layer + 1, roots, tree, index =>
      if lower : index.1 ≤ layer then
        rootsAt tree.2 ⟨index.1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, lower⟩⟩
      else roots

/-- Reading the final boundary recovers the specified literal root set. -/
theorem rootsAt_terminal {layer : ℕ} {roots : Finset ℕ} (tree : Tree selectors layer roots) :
    rootsAt selectors tree (terminalIndex layer) = roots := by
  cases layer with
  | zero => rfl
  | succ layer =>
      change (if lower : layer + 1 ≤ layer then _ else roots) = roots
      rw [dite_eq_right (by omega)]

/-- The actual selected molecule at a specified positive layer. -/
def pieceAt : {layer : ℕ} → {roots : Finset ℕ} → Tree selectors layer roots →
    PositiveCumulantLayerIndex layer → LabeledMolecule
  | 0, _, _, piece => False.elim (by have bounds := Finset.mem_Icc.mp piece.2; omega)
  | layer + 1, roots, tree, piece =>
      if lower : piece.1 ≤ layer then
        pieceAt tree.2 ⟨piece.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp piece.2).1, lower⟩⟩
      else ((selectors (layer + 1) roots).choose tree.1.1).1

private theorem pieceAt_qualifies :
    ∀ {layer : ℕ} {roots : Finset ℕ} (tree : Tree selectors layer roots)
      (piece : PositiveCumulantLayerIndex layer),
      Definition57ExactIsFRepresentativeAtRoot (layerCaps parameters piece.1) piece.1
        (rootsAt selectors tree (equation587CurrentRootIndex piece)) (pieceAt selectors tree piece)
  | 0, _, _, piece => False.elim (by have bounds := Finset.mem_Icc.mp piece.2; omega)
  | layer + 1, roots, tree, piece => by
      by_cases lower : piece.1 ≤ layer
      · simp only [pieceAt, rootsAt, equation587CurrentRootIndex_value, dite_eq_left lower]
        exact pieceAt_qualifies tree.2
          ⟨piece.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp piece.2).1, lower⟩⟩
      · have top : piece.1 = layer + 1 := by have upper := (Finset.mem_Icc.mp piece.2).2; omega
        simp only [pieceAt, rootsAt, equation587CurrentRootIndex_value, dite_eq_right lower]
        rw [top]
        exact ((selectors (layer + 1) roots).choose tree.1.1).2

private theorem pieceAt_descends :
    ∀ {layer : ℕ} {roots : Finset ℕ} (tree : Tree selectors layer roots)
      (piece : PositiveCumulantLayerIndex layer),
      Definition514RootDescendsIntoLabels (pieceAt selectors tree piece)
        (rootsAt selectors tree (equation587PreviousRootIndex piece))
  | 0, _, _, piece => False.elim (by have bounds := Finset.mem_Icc.mp piece.2; omega)
  | layer + 1, roots, tree, piece => by
      have previousBound : piece.1 - 1 ≤ layer := by
        have bounds := Finset.mem_Icc.mp piece.2
        omega
      by_cases lower : piece.1 ≤ layer
      · simp only [pieceAt, rootsAt, equation587PreviousRootIndex_value, dite_eq_left lower, dite_eq_left previousBound]
        exact pieceAt_descends tree.2
          ⟨piece.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp piece.2).1, lower⟩⟩
      · have previousValue : piece.1 - 1 = layer := by
          have bounds := Finset.mem_Icc.mp piece.2
          omega
        simp only [pieceAt, rootsAt, equation587PreviousRootIndex_value, dite_eq_right lower, dite_eq_left previousBound]
        have index : (⟨piece.1 - 1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, previousBound⟩⟩ : CumulantLayerIndex layer) =
            terminalIndex layer := Subtype.ext previousValue
        rw [index, rootsAt_terminal]
        exact (choiceLiteralEquiv (selectors (layer + 1) roots) tree.1).2.2

private def forestAt : {layer : ℕ} → {roots : Finset ℕ} → (tree : Tree selectors layer roots) →
    Equation571InitialGainForest (rootsAt selectors tree (zeroIndex layer))
  | 0, _, tree => tree
  | _ + 1, _, tree => forestAt tree.2

private theorem forestAt_realizes :
    ∀ {layer : ℕ} {roots : Finset ℕ} (tree : Tree selectors layer roots)
      (_good : RealizesFirst selectors tree) (piece : PositiveCumulantLayerIndex layer)
      (_first : piece.1 = 1),
      (forestAt selectors tree).linkForest.Realizes (pieceAt selectors tree piece)
  | 0, _, _, _, piece, _ => False.elim (by have bounds := Finset.mem_Icc.mp piece.2; omega)
  | 1, _, tree, good, piece, first => by
      have outside : ¬ piece.1 ≤ 0 := by omega
      change tree.2.linkForest.Realizes (if lower : piece.1 ≤ 0 then _ else _)
      rw [dite_eq_right outside]
      exact good
  | layer + 2, _, tree, good, piece, first => by
      have lower : piece.1 ≤ layer + 1 := by omega
      change (forestAt selectors tree.2).linkForest.Realizes (if bounded : piece.1 ≤ layer + 1 then _ else _)
      rw [dite_eq_left lower]
      exact forestAt_realizes tree.2 good
        ⟨piece.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp piece.2).1, lower⟩⟩ first

variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- Actual exact one-layer representatives, with full corrected root descent. -/
def sequence (choice : SourceChoice selectors ell.1 H) :
    Equation587ExactRegularRepresentativeSequence parameters ell H where
  roots := rootsAt selectors choice.1
  pieces piece := ⟨pieceAt selectors choice.1 piece, pieceAt_qualifies selectors choice.1 piece⟩
  rootDescends piece := pieceAt_descends selectors choice.1 piece
  terminalRoot_eq := rootsAt_terminal selectors choice.1

/-- The original selected corrected forest, on the actual zero-layer labels. -/
def forest (choice : SourceChoice selectors ell.1 H) :
    Equation571InitialGainForest ((sequence selectors choice).roots (equation588ZeroRootIndex ell)) :=
  forestAt selectors choice.1

/-- Ordinary initial edges are exactly those carried by the first piece. -/
theorem forest_realizes (choice : SourceChoice selectors ell.1 H) :
    (forest selectors choice).linkForest.Realizes
      ((sequence selectors choice).pieces (equation588FirstPositiveLayer ell)).1 :=
  forestAt_realizes selectors choice.1 choice.2 (equation588FirstPositiveLayer ell) rfl

end
end Boltzmann.HardSphere.Section5InitialGainRecursiveSource
