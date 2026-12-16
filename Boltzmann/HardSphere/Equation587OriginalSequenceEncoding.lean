module

public import Boltzmann.HardSphere.Equation587OriginalSequenceSections
public import Boltzmann.HardSphere.Equation587OriginalRecursiveRealization
public import Boltzmann.HardSphere.Equation587OriginalTreeBoundaryWeight

/-!
# Encode every actual regular sequence in the original recursive carrier

Use the full original section family through the actual pieces. Each
recursive choice is the original piece class with its actual previous
root subset, and the leaf is the supplied complete realizing forest.
The resulting realized sequence is literally the input sequence.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Equation587OriginalSequenceEncoding
open Classical Boltzmann.Molecule
open Equation587OriginalClassSections Equation587OriginalRecursiveChoices
open Equation587OriginalRecursiveRealization Equation587OriginalTreeBoundaryWeight
open Equation587OriginalSequenceSections
noncomputable section

private theorem realizesFirst_iff_leaf {parameters : Proposition325Parameters} (selectors : Sections parameters) :
    ∀ {layer : ℕ} {roots : Finset ℕ} (tree : Tree selectors layer roots)
      (piece : PositiveCumulantLayerIndex layer) (_first : piece.1 = 1),
      RealizesFirst selectors tree ↔ (leafForest selectors tree).Realizes (pieceAt selectors tree piece)
  | 0, _, _, piece, _ => False.elim (by have bounds := Finset.mem_Icc.mp piece.2; omega)
  | 1, _, tree, piece, first => by
      have outside : ¬ piece.1 ≤ 0 := by omega
      simp only [RealizesFirst, leafForest, pieceAt, dite_eq_right outside]
  | layer + 2, _, tree, piece, first => by
      have lower : piece.1 ≤ layer + 1 := by omega
      simp only [RealizesFirst, leafForest, pieceAt, dite_eq_left lower]
      exact realizesFirst_iff_leaf selectors tree.2
        ⟨piece.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp piece.2).1, lower⟩⟩ first

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (source : Equation587ExactRegularRepresentativeSequence parameters ell H)
  (forest : Equation571InitialForestSummand (source.roots (equation588ZeroRootIndex ell)))
  (realizes : forest.Realizes (source.pieces (equation588FirstPositiveLayer ell)).1)

private def rootIndex (layer : ℕ) (bounded : layer ≤ ell.1) : CumulantLayerIndex ell.1 :=
  ⟨layer, Finset.mem_Icc.mpr ⟨Nat.zero_le _, bounded⟩⟩

private def liftRoot {layer : ℕ} (bounded : layer ≤ ell.1)
    (index : CumulantLayerIndex layer) : CumulantLayerIndex ell.1 :=
  ⟨index.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp index.2).1, (Finset.mem_Icc.mp index.2).2.trans bounded⟩⟩

private def liftPiece {layer : ℕ} (bounded : layer ≤ ell.1)
    (piece : PositiveCumulantLayerIndex layer) : PositiveCumulantLayerIndex ell.1 :=
  ⟨piece.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp piece.2).1, (Finset.mem_Icc.mp piece.2).2.trans bounded⟩⟩

include forest realizes in
private theorem prefix_exists (layer : ℕ) (bounded : layer ≤ ell.1) (roots : Finset ℕ)
    (same : roots = source.roots (rootIndex layer bounded)) :
    ∃ tree : Tree (sequenceSections source) layer roots,
      (∀ index, rootsAt (sequenceSections source) tree index = source.roots (liftRoot bounded index)) ∧
      (∀ piece, pieceAt (sequenceSections source) tree piece = (source.pieces (liftPiece bounded piece)).1) ∧
      (leafForest (sequenceSections source) tree).Realizes
        (source.pieces (equation588FirstPositiveLayer ell)).1 := by
  induction layer generalizing roots with
  | zero =>
      subst roots
      refine ⟨forest, ?_, ?_, realizes⟩
      · intro index
        have only : index = ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩ := by
          apply Subtype.ext
          have bounds := Finset.mem_Icc.mp index.2
          change index.1 = 0
          omega
        subst index
        rfl
      · intro piece
        have bounds := Finset.mem_Icc.mp piece.2
        omega
  | succ layer ih =>
      subst roots
      let top : PositiveCumulantLayerIndex ell.1 :=
        ⟨layer + 1, Finset.mem_Icc.mpr ⟨by omega, bounded⟩⟩
      let selector := sequenceSections source (layer + 1) (source.roots (equation587CurrentRootIndex top))
      let c := definition511FAtRootClass (layerCaps parameters (layer + 1)) (layer + 1)
        (source.roots (equation587CurrentRootIndex top)) (source.pieces top)
      have chosen : selector.choose c = source.pieces top := sequenceSections_choose source top
      let literal : LiteralChoice selector := ⟨c, source.roots (equation587PreviousRootIndex top), by
        rw [chosen]
        exact source.rootDescends top⟩
      let upper := (choiceLiteralEquiv selector).symm literal
      have chosenM : (selector.choose upper.1).1 = (source.pieces top).1 :=
        congrArg Subtype.val chosen
      have previous : (choiceLiteralEquiv selector upper).2.1 =
          source.roots (rootIndex layer (by omega)) :=
        congrArg (fun choice : LiteralChoice selector => choice.2.1)
          ((choiceLiteralEquiv selector).apply_symm_apply literal)
      obtain ⟨child, childRoots, childPieces, childForest⟩ := ih (by omega) _ previous
      refine ⟨⟨upper, child⟩, ?_, ?_, childForest⟩
      · intro index
        by_cases lower : index.1 ≤ layer
        · simp only [rootsAt, dite_eq_left lower]
          exact childRoots ⟨index.1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, lower⟩⟩
        · simp only [rootsAt, dite_eq_right lower]
          apply congrArg source.roots
          apply Subtype.ext
          have bounds := Finset.mem_Icc.mp index.2
          change layer + 1 = index.1
          omega
      · intro piece
        by_cases lower : piece.1 ≤ layer
        · simp only [pieceAt, dite_eq_left lower]
          exact childPieces ⟨piece.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp piece.2).1, lower⟩⟩
        · simp only [pieceAt, dite_eq_right lower]
          exact chosenM.trans (congrArg (fun index => (source.pieces index).1) (by
            apply Subtype.ext
            have bounds := Finset.mem_Icc.mp piece.2
            change layer + 1 = piece.1
            omega))

private def tree : Tree (sequenceSections source) ell.1 H :=
  Classical.choose (prefix_exists source forest realizes ell.1 le_rfl H source.terminalRoot_eq.symm)

private theorem tree_spec :
    (∀ index, rootsAt (sequenceSections source) (tree source forest realizes) index = source.roots index) ∧
    (∀ piece, pieceAt (sequenceSections source) (tree source forest realizes) piece = (source.pieces piece).1) ∧
    (leafForest (sequenceSections source) (tree source forest realizes)).Realizes
      (source.pieces (equation588FirstPositiveLayer ell)).1 :=
  Classical.choose_spec (prefix_exists source forest realizes ell.1 le_rfl H source.terminalRoot_eq.symm)

/-- An actual ORIGINAL source choice containing all the input pieces and
its full realizing leaf forest. No source condition is assumed in advance. -/
def sourceChoice : SourceChoice (sequenceSections source) ell.1 H :=
  ⟨tree source forest realizes, (realizesFirst_iff_leaf (sequenceSections source)
    (tree source forest realizes) (equation588FirstPositiveLayer ell) rfl).mpr (by
      rw [(tree_spec source forest realizes).2.1 (equation588FirstPositiveLayer ell)]
      exact (tree_spec source forest realizes).2.2)⟩

private theorem sequence_ext
    (first second : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (rootEq : first.roots = second.roots)
    (pieceEq : ∀ piece, (first.pieces piece).1 = (second.pieces piece).1) : first = second := by
  cases first with
  | mk roots pieces descends terminal =>
    cases second with
    | mk otherRoots otherPieces otherDescends otherTerminal =>
      cases rootEq
      have same : pieces = otherPieces := funext (fun piece => Subtype.ext (pieceEq piece))
      cases same
      rfl

/-- Reading the constructed original choice returns the ACTUAL supplied
sequence, with identical pieces and every literal intermediate boundary. -/
theorem sequence_sourceChoice :
    sequence (sequenceSections source) (sourceChoice source forest realizes) = source := by
  apply sequence_ext
  · exact funext (tree_spec source forest realizes).1
  · exact (tree_spec source forest realizes).2.1

end
end Boltzmann.HardSphere.Equation587OriginalSequenceEncoding
