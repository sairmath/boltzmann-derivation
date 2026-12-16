module

public import Boltzmann.HardSphere.Equation587OriginalRecursiveRealization
public import Boltzmann.HardSphere.Equation587OriginalTreeRelabeling
public import Boltzmann.HardSphere.Equation587OriginalChoiceCoordinates

/-!
# Actual piece and boundary maps of the full recursive source equivalence

Every piece map below is the original choiceDataIso at that recursive
node. Its outgoing and incoming label laws use the same recursively
induced boundary correspondence. The entire source tree and all original
fixed/free end data are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Equation587OriginalTreePieceTransport
open Classical Boltzmann.Molecule
open Equation587OriginalClassSections Equation587OriginalRecursiveChoices
open Equation587OriginalChoiceNaturality Equation587OriginalChoiceCoordinates
open Equation587OriginalRootRelabeling Equation587OriginalTreeRelabeling
open Equation587OriginalRecursiveRealization
noncomputable section

variable {parameters : Proposition325Parameters} (first second : Sections parameters)

/-- Each boundary uses the actual recursive incoming correspondence. The
extension outside that boundary is only used to state its label action. -/
def boundaryPermutation : {layer : ℕ} → {roots targetRoots : Finset ℕ} →
    ({label : ℕ // label ∈ roots} ≃ {label : ℕ // label ∈ targetRoots}) →
    Tree first layer roots → CumulantLayerIndex layer → Equiv.Perm ℕ
  | 0, _, _, names, _, _ => rootPermutation names
  | layer + 1, roots, targetRoots, names, tree, index =>
      if lower : index.1 ≤ layer then
        boundaryPermutation
          (choicePreviousEquiv (first (layer + 1) roots) (second (layer + 1) targetRoots) names tree.1)
          tree.2 ⟨index.1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, lower⟩⟩
      else rootPermutation names

/-- The final boundary correspondence is the specified root map. -/
theorem boundaryPermutation_terminal {layer : ℕ} {roots targetRoots : Finset ℕ}
    (names : {label : ℕ // label ∈ roots} ≃ {label : ℕ // label ∈ targetRoots})
    (tree : Tree first layer roots) :
    boundaryPermutation first second names tree
      ⟨layer, Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩⟩ = rootPermutation names := by
  cases layer with
  | zero => rfl
  | succ layer =>
      change (if lower : layer + 1 ≤ layer then _ else rootPermutation names) = _
      exact dite_eq_right (by omega)

/-- A complete data map with its two actual boundary label laws. Incoming
labels range over the original selected boundary, including consumed ends. -/
structure PieceTransport (source target : LabeledMolecule)
    (current previous : Equiv.Perm ℕ) (incoming : Finset ℕ) where
  dataIso : MoleculeDataIso source.data target.data
  rootLabel : ∀ line, source.data.layers.IsRootLine line →
    target.labels (dataIso.incidenceIso.lineEquiv line) = current (source.labels line)
  previousLabel : ∀ line, source.labels line ∈ incoming →
    target.labels (dataIso.incidenceIso.lineEquiv line) = previous (source.labels line)

/-- Read the SAME actual choice isomorphism at every positive layer. Both
boundary laws are derived recursively, with no interface-square premise. -/
def pieceTransport : ∀ {layer : ℕ} {roots targetRoots : Finset ℕ}
    (names : {label : ℕ // label ∈ roots} ≃ {label : ℕ // label ∈ targetRoots})
    (tree : Tree first layer roots) (piece : PositiveCumulantLayerIndex layer),
    PieceTransport (pieceAt first tree piece)
      (pieceAt second (treeEquiv first second layer names tree) piece)
      (boundaryPermutation first second names tree (equation587CurrentRootIndex piece))
      (boundaryPermutation first second names tree (equation587PreviousRootIndex piece))
      (rootsAt first tree (equation587PreviousRootIndex piece))
  | 0, _, _, _, _, piece => False.elim (by have bounds := Finset.mem_Icc.mp piece.2; omega)
  | layer + 1, roots, targetRoots, names, tree, piece => by
      have previousBound : piece.1 - 1 ≤ layer := by
        have bounds := Finset.mem_Icc.mp piece.2
        omega
      by_cases lower : piece.1 ≤ layer
      · simp only [pieceAt, rootsAt, boundaryPermutation, equation587CurrentRootIndex_value,
          equation587PreviousRootIndex_value, dite_eq_left lower, dite_eq_left previousBound]
        exact pieceTransport
            (choicePreviousEquiv (first (layer + 1) roots) (second (layer + 1) targetRoots) names tree.1)
            tree.2 ⟨piece.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp piece.2).1, lower⟩⟩
      · have previousValue : piece.1 - 1 = layer := by
          have bounds := Finset.mem_Icc.mp piece.2
          omega
        have index : (⟨piece.1 - 1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, previousBound⟩⟩ :
            CumulantLayerIndex layer) = ⟨layer, Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩⟩ :=
          Subtype.ext previousValue
        simp only [pieceAt, rootsAt, boundaryPermutation, equation587CurrentRootIndex_value,
          equation587PreviousRootIndex_value, dite_eq_right lower, dite_eq_left previousBound]
        rw [index]
        have terminalRoots : rootsAt first tree.2
            ⟨layer, Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩⟩ =
            (choiceLiteralEquiv (first (layer + 1) roots) tree.1).2.1 :=
          rootsAt_terminal first tree.2
        rw [terminalRoots, boundaryPermutation_terminal]
        refine ⟨choiceDataIso (first (layer + 1) roots) (second (layer + 1) targetRoots) names tree.1,
          choice_rootLabel (first (layer + 1) roots) (second (layer + 1) targetRoots) names tree.1, ?_⟩
        intro line belongs
        exact (choicePermutation_label (first (layer + 1) roots) (second (layer + 1) targetRoots)
          names tree.1 line).symm.trans
            (rootPermutation_apply
              (choicePreviousEquiv (first (layer + 1) roots) (second (layer + 1) targetRoots) names tree.1)
              ⟨_, belongs⟩).symm

end
end Boltzmann.HardSphere.Equation587OriginalTreePieceTransport
