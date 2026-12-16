module

public import Boltzmann.HardSphere.Section15TerminalAnchoredBoundary

/-!
# A concrete coherent exceptional sequence with anchored terminal labels

Source: the unlabeled lower-class convention before (5.88) and the
exceptional merge in (5.100). The root family below is constructed from
the real transported boundaries, including the initial index zero.
The previous-root and current-root descriptions agree on every adjacent
interface, and the terminal root set is exactly the original H.

The resulting structural sequence retains every molecule's raw data;
only auxiliary lower names and their displayed boundary indices change.
This is not yet a summation-index bijection or an integral identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralSequence
open Boltzmann.Molecule
noncomputable section
open Classical

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (sequence : Section15StructuralSequence parameters ell H)

private def firstIndex : PositiveCumulantLayerIndex ell.1 :=
  ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, (Finset.mem_Icc.mp ell.2).1⟩⟩

/-- Every displayed boundary is the image of the original actual boundary. -/
def terminalAnchoredRoots (index : CumulantLayerIndex ell.1) : Finset ℕ :=
  if positive : 1 ≤ index.1 then
    let layer : PositiveCumulantLayerIndex ell.1 :=
      ⟨index.1, Finset.mem_Icc.mpr ⟨positive, (Finset.mem_Icc.mp index.2).2⟩⟩
    (sequence.terminalAnchoredPiece layer).labels.rootLabelSet
      (sequence.terminalAnchoredPiece layer).data.layers
  else sequence.terminalAnchoredPreviousRoots (firstIndex (ell := ell))

theorem terminalAnchoredRoots_current (k : PositiveCumulantLayerIndex ell.1) :
    sequence.terminalAnchoredRoots (equation587CurrentRootIndex k) =
      (sequence.terminalAnchoredPiece k).labels.rootLabelSet (sequence.terminalAnchoredPiece k).data.layers := by
  simp only [terminalAnchoredRoots, equation587CurrentRootIndex_value,
    dite_eq_left (Finset.mem_Icc.mp k.2).1]

/-- The incoming root family is the SAME finite image already shown to
have exactly the old selected-line carrier and cardinality. -/
theorem terminalAnchoredRoots_previous (k : PositiveCumulantLayerIndex ell.1) :
    sequence.terminalAnchoredRoots (equation587PreviousRootIndex k) =
      sequence.terminalAnchoredPreviousRoots k := by
  by_cases first : k.1 = 1
  · have index : k = firstIndex (ell := ell) := Subtype.ext first
    subst k
    simp [terminalAnchoredRoots, equation587PreviousRootIndex_value, firstIndex]
  · have positive : 1 ≤ k.1 - 1 := by have lower := (Finset.mem_Icc.mp k.2).1; omega
    let previous : PositiveCumulantLayerIndex ell.1 :=
      ⟨k.1 - 1, Finset.mem_Icc.mpr ⟨positive,
        (Nat.sub_le k.1 1).trans (Finset.mem_Icc.mp k.2).2⟩⟩
    have adjacent : previous.1 + 1 = k.1 := by
      have lower := (Finset.mem_Icc.mp k.2).1
      change k.1 - 1 + 1 = k.1
      omega
    change sequence.terminalAnchoredRoots (equation587CurrentRootIndex previous) = _
    rw [sequence.terminalAnchoredRoots_current]
    exact sequence.terminalAnchoredBoundary_adjacent previous k adjacent

theorem terminalAnchoredRoots_terminal :
    sequence.terminalAnchoredRoots (section15StructuralTerminalIndex ell.1) = H := by
  change sequence.terminalAnchoredRoots
    (equation587CurrentRootIndex (equation587TerminalPositiveLayer ell)) = H
  rw [sequence.terminalAnchoredRoots_current]
  exact sequence.terminalAnchoredBoundary_terminal

/-- An actual structural sequence, with no inherited-label kernel input. -/
def terminalAnchoredSequence : Section15StructuralSequence parameters ell H where
  roots := sequence.terminalAnchoredRoots
  pieces k := ⟨sequence.terminalAnchoredPiece k, sequence.piece_singleLayer k,
    (sequence.terminalAnchoredRoots_current k).symm⟩
  previousRoot_subset_labelSet k := by
    rw [sequence.terminalAnchoredRoots_previous k]
    exact sequence.terminalAnchoredPreviousRoots_subset k
  terminalRoot_eq := sequence.terminalAnchoredRoots_terminal

theorem terminalAnchoredSequence_piece_data (k : PositiveCumulantLayerIndex ell.1) :
    (sequence.terminalAnchoredSequence.pieces k).1.data = (sequence.pieces k).1.data := rfl

/-- Each incoming root count is unchanged, including the zero boundary. -/
theorem terminalAnchoredSequence_previousRoot_card (k : PositiveCumulantLayerIndex ell.1) :
    (sequence.terminalAnchoredSequence.roots (equation587PreviousRootIndex k)).card =
      (sequence.roots (equation587PreviousRootIndex k)).card := by
  change (sequence.terminalAnchoredRoots _).card = _
  rw [sequence.terminalAnchoredRoots_previous]
  exact sequence.terminalAnchoredPreviousRoots_card k

/-- Literal current-root caps survive the change of auxiliary names. -/
theorem terminalAnchoredSequence_currentRoot_card (k : PositiveCumulantLayerIndex ell.1) :
    (sequence.terminalAnchoredSequence.roots (equation587CurrentRootIndex k)).card =
      (sequence.roots (equation587CurrentRootIndex k)).card := by
  change (sequence.terminalAnchoredRoots _).card = _
  rw [sequence.terminalAnchoredRoots_current]
  exact sequence.terminalAnchoredCurrentRoots_card k

/-- The new label-based interface chooses the SAME actual next-piece line.
This is an identity of participants, not merely a boundary-cardinality equality. -/
theorem terminalAnchoredSequence_interfaceLineEquiv
    (current next : PositiveCumulantLayerIndex ell.1) (adjacent : current.1 + 1 = next.1)
    (line : RootLine (sequence.pieces current).1.data.layers) :
    (sequence.terminalAnchoredSequence.interfaceLineEquiv current next adjacent line).1 =
      (sequence.interfaceLineEquiv current next adjacent line).1 := by
  apply (sequence.terminalAnchoredPieceLabels next).injective
  exact (sequence.terminalAnchoredSequence.interfaceLineEquiv_label current next adjacent line).trans
    (sequence.terminalAnchoredPieceLabels_interface current next adjacent line)

end
end Boltzmann.HardSphere.Section15StructuralSequence
