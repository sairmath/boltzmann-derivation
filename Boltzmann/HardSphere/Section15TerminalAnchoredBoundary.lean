module

public import Boltzmann.HardSphere.Section15TerminalAnchoredLabels

/-!
# Exact intermediate boundary transport under terminal anchoring

Source: the unlabeled convention preceding (5.88), its adjacent root
indices, and (5.100). Only auxiliary lower particle names change. Each
previous-root set is transported by the injective new labeling of the
SAME originally selected lines. Its cardinality and complete line pullback
are unchanged; adjacent transported boundary sets agree by the original
interface equivalence. Every terminal particle label, hence terminal H,
is retained. Regular lower predicates and original root descent transport
on identical molecule data. No integral or summation reindexing is claimed.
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

/-- Relabel only: every raw incidence, layer and initial link remains literal. -/
def terminalAnchoredPiece (k : PositiveCumulantLayerIndex ell.1) : LabeledMolecule where
  data := (sequence.pieces k).1.data
  wellFormed := (sequence.pieces k).1.wellFormed
  labels := sequence.terminalAnchoredPieceLabels k

/-- Transport the displayed incoming root set by its ORIGINAL selected lines. -/
def terminalAnchoredPreviousRoots (k : PositiveCumulantLayerIndex ell.1) : Finset ℕ :=
  ((sequence.pieces k).1.labels.linesLabeledBy
    (sequence.roots (equation587PreviousRootIndex k))).image
      (sequence.terminalAnchoredPieceLabels k)

theorem terminalAnchoredPreviousRoots_subset (k : PositiveCumulantLayerIndex ell.1) :
    sequence.terminalAnchoredPreviousRoots k ⊆ (sequence.terminalAnchoredPiece k).labels.labelSet := by
  intro label member
  obtain ⟨line, _selected, rfl⟩ := Finset.mem_image.mp member
  exact LineLabeling.mem_labelSet _ _ |>.mpr ⟨line, rfl⟩

/-- The full dependent incoming line carrier is unchanged, not just its size. -/
theorem terminalAnchoredPreviousLines (k : PositiveCumulantLayerIndex ell.1) :
    (sequence.terminalAnchoredPiece k).labels.linesLabeledBy
        (sequence.terminalAnchoredPreviousRoots k) =
      (sequence.pieces k).1.labels.linesLabeledBy (sequence.roots (equation587PreviousRootIndex k)) := by
  ext line
  rw [LineLabeling.mem_linesLabeledBy]
  constructor
  · rintro member
    obtain ⟨original, selected, same⟩ := Finset.mem_image.mp member
    have equal : original = line := (sequence.terminalAnchoredPieceLabels k).injective same
    exact equal ▸ selected
  · intro selected
    exact Finset.mem_image.mpr ⟨line, selected, rfl⟩

theorem terminalAnchoredPreviousRoots_card (k : PositiveCumulantLayerIndex ell.1) :
    (sequence.terminalAnchoredPreviousRoots k).card =
      (sequence.roots (equation587PreviousRootIndex k)).card := by
  unfold terminalAnchoredPreviousRoots
  rw [Finset.card_image_of_injective _ (sequence.terminalAnchoredPieceLabels k).injective]
  exact LineLabeling.card_linesLabeledBy_of_subset _ _ (sequence.previousRoot_subset_labelSet k)

/-- The outgoing root count also stays the original count, on the same root lines. -/
theorem terminalAnchoredCurrentRoots_card (k : PositiveCumulantLayerIndex ell.1) :
    ((sequence.terminalAnchoredPiece k).labels.rootLabelSet
      (sequence.terminalAnchoredPiece k).data.layers).card =
        (sequence.roots (equation587CurrentRootIndex k)).card := by
  rw [← sequence.piece_rootLabelSet k]
  simp only [LineLabeling.rootLabelSet, Finset.card_image_of_injective
    _ (sequence.terminalAnchoredPiece k).labels.injective,
    Finset.card_image_of_injective _ (sequence.pieces k).1.labels.injective]
  rfl

/-- The original interface proves exact equality of the newly named boundaries. -/
theorem terminalAnchoredBoundary_adjacent
    (current next : PositiveCumulantLayerIndex ell.1) (adjacent : current.1 + 1 = next.1) :
    (sequence.terminalAnchoredPiece current).labels.rootLabelSet
        (sequence.terminalAnchoredPiece current).data.layers =
      sequence.terminalAnchoredPreviousRoots next := by
  have index := equation587CurrentRootIndex_eq_previousRootIndex_of_succ current next adjacent
  ext label
  rw [LineLabeling.mem_rootLabelSet]
  constructor
  · rintro ⟨line, root, rfl⟩
    let matched := sequence.interfaceLineEquiv current next adjacent ⟨line, root⟩
    apply Finset.mem_image.mpr
    refine ⟨matched.1, ?_, ?_⟩
    · simpa only [← index] using matched.2
    · exact (sequence.terminalAnchoredPieceLabels_interface current next adjacent ⟨line, root⟩).symm
  · intro member
    obtain ⟨line, selected, labelEq⟩ := Finset.mem_image.mp member
    have selectedCurrent : line ∈ (sequence.pieces next).1.labels.linesLabeledBy
        (sequence.roots (equation587CurrentRootIndex current)) := by
      simpa only [index] using selected
    obtain ⟨root, matched⟩ := (sequence.interfaceLineEquiv current next adjacent).surjective
      ⟨line, selectedCurrent⟩
    refine ⟨root.1, root.2, ?_⟩
    exact (sequence.terminalAnchoredPieceLabels_interface current next adjacent root).trans
      ((congrArg (fun selected => sequence.terminalAnchoredPieceLabels next selected.1) matched).trans labelEq)

/-- The final literal root fiber is unchanged, including all terminal names. -/
theorem terminalAnchoredBoundary_terminal :
    (sequence.terminalAnchoredPiece (equation587TerminalPositiveLayer ell)).labels.rootLabelSet
      (sequence.terminalAnchoredPiece (equation587TerminalPositiveLayer ell)).data.layers = H := by
  have labels : (sequence.terminalAnchoredPiece (equation587TerminalPositiveLayer ell)).labels =
      (sequence.pieces (equation587TerminalPositiveLayer ell)).1.labels := by
    apply LineLabeling.ext
    exact sequence.terminalAnchoredPieceLabels_terminal
  rw [labels]
  exact (sequence.piece_rootLabelSet (equation587TerminalPositiveLayer ell)).trans
    sequence.terminalRoot_eq

/-- True regular qualification is retained at any originally regular piece;
there is no assertion of regularity at the exceptional terminal. -/
theorem terminalAnchoredPiece_regular (k : PositiveCumulantLayerIndex ell.1)
    (regular : Definition57ExactIsFRepresentativeAtRoot
      (parameters.definition57ParametersAt (equation587AmbientPositiveLayer ell k))
      k.1 (sequence.roots (equation587CurrentRootIndex k)) (sequence.pieces k).1) :
    Definition57ExactIsFRepresentativeAtRoot
      (parameters.definition57ParametersAt (equation587AmbientPositiveLayer ell k))
      k.1 ((sequence.terminalAnchoredPiece k).labels.rootLabelSet
        (sequence.terminalAnchoredPiece k).data.layers) (sequence.terminalAnchoredPiece k) := by
  obtain ⟨⟨positive, single, _roots, components, bounds, forest⟩, clusters⟩ := regular
  exact ⟨⟨positive, single, rfl, components, bounds, forest⟩, clusters⟩

/-- The original descent relation has the identical selected line set. -/
theorem terminalAnchoredPiece_rootDescends (k : PositiveCumulantLayerIndex ell.1)
    (descends : Definition514RootDescendsIntoLabels (sequence.pieces k).1
      (sequence.roots (equation587PreviousRootIndex k))) :
    Definition514RootDescendsIntoLabels (sequence.terminalAnchoredPiece k)
      (sequence.terminalAnchoredPreviousRoots k) := by
  refine ⟨sequence.terminalAnchoredPreviousRoots_subset k, ?_⟩
  rw [sequence.terminalAnchoredPreviousLines k]
  exact descends.2

end
end Boltzmann.HardSphere.Section15StructuralSequence
