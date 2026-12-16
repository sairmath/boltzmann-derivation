module

public import Boltzmann.HardSphere.Proposition72ActualFiniteLayers

/-!
# Every actual original representative enters the complete finite carrier

All coordinates are actual readers on the SAME canonical line carriers:
root subsets, every original adjacent matching pair, every bottom initial
link pair and the terminal literal root labels. Their prescribed sizes
are proved from the original numerical profile. No realization, decoding,
interface-square, or target counting conclusion is an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule
noncomputable section

variable (parameters : Proposition325Parameters)
variable (ell : PositiveCumulantLayerIndex parameters.L)
variable (M : LabeledMolecule)
variable (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M)
variable (P : ℕ) (lineBound : M.data.incidence.lineCount ≤ P)
variable {H : Finset ℕ} (rootSet : M.labels.rootLabelSet M.data.layers = H)

private abbrev codes := proposition72ActualFiniteLayerFamily parameters ell M representative P lineBound
private abbrev presentation (k : PositiveCumulantLayerIndex ell.1) :=
  proposition72ActualFinitePresentation parameters ell M representative P lineBound k

/-- All actual original layer root subsets in their full finite carriers. -/
def proposition72ActualFiniteRootSubsets :
    ∀ k, Proposition72RootSubsetChoices
      ((codes parameters ell M representative P lineBound) k).realized
      (proposition72OriginalRootProfile parameters ell M representative k) :=
  fun k => ⟨(presentation parameters ell M representative P lineBound k).roots,
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      proposition72ActualFinitePresentation_roots_card parameters ell M representative P lineBound k⟩⟩

/-- All genuine adjacent matchings in the same two complete canonical line
carriers. Every alternative pair graph is included in the ambient carrier. -/
def proposition72ActualFiniteMatchingGraphs :
    ∀ boundary : Proposition72CodeInterface ell, Proposition72MatchingGraphChoices
      ((codes parameters ell M representative P lineBound) (proposition72InterfaceLower ell boundary)).realized.Line
      ((codes parameters ell M representative P lineBound) (proposition72InterfaceUpper ell boundary)).realized.Line
      (proposition72OriginalRootProfile parameters ell M representative (proposition72InterfaceLower ell boundary)) :=
  fun boundary =>
    ⟨proposition72MatchingGraph
      (proposition72ActualAdjacentLayerMatching M.data
        (layerCutSourcePhysicalLayer parameters ell M representative (proposition72InterfaceLower ell boundary))
        (layerCutSourcePhysicalLayer parameters ell M representative (proposition72InterfaceUpper ell boundary))
        (proposition72Interface_adjacent ell boundary))
      (presentation parameters ell M representative P lineBound (proposition72InterfaceLower ell boundary)).lines
      (presentation parameters ell M representative P lineBound (proposition72InterfaceUpper ell boundary)).lines,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, proposition72MatchingGraph_card _ _ _⟩⟩

/-- All original initial-link pairs, in exactly the first finite code's
canonical line coordinates, with the original support budget s0. -/
def proposition72ActualFiniteInitialLinks :
    Proposition72CanonicalInitialLinkChoices
      ((codes parameters ell M representative P lineBound) (proposition72FirstLayer ell)).realized
      M.initialLinkParticleNumber :=
  ⟨(presentation parameters ell M representative P lineBound (proposition72FirstLayer ell)).links,
    proposition72ActualFinitePresentation_first_links_card_le parameters ell M representative P lineBound⟩

/-- Only the terminal original root labels are stored, with their exact
original root count and fixed literal label fiber H. -/
def proposition72ActualFiniteTerminalLabels :
    Proposition72RootLabelGraphChoices
      ((codes parameters ell M representative P lineBound) (equation587TerminalPositiveLayer ell)).realized H
      (proposition72OriginalRootProfile parameters ell M representative (equation587TerminalPositiveLayer ell)) :=
  ⟨(presentation parameters ell M representative P lineBound (equation587TerminalPositiveLayer ell)).rootLabelGraph,
    Finset.mem_powersetCard.mpr ⟨
      (presentation parameters ell M representative P lineBound (equation587TerminalPositiveLayer ell)).rootLabelGraph_subset
        H (proposition72ActualFinitePresentation_terminal_rootSet parameters ell M representative P lineBound rootSet),
      (presentation parameters ell M representative P lineBound (equation587TerminalPositiveLayer ell)).rootLabelGraph_card.trans
        ((presentation parameters ell M representative P lineBound (equation587TerminalPositiveLayer ell)).roots_card.symm.trans
          (proposition72ActualFinitePresentation_roots_card parameters ell M representative P lineBound
            (equation587TerminalPositiveLayer ell)))⟩⟩

/-- Every original representative with its proved complete line bound
enters the WHOLE finite dependent carrier at its ORIGINAL numerical profile.
All decorations are the actual readers used by labeled reconstruction. -/
def proposition72ActualCompleteFiniteCode :
    Proposition72FullCodeChoices (PositiveCumulantLayerIndex ell.1) (Proposition72CodeInterface ell)
      (proposition72OriginalAtomProfile parameters ell M representative)
      (proposition72OriginalExtraProfile parameters ell M representative)
      (proposition72OriginalRootProfile parameters ell M representative) P
      (proposition72InterfaceLower ell) (proposition72InterfaceUpper ell)
      (proposition72FirstLayer ell) (equation587TerminalPositiveLayer ell)
      M.initialLinkParticleNumber H :=
  ⟨codes parameters ell M representative P lineBound,
    proposition72ActualFiniteRootSubsets parameters ell M representative P lineBound,
    proposition72ActualFiniteMatchingGraphs parameters ell M representative P lineBound,
    proposition72ActualFiniteInitialLinks parameters ell M representative P lineBound,
    proposition72ActualFiniteTerminalLabels parameters ell M representative P lineBound rootSet⟩

/-- The complete reader retains every original root-subset coordinate. -/
theorem proposition72ActualCompleteFiniteCode_roots (k : PositiveCumulantLayerIndex ell.1) :
    (((proposition72ActualCompleteFiniteCode parameters ell M representative P lineBound rootSet).2.1) k).1 =
      (presentation parameters ell M representative P lineBound k).roots := rfl

/-- The complete reader retains the entire original initial-link pair set. -/
theorem proposition72ActualCompleteFiniteCode_initialLinks :
    (proposition72ActualCompleteFiniteCode parameters ell M representative P lineBound rootSet).2.2.2.1.1 =
      (presentation parameters ell M representative P lineBound (proposition72FirstLayer ell)).links := rfl

/-- The complete reader retains exactly the original terminal label graph. -/
theorem proposition72ActualCompleteFiniteCode_terminalLabels :
    (proposition72ActualCompleteFiniteCode parameters ell M representative P lineBound rootSet).2.2.2.2.1 =
      (presentation parameters ell M representative P lineBound (equation587TerminalPositiveLayer ell)).rootLabelGraph := rfl

end
end Boltzmann.HardSphere
