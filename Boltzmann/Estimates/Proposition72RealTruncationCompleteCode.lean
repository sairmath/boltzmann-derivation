module

public import Boltzmann.Estimates.Proposition72RealTruncationFiniteLayers
public import Boltzmann.HardSphere.Proposition72NumericalProfiles

/-!
# Read the complete original truncation code at its actual numerical profile

Every original incidence code, root subset, adjacent matching pair, bottom
initial-link pair and terminal root label enters the EXISTING full finite
carrier. The original real source supplies its line bound. This constructs
the actual reader and its exact readbacks, not yet a whole-molecule class
injection: reconstruction across an exceptional top remains separate.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10
open Classical Boltzmann.HardSphere
noncomputable section

namespace RealScaleTruncationFClauses

variable {scales : RealScaleSequence} {Gamma : ℕ}
variable {ell : PositiveCumulantLayerIndex scales.layers} {M : LabeledMolecule}
variable (source : RealScaleTruncationFClauses scales Gamma ell M)
variable (dimension : 1 ≤ scales.dimension)
variable (small : (Gamma : ℝ) + 2 ≤ |Real.log scales.epsilon|)
variable {H : Finset ℕ} (rootSet : M.labels.rootLabelSet M.data.layers = H)

/-- The actual complete original graph code, without top B/D or any
coding/counting conclusion added to the exceptional source. -/
def fullCode : Proposition72FullCodeChoices
    (PositiveCumulantLayerIndex ell.1) (Proposition72CodeInterface ell)
    source.atomProfile source.extraProfile source.rootProfile scales.proposition72LineCap
    (proposition72InterfaceLower ell) (proposition72InterfaceUpper ell)
    (proposition72FirstLayer ell) (proposition72LastLayer ell)
    M.initialLinkParticleNumber H := by
  refine ⟨source.finiteLayerFamily dimension small, ?_, ?_, ?_, ?_⟩
  · intro k
    exact ⟨(source.finitePresentation dimension small k).roots,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        source.finitePresentation_roots_card dimension small k⟩⟩
  · intro boundary
    exact ⟨proposition72MatchingGraph
      (proposition72ActualAdjacentLayerMatching M.data
        (source.physicalLayer (proposition72InterfaceLower ell boundary))
        (source.physicalLayer (proposition72InterfaceUpper ell boundary))
        (proposition72Interface_adjacent ell boundary))
      (source.finitePresentation dimension small (proposition72InterfaceLower ell boundary)).lines
      (source.finitePresentation dimension small (proposition72InterfaceUpper ell boundary)).lines,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, proposition72MatchingGraph_card _ _ _⟩⟩
  · exact ⟨(source.finitePresentation dimension small (proposition72FirstLayer ell)).links,
      source.finitePresentation_first_links_card_le dimension small⟩
  · let presentation := source.finitePresentation dimension small (proposition72LastLayer ell)
    exact ⟨presentation.rootLabelGraph, Finset.mem_powersetCard.mpr
      ⟨presentation.rootLabelGraph_subset H (source.finitePresentation_terminal_rootSet dimension small rootSet),
      presentation.rootLabelGraph_card.trans (presentation.roots_card.symm.trans
        (source.finitePresentation_roots_card dimension small (proposition72LastLayer ell)))⟩⟩

/-- Every original root-subset coordinate remains in the full code. -/
theorem fullCode_roots (k : PositiveCumulantLayerIndex ell.1) :
    ((source.fullCode dimension small rootSet).2.1 k).1 =
      (source.finitePresentation dimension small k).roots := rfl

/-- Every true adjacent pair is retained, not merely two selected subsets. -/
theorem fullCode_matching (boundary : Proposition72CodeInterface ell) :
    ((source.fullCode dimension small rootSet).2.2.1 boundary).1 =
      proposition72MatchingGraph
        (proposition72ActualAdjacentLayerMatching M.data
          (source.physicalLayer (proposition72InterfaceLower ell boundary))
          (source.physicalLayer (proposition72InterfaceUpper ell boundary))
          (proposition72Interface_adjacent ell boundary))
        (source.finitePresentation dimension small (proposition72InterfaceLower ell boundary)).lines
        (source.finitePresentation dimension small (proposition72InterfaceUpper ell boundary)).lines := rfl

/-- The bottom decoration is the complete original initial-link pair set. -/
theorem fullCode_initialLinks :
    (source.fullCode dimension small rootSet).2.2.2.1.1 =
      (source.finitePresentation dimension small (proposition72FirstLayer ell)).links := rfl

/-- Only the original terminal root-label graph is stored, unchanged. -/
theorem fullCode_terminalLabels :
    (source.fullCode dimension small rootSet).2.2.2.2.1 =
      (source.finitePresentation dimension small (proposition72LastLayer ell)).rootLabelGraph := rfl

/-- Actual original numerical counts supply a member of the existing whole
finite profile union; no auxiliary quotient or realized-class count is used. -/
def profiledCode (totalAtoms rho : ℕ)
    (atoms : M.data.incidence.atomCount = totalAtoms) (budget : M.definition71Rho = rho) :
    Proposition72ProfiledCodeChoices
      (PositiveCumulantLayerIndex ell.1) (Proposition72CodeInterface ell)
      totalAtoms rho scales.proposition72LineCap
      (proposition72InterfaceLower ell) (proposition72InterfaceUpper ell)
      (proposition72FirstLayer ell) (proposition72LastLayer ell) H :=
  ⟨⟨⟨source.atomProfile, source.extraProfile, source.rootProfile, M.initialLinkParticleNumber⟩,
      source.atomProfile_sum.trans atoms, source.profile_rho.trans budget⟩,
    source.fullCode dimension small rootSet⟩

end RealScaleTruncationFClauses
end
end Boltzmann.Molecule.Section10
