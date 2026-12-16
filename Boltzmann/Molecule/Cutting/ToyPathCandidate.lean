module

public import Boltzmann.Molecule.Cutting.ToyPathSequence
public import Boltzmann.HardSphere.Equation588CandidateTerminalRootCap

/-!
# The actual equation-(5.88) candidate of the two path pieces

The supplied parameter record is unchanged. Actual exact representatives,
the proved initial-link boundary and the inherited-label kernel construct
the existing candidate. Its complete exact F predicate follows from the
terminal three-root cap and the actual first-piece zero-link forest.
Membership in a separate outer label-query domain is not asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathSequence

open Boltzmann.HardSphere

noncomputable section

variable (parameters : Proposition325Parameters) (hL : 2 ≤ parameters.L)
variable (m : ℕ) (hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1)
variable (hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2)

/-- The existing candidate retains the actual two native source pieces and
the original label-matching kernel. -/
def candidate : LabeledMolecule :=
  equation588CandidateLabeledMolecule (sequence parameters hL m hcap₁ hcap₂)
    (inheritedLabelKernel parameters hL m hcap₁ hcap₂)

/-- The original first piece has no initial-link identity and hence its
actual bottom initial-link multigraph is a forest. -/
theorem firstPiece_bottom_forest :
    (pregluing parameters hL m hcap₁ hcap₂).firstPiece.data.BottomInitialLinkGraphIsForest
      (pregluing parameters hL m hcap₁ hcap₂).firstPiece.wellFormed := by
  apply bottomInitialLinkGraphIsForest_of_linkCount_eq_zero
  rw [pregluing_firstPiece]
  exact ToyPathLocal.lower_zero_links m 1 (Finset.Icc 1 (2 * m + 2))

/-- Full existing exact F membership of this actual candidate, using the
same Lambda/Gamma hierarchy as its two source representatives. -/
theorem candidate_exactF (hterminal : 3 ≤ parameters.A 2) :
    MoleculeData.ExactIsFRepresentative
      (parameters.fParameters (terminalLayer parameters hL))
      (candidate parameters hL m hcap₁ hcap₂) := by
  apply (equation588Candidate_exactIsFRepresentative_iff_terminalCap_and_firstForest
    (pregluing parameters hL m hcap₁ hcap₂)
    (inheritedLabelKernel parameters hL m hcap₁ hcap₂)).mpr
  exact ⟨by simpa only [terminalRoots_card, terminalLayer_val] using hterminal,
    firstPiece_bottom_forest parameters hL m hcap₁ hcap₂⟩

/-- The original terminal labels, including the two empty-tail roots,
remain the candidate's literal root-label set. -/
theorem candidate_rootLabelSet :
    (candidate parameters hL m hcap₁ hcap₂).labels.rootLabelSet
      (candidate parameters hL m hcap₁ hcap₂).data.layers = terminalRoots m :=
  equation588CandidateLabeledMolecule_rootLabelSet_eq
    (sequence parameters hL m hcap₁ hcap₂)
    (inheritedLabelKernel parameters hL m hcap₁ hcap₂)

/-- The exact quotient class of this candidate in its prescribed literal
root fiber; this does not supply the separate outer-domain label bound. -/
def sourceRootFiber (hterminal : 3 ≤ parameters.A 2) :
    Proposition325SourceExactFRootFiber parameters
      (terminalLayer parameters hL) (terminalRoots m) :=
  equation588CandidateSourceExactFRootFiberOfTerminalCap
    (pregluing parameters hL m hcap₁ hcap₂)
    (inheritedLabelKernel parameters hL m hcap₁ hcap₂)
    (by simpa only [terminalRoots_card, terminalLayer_val] using hterminal)
    (firstPiece_bottom_forest parameters hL m hcap₁ hcap₂)

end
end Boltzmann.Molecule.ToyPathSequence
