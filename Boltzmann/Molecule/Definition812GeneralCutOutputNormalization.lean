module

public import Boltzmann.Molecule.Definition812GeneralCutOutputVolume

/-!
# Literal prefactor partition for actual general-cut outputs

The original integrated-edge and atom carrier equivalences precede these
count consequences. They give the exact integer exponent in (7.6), and
the multiplicative prefactor required in Proposition 8.14, for the two
actual GENERAL outputs in free/fixed order. No natural subtraction,
fullness or atom-nonemptiness assumption is used. Splitting arbitrary
integer powers at epsilon zero is not asserted; nonzero epsilon is the
precise algebraic premise and includes the paper's positive diameter.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.GeneralCutOutputNormalization

open GeneralCutComponents GeneralCutOutputCarriers GeneralCutOutputVolume

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "Free" => MoleculeData.incidence (generalCutOutputData data wellFormed selection true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wellFormed selection false)

/-- Exact integrated-edge counting follows from the literal original-label
equivalence, not an independently assumed output count. -/
theorem generalCutOutput_starEdges_card_add :
    (Free).starEdges.card + (Fixed).starEdges.card = data.incidence.starEdges.card := by
  simpa only [Fintype.card_sum, fintypeCard_definition73StarEdge] using
    Fintype.card_congr (generalCutOutputOriginalStarSumEquiv data wellFormed selection)

/-- Every same original atom occurs in exactly one standalone output. -/
theorem generalCutOutput_atomCount_add :
    (Free).atomCount + (Fixed).atomCount = data.incidence.atomCount := by
  simpa only [Fintype.card_sum, Identity.card] using
    Fintype.card_congr (generalCutOutputAtomSumEquiv data wellFormed selection)

/-- The literal INTEGER epsilon exponent adds, with all inherited fixed
ends and empty edge components retained. -/
theorem generalCutOutput_associatedEpsilonExponent_add (d : ℕ) :
    definition73AssociatedEpsilonExponent d Free +
      definition73AssociatedEpsilonExponent d Fixed =
        definition73AssociatedEpsilonExponent d data.incidence := by
  have edgeCounts := generalCutOutput_starEdges_card_add data wellFormed selection
  have atomCounts := generalCutOutput_atomCount_add data wellFormed selection
  unfold definition73AssociatedEpsilonExponent
  simp only [RawIncidence.atomNumber_eq_atomCount]
  rw [← edgeCounts, ← atomCounts]
  push_cast
  ring

/-- Exact prefactor multiplication, in the required free/fixed order.
Nonzero is necessary for the unrestricted integer-power algebra at zero. -/
theorem generalCutOutput_associatedEpsilonFactor_mul (d : ℕ) {epsilon : ℝ}
    (nonzero : epsilon ≠ 0) :
    definition73AssociatedEpsilonFactor d Free epsilon *
      definition73AssociatedEpsilonFactor d Fixed epsilon =
        definition73AssociatedEpsilonFactor d data.incidence epsilon := by
  unfold definition73AssociatedEpsilonFactor
  rw [← zpow_add₀ nonzero,
    generalCutOutput_associatedEpsilonExponent_add data wellFormed selection d]

end
end Boltzmann.Molecule.MoleculeData.GeneralCutOutputNormalization
