module

public import Boltzmann.Molecule.ActualTerminalSourceFactors
public import Boltzmann.Molecule.Definition73AssociatedDomainNormalization

/-!
# Each actual terminal retains its own original epsilon normalization

The complete terminal atom and STAR partitions give the integer exponent
sum and exact real prefactor product, including isolated empty components.
No real power is rounded and no fixed end becomes an integrated variable.
The literal inherited terminal profile product is normalized one terminal
at a time. This is the scalar input to the actual joint-profile consumer,
not a singular kernel identity by itself.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalNormalization

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalAtomPartition ActualTerminalStarOrigin ActualTerminalSourceFactors
open ActualCutTreeRegularContact ActualTreeConsumedMasks ActualTerminalLocalLaws
open scoped ENNReal

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)

theorem atomCount_sum :
    (∑ terminal : TerminalComponent tree,
      (terminalData tree terminal).incidence.atomCount) = data.incidence.atomCount := by
  simpa only [Fintype.card_sigma, Identity.card] using
    Fintype.card_congr (terminalAtomSigmaEquiv tree)

theorem starEdges_card_sum :
    (∑ terminal : TerminalComponent tree,
      (terminalData tree terminal).incidence.starEdges.card) = data.incidence.starEdges.card := by
  simpa only [Fintype.card_sigma, fintypeCard_definition73StarEdge] using
    Fintype.card_congr (terminalStarSigmaEquiv tree)

theorem associatedEpsilonExponent_sum (d : ℕ) :
    (∑ terminal : TerminalComponent tree,
      definition73AssociatedEpsilonExponent d (terminalData tree terminal).incidence) =
      definition73AssociatedEpsilonExponent d data.incidence := by
  have edges : (∑ terminal : TerminalComponent tree,
      ((terminalData tree terminal).incidence.starEdges.card : ℤ)) =
      (data.incidence.starEdges.card : ℤ) := by exact_mod_cast starEdges_card_sum tree
  have atoms : (∑ terminal : TerminalComponent tree,
      ((terminalData tree terminal).incidence.atomCount : ℤ)) =
      (data.incidence.atomCount : ℤ) := by exact_mod_cast atomCount_sum tree
  unfold definition73AssociatedEpsilonExponent
  simp only [RawIncidence.atomNumber_eq_atomCount]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, edges, atoms]

theorem associatedEpsilonFactor_prod (d : ℕ) {epsilon : ℝ} (nonzero : epsilon ≠ 0) :
    (∏ terminal : TerminalComponent tree,
      definition73AssociatedEpsilonFactor d (terminalData tree terminal).incidence epsilon) =
      definition73AssociatedEpsilonFactor d data.incidence epsilon := by
  have multiplication (terminals : Finset (TerminalComponent tree)) :
      (∏ terminal ∈ terminals,
        epsilon ^ definition73AssociatedEpsilonExponent d (terminalData tree terminal).incidence) =
      epsilon ^ (∑ terminal ∈ terminals,
        definition73AssociatedEpsilonExponent d (terminalData tree terminal).incidence) := by
    induction terminals using Finset.induction_on with
    | empty => simp
    | @insert terminal terminals absent induction =>
        rw [Finset.prod_insert absent, Finset.sum_insert absent, induction, zpow_add₀ nonzero]
  exact (multiplication Finset.univ).trans
    (congrArg (fun exponent : ℤ => epsilon ^ exponent) (associatedEpsilonExponent_sum tree d))

/-- Literal product: every terminal carries its OWN original coefficient. -/
def normalizedTerminalOutputProduct (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (vectors : data.incidence.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (input : Definition73RealAssociatedVariables d data.incidence) : ℝ≥0∞ :=
  ∏ terminal : TerminalComponent tree,
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d
      (terminalData tree terminal).incidence epsilon) *
    definition73AllEdgeProfileFluxProduct
      (terminalPresentations tree presentations terminal) epsilon
      (inheritedTerminalProfiles tree d presentations vectors radial terminal)
      (terminalState tree d originalFixed input terminal)

theorem normalizedTerminalOutputProduct_eq_scalar (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon)
    (vectors : data.incidence.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (input : Definition73RealAssociatedVariables d data.incidence) :
    normalizedTerminalOutputProduct tree d presentations epsilon vectors radial originalFixed input =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        terminalOutputProduct tree d presentations epsilon vectors radial originalFixed input := by
  unfold normalizedTerminalOutputProduct terminalOutputProduct
  rw [Finset.prod_mul_distrib]
  congr 1
  have nonnegative (terminal : TerminalComponent tree) :
      0 ≤ definition73AssociatedEpsilonFactor d (terminalData tree terminal).incidence epsilon :=
    (zpow_pos positive _).le
  rw [← ENNReal.ofReal_prod_of_nonneg
    (fun terminal (_ : terminal ∈ (Finset.univ : Finset (TerminalComponent tree))) =>
      nonnegative terminal)]
  exact congrArg ENNReal.ofReal (associatedEpsilonFactor_prod tree d positive.ne')

end

end Boltzmann.Molecule.ActualTerminalNormalization
