module

public import Boltzmann.Estimates.Prop1217ActualSparsePrefixCost

/-!
# Full original OWN family cost for sparse actual witness cells

Sum the actual classifier sizes over every original position-independent
OWN replacement, using the proved candidate-family bound. The whole bound
uses only the original pre-deletion atoms, initial support and slot budget.
For the corrected half selector, the source-derived budget bound replaces
rhoThird by the original full rho. No final family-count inequality or
polylogarithmic size estimate is assumed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutComponents
open scoped BigOperators

/-- Sum the actual sparse/far case counts over the whole original OWN
candidate family, with all costs in the genuine original pre-O carriers. -/
theorem q1217_actual_sparse_original_family_cost (M N : LabeledMolecule)
    (trace : ODeletionPrefix M.data N.data) (lowest : N.data.layers.bounds.ellLo = 1)
    (A : AtomSubmolecule N.data) {d : ℕ} (D : N.data.incidence.SplittingData d)
    (T : (generalCutOutputData N.data N.wellFormed A true).incidence.proposition1217Tally) (k : ℕ) :
    (∑ candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet N)),
      (q1217ActualSparseFarSplitting N lowest A candidate D T k).numCases) ≤
        (initialLinkLabelSet M).card ^ (2 * (initialLinkLabelSet M).card) *
          ((1920 * M.data.incidence.atomCount ^ 7 + 1) ^ k * 2 ^ (initialLinkLabelSet M).card) := by
  have family := InitialLinkReplacement.card_le_pow
    (V := Equation571InitialVertex (initialLinkLabelSet N))
  simp only [Equation571InitialVertex, Fintype.card_coe] at family
  rw [q1217_actual_prefix_initial_label_count M N trace] at family
  calc
    _ ≤ ∑ _candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet N)),
        (1920 * M.data.incidence.atomCount ^ 7 + 1) ^ k * 2 ^ (initialLinkLabelSet M).card :=
      Finset.sum_le_sum (fun candidate _ => q1217_actual_sparse_far_original_cost M N trace lowest A candidate D T k)
    _ = Fintype.card (InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet N))) *
        ((1920 * M.data.incidence.atomCount ^ 7 + 1) ^ k * 2 ^ (initialLinkLabelSet M).card) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ family

/-- The actual half-selector choice gives the entire sparse OWN family a
cost with exponent at most the original full rho, proved from the source. -/
theorem q1217_actual_half_sparse_original_family_cost
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M) (trace : ODeletionPrefix M.data N.data)
    (R : N.data.layers.Refinement) {K : LayerSelectionConstants}
    (upper : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower upper) (six : 2 ≤ K.cSix)
    (A : AtomSubmolecule N.data) {d : ℕ} (D : N.data.incidence.SplittingData d)
    (T : (generalCutOutputData N.data N.wellFormed A true).incidence.proposition1217Tally) :
    (∑ candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet N)),
      (q1217ActualSparseFarSplitting N (trace.bounds_eq ▸ member.1) A candidate D T lower.rhoThird).numCases) ≤
        (initialLinkLabelSet M).card ^ (2 * (initialLinkLabelSet M).card) *
          ((1920 * M.data.incidence.atomCount ^ 7 + 1) ^ M.definition71Rho *
            2 ^ (initialLinkLabelSet M).card) := by
  have bound := q1217_actual_sparse_original_family_cost M N trace (trace.bounds_eq ▸ member.1) A D T lower.rhoThird
  have budget := q1213_actual_half_witness_budget_le_original_rho M N member trace R upper lower six
  apply bound.trans
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_right
  exact Nat.pow_le_pow_right (by omega) budget

end Boltzmann.HardSphere
