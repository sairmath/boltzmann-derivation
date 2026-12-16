module

public import Boltzmann.Estimates.Prop1217SparseLogGainAbsorption

/-!
# Uniform absorption of the complete actual sparse OWN family

One positive threshold is fixed before the original molecule, actual
prefix, half selector, cutting, epsilon and full rho. The actual proved
family count and an allocated gain margin give the retained gain after
summing every OWN candidate and every sparse/far cell. Original real
atom/rho size estimates remain explicit pending their real-scale source
connection; no final family or integral estimate is a premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutComponents
open scoped BigOperators

/-- A source-independent epsilon threshold pays the entire actual
candidate/profile family using a fixed positive gain margin. -/
theorem q1217_actual_half_sparse_family_gain_absorbed
    (atomExponent rhoExponent : ℕ) (retained margin : ℝ) (positive : 0 < margin) :
    ∃ epsilonZero : ℝ, 0 < epsilonZero ∧ epsilonZero < 1 ∧
      ∀ {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M) (trace : ODeletionPrefix M.data N.data)
    (R : N.data.layers.Refinement) {K : LayerSelectionConstants}
    (upper : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower upper) (_six : 2 ≤ K.cSix)
    (A : AtomSubmolecule N.data) {d : ℕ} (D : N.data.incidence.SplittingData d)
    (T : (generalCutOutputData N.data N.wellFormed A true).incidence.proposition1217Tally)
    (_small : D.eps ≤ epsilonZero) (_large : 2 ≤ |Real.log D.eps|)
    (_atomBound : (M.data.incidence.atomCount : ℝ) ≤ |Real.log D.eps| ^ atomExponent)
    (_rhoBound : (M.definition71Rho : ℝ) ≤ |Real.log D.eps| ^ rhoExponent),
    (∑ candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet N)),
      ((q1217ActualSparseFarSplitting N (trace.bounds_eq ▸ member.1) A candidate D T lower.rhoThird).numCases : ℝ)) *
        Real.rpow D.eps ((retained + margin) * (M.definition71Rho : ℝ)) ≤
          Real.rpow D.eps (retained * (M.definition71Rho : ℝ)) := by
  obtain ⟨epsilonZero, epsilonPositive, epsilonSmall, absorbs⟩ :=
    q1217_exists_sparse_log_gain_absorption (2 * rhoExponent + 7 * atomExponent + 12)
      retained margin positive
  refine ⟨epsilonZero, epsilonPositive, epsilonSmall, ?_⟩
  intro parameters M N member trace R K upper lower six A d D T small large atomBound rhoBound
  have cost := q1217_actual_half_sparse_log_family_cost M N member trace R upper lower six A D T
    atomExponent rhoExponent large atomBound rhoBound
  exact (mul_le_mul_of_nonneg_right cost
    (Real.rpow_nonneg D.eps_pos.le _)).trans
      (absorbs D.eps D.eps_pos small M.definition71Rho)

end Boltzmann.HardSphere
