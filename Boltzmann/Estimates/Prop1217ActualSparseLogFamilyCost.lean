module

public import Boltzmann.Estimates.Prop1217ActualSparseOriginalFamilyCost

/-!
# Logarithmic full-rho cost of the actual sparse OWN family

The already constructed family has its original pre-O atom and support
cost. Elementary arithmetic turns the original atom/rho logarithmic size
bounds into one logarithmic power linear in the SAME full rho. The atom
and rho source-size bounds remain explicit inputs here, not a hypothesis
of the final case count. No all-tally enumeration or changed rho is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutComponents
open scoped BigOperators

/-- The literal polynomial sparse-code, OWN-family and far-profile costs
have a logarithmic exponent linear in the original rho budget. -/
theorem q1217_sparse_cost_le_log_power
    (scale : ℝ) (atomExponent rhoExponent atoms support slots rho : ℕ)
    (large : 2 ≤ scale) (atomBound : (atoms : ℝ) ≤ scale ^ atomExponent)
    (rhoBound : (rho : ℝ) ≤ scale ^ rhoExponent)
    (supportBound : support ≤ rho) (slotBound : slots ≤ rho) :
    (support : ℝ) ^ (2 * support) *
        ((1920 * (atoms : ℝ) ^ 7 + 1) ^ slots * (2 : ℝ) ^ support) ≤
      scale ^ ((2 * rhoExponent + 7 * atomExponent + 12) * rho) := by
  have one : 1 ≤ scale := by linarith
  have nonnegative : 0 ≤ scale := by linarith
  have supportReal : (support : ℝ) ≤ (rho : ℝ) := by exact_mod_cast supportBound
  have polynomialOne : 1 ≤ scale ^ (7 * atomExponent) := one_le_pow₀ one
  have atomPower : (atoms : ℝ) ^ 7 ≤ scale ^ (7 * atomExponent) := by
    have powered := pow_le_pow_left₀ (Nat.cast_nonneg atoms) atomBound 7
    simpa only [← pow_mul, Nat.mul_comm atomExponent 7] using powered
  have constant : (1921 : ℝ) ≤ scale ^ 11 := by
    have bound := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) large 11
    norm_num at bound
    linarith
  have base : 1920 * (atoms : ℝ) ^ 7 + 1 ≤ scale ^ (7 * atomExponent + 11) := by
    calc
      _ ≤ 1921 * scale ^ (7 * atomExponent) := by linarith
      _ ≤ scale ^ 11 * scale ^ (7 * atomExponent) :=
        mul_le_mul_of_nonneg_right constant (pow_nonneg nonnegative _)
      _ = _ := by rw [← pow_add, Nat.add_comm]
  have sparse : (1920 * (atoms : ℝ) ^ 7 + 1) ^ slots ≤
      scale ^ ((7 * atomExponent + 11) * rho) := by
    calc
      _ ≤ (scale ^ (7 * atomExponent + 11)) ^ slots :=
        pow_le_pow_left₀ (by positivity) base slots
      _ = scale ^ ((7 * atomExponent + 11) * slots) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ one (Nat.mul_le_mul_left _ slotBound)
  have family : (support : ℝ) ^ (2 * support) ≤ scale ^ ((2 * rhoExponent) * rho) := by
    calc
      _ ≤ (scale ^ rhoExponent) ^ (2 * support) :=
        pow_le_pow_left₀ (Nat.cast_nonneg support) (supportReal.trans rhoBound) _
      _ = scale ^ ((2 * rhoExponent) * support) := by rw [← pow_mul]; congr 1; ring
      _ ≤ _ := pow_le_pow_right₀ one (Nat.mul_le_mul_left _ supportBound)
  have far : (2 : ℝ) ^ support ≤ scale ^ rho :=
    (pow_le_pow_left₀ (by norm_num) large support).trans (pow_le_pow_right₀ one supportBound)
  calc
    _ ≤ scale ^ ((2 * rhoExponent) * rho) *
        (scale ^ ((7 * atomExponent + 11) * rho) * scale ^ rho) :=
      mul_le_mul family (mul_le_mul sparse far (by positivity) (pow_nonneg nonnegative _))
        (by positivity) (pow_nonneg nonnegative _)
    _ = _ := by rw [← pow_add, ← pow_add]; congr 1; ring

/-- The original corrected half selector and SAME actual sparse/far
partition obey a full-rho logarithmic total cost over every OWN candidate. -/
theorem q1217_actual_half_sparse_log_family_cost
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M) (trace : ODeletionPrefix M.data N.data)
    (R : N.data.layers.Refinement) {K : LayerSelectionConstants}
    (upper : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower upper) (six : 2 ≤ K.cSix)
    (A : AtomSubmolecule N.data) {d : ℕ} (D : N.data.incidence.SplittingData d)
    (T : (generalCutOutputData N.data N.wellFormed A true).incidence.proposition1217Tally)
    (atomExponent rhoExponent : ℕ) (large : 2 ≤ |Real.log D.eps|)
    (atomBound : (M.data.incidence.atomCount : ℝ) ≤ |Real.log D.eps| ^ atomExponent)
    (rhoBound : (M.definition71Rho : ℝ) ≤ |Real.log D.eps| ^ rhoExponent) :
    (∑ candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet N)),
      ((q1217ActualSparseFarSplitting N (trace.bounds_eq ▸ member.1) A candidate D T lower.rhoThird).numCases : ℝ)) ≤
        |Real.log D.eps| ^ ((2 * rhoExponent + 7 * atomExponent + 12) * M.definition71Rho) := by
  have support : (initialLinkLabelSet M).card ≤ M.definition71Rho := by
    have identity : (initialLinkLabelSet M).card = M.initialLinkParticleNumber := by
      unfold initialLinkLabelSet
      rw [Finset.card_image_of_injective _ M.labels.injective]
      rfl
    rw [identity]
    unfold LabeledMolecule.definition71Rho
    omega
  have cost := q1217_actual_half_sparse_original_family_cost M N member trace R upper lower six A D T
  have castCost :
      (∑ candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet N)),
        ((q1217ActualSparseFarSplitting N (trace.bounds_eq ▸ member.1) A candidate D T lower.rhoThird).numCases : ℝ)) ≤
      ((initialLinkLabelSet M).card : ℝ) ^ (2 * (initialLinkLabelSet M).card) *
        ((1920 * (M.data.incidence.atomCount : ℝ) ^ 7 + 1) ^ M.definition71Rho *
          (2 : ℝ) ^ (initialLinkLabelSet M).card) := by exact_mod_cast cost
  exact castCost.trans (q1217_sparse_cost_le_log_power |Real.log D.eps| atomExponent rhoExponent
    M.data.incidence.atomCount (initialLinkLabelSet M).card M.definition71Rho M.definition71Rho
    large atomBound rhoBound support le_rfl)

end Boltzmann.HardSphere
