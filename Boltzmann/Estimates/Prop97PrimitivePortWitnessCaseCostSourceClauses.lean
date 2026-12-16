module

public import Boltzmann.Estimates.Prop97PrimitivePortWitnessOriginalSplit
public import Boltzmann.Estimates.Prop97ActualClassAtomLogBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Boltzmann.Estimates.Prop97PrimitivePortWitnessCaseCost
public import Boltzmann.Estimates.Prop97ActualClassAtomLogBoundSourceClauses
public import Boltzmann.Estimates.Prop97ClassSizeBoundsSourceClauses

/-!
# Paying the original primitive-port pre-split count

The SAME qualified original source supplies its atom cap. The actual
original-real-chart witness tree retains all witness codes and the none
code. Its floor rounding costs only a quadratic factor in the original
atom count, paid by the fixed base 128. The logarithmic exponent uses the
original corrected rho and the same C12. The threshold is fixed before
the epsilon-bearing parameter record, and the zero-atom source is handled
from its genuine port count. This pays this pre-split, not the whole word.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

noncomputable section

private theorem rounding_polynomial_le (m : ℕ) (positive : 1 ≤ m) :
    (32 : ℝ) * (m : ℝ) ^ 2 ≤ (128 : ℝ) ^ m := by
  have squared : m ^ 2 ≤ 4 ^ m := by
    calc
      m ^ 2 ≤ (2 ^ m) ^ 2 := Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) 2
      _ = 4 ^ m := by
        rw [← pow_mul, Nat.mul_comm m 2, pow_mul]
        norm_num
  have factor : 32 ≤ 32 ^ m := by
    simpa only [pow_one] using
      (Nat.pow_le_pow_right (show 0 < 32 by norm_num) positive)
  have bound : 32 * m ^ 2 ≤ 128 ^ m := by
    calc
      32 * m ^ 2 ≤ 32 * 4 ^ m := Nat.mul_le_mul_left 32 squared
      _ ≤ 32 ^ m * 4 ^ m := Nat.mul_le_mul_right _ factor
      _ = 128 ^ m := by rw [← mul_pow]; norm_num
  exact_mod_cast bound

private theorem scalar_witness_cost_le (m B : ℕ) (r t : ℝ)
    (positive : 1 ≤ m) (nonnegative : 0 ≤ r) (one : 1 ≤ t)
    (baseBound : 4 * (m : ℝ) ≤ t ^ (B + 1)) :
    (4 * (m : ℝ)) ^ (2 * (⌊r⌋₊ + 1)) + 1 ≤
      (128 : ℝ) ^ m * t ^ (2 * ((B : ℝ) + 1) * r) := by
  let a : ℝ := 4 * (m : ℝ)
  let k : ℕ := ⌊r⌋₊ + 1
  let H : ℝ := t ^ (2 * ((B : ℝ) + 1) * r)
  have mOne : (1 : ℝ) ≤ m := by exact_mod_cast positive
  have aOne : 1 ≤ a := by dsimp only [a]; linarith
  have aPositive : 0 < a := lt_of_lt_of_le zero_lt_one aOne
  have tNonnegative : 0 ≤ t := zero_le_one.trans one
  have rounding : (k : ℝ) ≤ r + 1 := by
    dsimp only [k]
    rw [Nat.cast_add, Nat.cast_one]
    simpa only [add_comm] using add_le_add_right (Nat.floor_le nonnegative) 1
  have growth : a ^ (2 * r) ≤ H := by
    calc
      a ^ (2 * r) ≤ (t ^ (B + 1)) ^ (2 * r) :=
        Real.rpow_le_rpow aPositive.le baseBound
          (mul_nonneg (by norm_num) nonnegative)
      _ = H := by
        dsimp only [H]
        rw [← Real.rpow_natCast t (B + 1), ← Real.rpow_mul tNonnegative]
        congr 1
        push_cast
        ring
  have rounded : a ^ (2 * k) ≤ a ^ 2 * H := by
    calc
      a ^ (2 * k) ≤ a ^ (2 * r + 2) := by
        rw [← Real.rpow_natCast a (2 * k)]
        apply Real.rpow_le_rpow_of_exponent_le aOne
        push_cast
        linarith
      _ = a ^ 2 * a ^ (2 * r) := by
        rw [Real.rpow_add aPositive, Real.rpow_two]
        ring
      _ ≤ a ^ 2 * H := mul_le_mul_of_nonneg_left growth (sq_nonneg a)
  have hOne : 1 ≤ H := Real.one_le_rpow one (by positivity)
  have aSquared : 1 ≤ a ^ 2 := by nlinarith
  have onePaid : 1 ≤ a ^ 2 * H := by
    simpa only [one_mul] using
      (mul_le_mul aSquared hOne (by norm_num : (0 : ℝ) ≤ 1) (sq_nonneg a))
  have polynomial : a ^ (2 * k) + 1 ≤ 32 * (m : ℝ) ^ 2 * H := by
    calc
      a ^ (2 * k) + 1 ≤ a ^ 2 * H + 1 := by
        simpa only [add_comm] using add_le_add_right rounded 1
      _ ≤ a ^ 2 * H + a ^ 2 * H := by
        simpa only [add_comm] using add_le_add_left onePaid (a ^ 2 * H)
      _ = 32 * (m : ℝ) ^ 2 * H := by dsimp only [a]; ring
  exact polynomial.trans
    (mul_le_mul_of_nonneg_right (rounding_polynomial_le m positive)
      (zero_le_one.trans hOne))

/-- The six genuine original source clauses pay the same actual
original-real-chart E pre-split. K, B, T, 128 and Cstar are fixed before
parameters and epsilon. The original E threshold, corrected rho and C12
remain literal; no atom cap or case payment is a premise. -/
theorem primitive_port_original_split_uniform_case_cost_of_source_clauses
    (d L Gamma : ℕ) (dimension : 2 ≤ d) (constants : CombinationConstants) :
    let K : ℕ := L * (Gamma + 2)
    let B : ℕ := ((10 * d) ^ 2) ^ (L - 1) * (1 + 20 * d)
    let _T : ℝ := max 1 (4 * (K : ℝ))
    let Cstar : ℝ := 2 * ((B : ℝ) + 1) / constants.cTwelve
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
      ∀ (parameters : Proposition325Parameters)
        (_compatible : parameters.DimensionCompatible d)
        (_sameL : parameters.L = L) (_sameGamma : parameters.Gamma = Gamma)
        (_small : parameters.epsilon < epsilon0)
        (ell : PositiveCumulantLayerIndex parameters.L) (family : Family)
        (source : InitialGainMolecule)
        (_lowest : source.molecule.data.layers.bounds.ellLo = 1)
        (_highest : source.molecule.data.layers.bounds.ellHi = (parameters.fParameters ell).ell)
        (_lifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan)
        (_carrier : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
          ExactLayerCarrierBounded source.molecule.data source.molecule.wellFormed layer
            ((parameters.fParameters ell).particleCap layer.1)
            ((parameters.fParameters ell).clusterCap layer.1) (parameters.fParameters ell).recollisionCap)
        (_clauseB : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
          source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
        (_forests : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
          source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
        (input : QualifiedSourceInput source family d parameters.epsilon)
        (D : source.molecule.data.incidence.SplittingData d),
        ((primitivePortOriginalSplit input D constants).subCases : ℝ) ≤
          (128 : ℝ) ^ source.molecule.data.incidence.atomCount *
            |Real.log parameters.epsilon| ^ (Cstar * (source.definition71Rho : ℝ)) := by
  intro K B T Cstar
  have tOne : 1 ≤ T := le_max_left _ _
  have tNonnegative : 0 ≤ T := zero_le_one.trans tOne
  refine ⟨Real.exp (-T), Real.exp_pos _, ?_, ?_⟩
  · exact (Real.exp_le_exp.mpr (neg_nonpos.mpr tNonnegative)).trans_eq Real.exp_zero
  · intro parameters compatible sameL sameGamma small ell family source
      _lowest _highest _lifespans _carrier _clauseB _forests input D
    let m := source.molecule.data.incidence.atomCount
    let r : ℝ := constants.cTwelve⁻¹ * (source.definition71Rho : ℝ)
    let k := q97PrimitivePortWitnessRhoThreshold source constants
    let t := |Real.log parameters.epsilon|
    have logNonpositive : Real.log parameters.epsilon ≤ 0 :=
      (Real.log_nonpos_iff parameters.epsilon_positive.le).mpr parameters.epsilon_lt_one.le
    have logBound : Real.log parameters.epsilon ≤ -T :=
      (Real.log_le_iff_le_exp parameters.epsilon_positive).mpr small.le
    have threshold : T ≤ t := by
      dsimp only [t]
      rw [abs_of_nonpos logNonpositive]
      linarith
    have logOne : 1 ≤ t := tOne.trans threshold
    have logFourK : 4 * (K : ℝ) ≤ t := (le_max_right _ _).trans threshold
    have rNonnegative : 0 ≤ r :=
      mul_nonneg (inv_nonneg.mpr constants.cTwelve_pos.le) (Nat.cast_nonneg _)
    have cap : (m : ℝ) ≤ (K : ℝ) * t ^ B := by
      simpa only [m, K, B, t] using
        (q97_actual_atom_count_log_bound_of_source_clauses d L Gamma dimension parameters
          compatible sameL sameGamma ell source _lowest _highest _lifespans _carrier _clauseB _forests)
    have cases : (primitivePortOriginalSplit input D constants).subCases ≤
        (4 * m) ^ (2 * k) + 1 := by
      rw [primitive_port_original_split_cases]
      have bound := q97_primitive_port_witness_tree_cases_le source.molecule.data D k
      rw [source.molecule.data.incidence.portCount_eq_four_mul_atomCount
        source.molecule.wellFormed.atomsHaveTwoTopPorts
        source.molecule.wellFormed.atomsHaveTwoBottomPorts] at bound
      exact bound
    have cstarNonnegative : 0 ≤ Cstar := by
      have denominator := constants.cTwelve_pos
      dsimp only [Cstar]
      positivity
    change ((primitivePortOriginalSplit input D constants).subCases : ℝ) ≤
      (128 : ℝ) ^ m * t ^ (Cstar * (source.definition71Rho : ℝ))
    by_cases zero : m = 0
    · have positiveK : 0 < k := by
        dsimp only [k, q97PrimitivePortWitnessRhoThreshold]
        omega
      have positivePower : 2 * k ≠ 0 := by omega
      have oneCase : (primitivePortOriginalSplit input D constants).subCases ≤ 1 := by
        simpa only [zero, mul_zero, zero_pow positivePower, zero_add] using cases
      have logarithmPaid : 1 ≤ t ^ (Cstar * (source.definition71Rho : ℝ)) :=
        Real.one_le_rpow logOne (mul_nonneg cstarNonnegative (Nat.cast_nonneg _))
      calc
        ((primitivePortOriginalSplit input D constants).subCases : ℝ) ≤ 1 := by
          exact_mod_cast oneCase
        _ ≤ (128 : ℝ) ^ m * t ^ (Cstar * (source.definition71Rho : ℝ)) := by
          simpa only [zero, pow_zero, one_mul] using logarithmPaid
    · have positiveM : 1 ≤ m := by omega
      have baseBound : 4 * (m : ℝ) ≤ t ^ (B + 1) := by
        calc
          4 * (m : ℝ) ≤ 4 * ((K : ℝ) * t ^ B) :=
            mul_le_mul_of_nonneg_left cap (by norm_num)
          _ = (4 * (K : ℝ)) * t ^ B := by ring
          _ ≤ t * t ^ B :=
            mul_le_mul_of_nonneg_right logFourK (pow_nonneg (zero_le_one.trans logOne) _)
          _ = t ^ (B + 1) := by rw [pow_succ]; ring
      have realCases : ((primitivePortOriginalSplit input D constants).subCases : ℝ) ≤
          (4 * (m : ℝ)) ^ (2 * k) + 1 := by exact_mod_cast cases
      have paid := scalar_witness_cost_le m B r t positiveM rNonnegative logOne baseBound
      have exactThreshold : k = ⌊r⌋₊ + 1 := rfl
      rw [exactThreshold] at realCases
      have exponent : 2 * ((B : ℝ) + 1) * r = Cstar * (source.definition71Rho : ℝ) := by
        dsimp only [r, Cstar]
        simp only [div_eq_mul_inv]
        ring
      rw [exponent] at paid
      exact realCases.trans paid



end
end Boltzmann.HardSphere.Proposition97Qualified
