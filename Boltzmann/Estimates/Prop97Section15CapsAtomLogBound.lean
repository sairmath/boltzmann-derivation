module

public import Boltzmann.Estimates.Prop97ClassSizeBounds
public import Boltzmann.Estimates.Proposition72NaturalCapLogarithmicBounds
public import Boltzmann.Estimates.Section15QuantitativeTreeArtificialRootStatement

/-!
# Section 15 artificial-root carrier atom bound

This proof uses the original artificial parameters, including particle
cap A below the top, top caps 3 Lambda + 2 and 3 Lambda + 1, and recollision
cap 2 Gamma. The positive-layer recurrence gives the exponent B15 without
changing parameters or epsilon. This is a raw carrier bound, not an Output
producer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Estimates
open scoped BigOperators

noncomputable section

private theorem artificial_layer_atom_bound
    (a lambda gamma particle cluster : ℕ)
    (positiveLambda : 1 ≤ lambda)
    (particleBound : particle ≤ 5 * a * lambda)
    (clusterBound : cluster ≤ 4 * lambda) :
    particle * cluster ^ 2 * (1 + 2 * gamma) + particle * cluster ≤
      80 * a * lambda ^ 3 * (2 * gamma + 2) := by
  have squareToCube : lambda ^ 2 ≤ lambda ^ 3 :=
    Nat.pow_le_pow_right positiveLambda (by decide : 2 ≤ 3)
  have linearBound : 20 * a * lambda ^ 2 ≤ 80 * a * lambda ^ 3 :=
    Nat.mul_le_mul
      (Nat.mul_le_mul_right a (by decide : 20 ≤ 80)) squareToCube
  calc
    particle * cluster ^ 2 * (1 + 2 * gamma) + particle * cluster ≤
        (5 * a * lambda) * (4 * lambda) ^ 2 * (1 + 2 * gamma) +
          (5 * a * lambda) * (4 * lambda) :=
      Nat.add_le_add
        (Nat.mul_le_mul_right _
          (Nat.mul_le_mul particleBound (Nat.pow_le_pow_left clusterBound 2)))
        (Nat.mul_le_mul particleBound clusterBound)
    _ = 80 * a * lambda ^ 3 * (1 + 2 * gamma) +
          20 * a * lambda ^ 2 := by ring
    _ ≤ 80 * a * lambda ^ 3 * (1 + 2 * gamma) +
          80 * a * lambda ^ 3 := Nat.add_le_add_left linearBound _
    _ = 80 * a * lambda ^ 3 * (2 * gamma + 2) := by ring

private theorem positive_layer_A_mul_Lambda_cube_le
    (parameters : Proposition325Parameters)
    (positiveDimension : 1 ≤ parameters.scaleDimension)
    {k : ℕ} (lower : 1 ≤ k) (upper : k ≤ parameters.L) :
    parameters.A k * parameters.Lambda k ^ 3 ≤
      parameters.A parameters.L ^
        (((10 * parameters.scaleDimension) ^ 2) ^ (parameters.L - 1) *
          (1 + 30 * parameters.scaleDimension)) := by
  have positiveBase : 1 ≤ (10 * parameters.scaleDimension) ^ 2 :=
    Nat.one_le_pow _ _ (by omega)
  have exponentBound :
      ((10 * parameters.scaleDimension) ^ 2) ^ (parameters.L - k) *
          (1 + 30 * parameters.scaleDimension) ≤
        ((10 * parameters.scaleDimension) ^ 2) ^ (parameters.L - 1) *
          (1 + 30 * parameters.scaleDimension) :=
    Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right positiveBase (by omega : parameters.L - k ≤ parameters.L - 1))
  calc
    parameters.A k * parameters.Lambda k ^ 3 =
        parameters.A parameters.L ^
          (((10 * parameters.scaleDimension) ^ 2) ^ (parameters.L - k) *
            (1 + 30 * parameters.scaleDimension)) := by
      rw [proposition325_A_eq_terminal_pow parameters upper,
        proposition325_Lambda_eq_terminal_pow parameters upper,
        ← pow_mul (parameters.A parameters.L), ← pow_add (parameters.A parameters.L)]
      congr 1
      ring
    _ ≤ parameters.A parameters.L ^
        (((10 * parameters.scaleDimension) ^ 2) ^ (parameters.L - 1) *
          (1 + 30 * parameters.scaleDimension)) :=
      Nat.pow_le_pow_right parameters.one_le_A_terminal exponentBound

private theorem artificial_exact_atom_bound
    (parameters : Proposition325Parameters)
    (positiveDimension : 1 ≤ parameters.scaleDimension)
    (ell : PositiveCumulantLayerIndex parameters.L) :
    (Boltzmann.Estimates.Section15QuantitativeTreeArtificialRoot.artificialParameters
      parameters ell).exactFAtomBound ≤
      80 * parameters.L * (2 * parameters.Gamma + 2) *
        parameters.A parameters.L ^
          (((10 * parameters.scaleDimension) ^ 2) ^ (parameters.L - 1) *
            (1 + 30 * parameters.scaleDimension)) := by
  classical
  unfold MoleculeData.Definition320Parameters.exactFAtomBound
  change
    (∑ k ∈ Finset.Icc 1 ell.1,
      ((if k = ell.1 then 3 * parameters.Lambda ell.1 + 2 else parameters.A k) *
          (if k = ell.1 then 3 * parameters.Lambda ell.1 + 1 else parameters.Lambda k) ^ 2 *
          (1 + 2 * parameters.Gamma) +
        (if k = ell.1 then 3 * parameters.Lambda ell.1 + 2 else parameters.A k) *
          (if k = ell.1 then 3 * parameters.Lambda ell.1 + 1 else parameters.Lambda k))) ≤ _
  calc
    (∑ k ∈ Finset.Icc 1 ell.1,
      ((if k = ell.1 then 3 * parameters.Lambda ell.1 + 2 else parameters.A k) *
          (if k = ell.1 then 3 * parameters.Lambda ell.1 + 1 else parameters.Lambda k) ^ 2 *
          (1 + 2 * parameters.Gamma) +
        (if k = ell.1 then 3 * parameters.Lambda ell.1 + 2 else parameters.A k) *
          (if k = ell.1 then 3 * parameters.Lambda ell.1 + 1 else parameters.Lambda k))) ≤
        ∑ _k ∈ Finset.Icc 1 ell.1,
          80 * parameters.A parameters.L ^
              (((10 * parameters.scaleDimension) ^ 2) ^ (parameters.L - 1) *
                (1 + 30 * parameters.scaleDimension)) * (2 * parameters.Gamma + 2) := by
      apply Finset.sum_le_sum
      intro k hk
      have lower : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have upper : k ≤ parameters.L :=
        (Finset.mem_Icc.mp hk).2.trans (Finset.mem_Icc.mp ell.2).2
      have positiveA : 1 ≤ parameters.A k := parameters.A_positive k upper
      have positiveLambda : 1 ≤ parameters.Lambda k := by
        rw [parameters.Lambda_eq k upper]
        exact Nat.one_le_pow _ _ positiveA
      have particleBound :
          (if k = ell.1 then 3 * parameters.Lambda ell.1 + 2 else parameters.A k) ≤
            5 * parameters.A k * parameters.Lambda k := by
        by_cases top : k = ell.1
        · rw [ite_eq_left top, ← top]
          calc
            3 * parameters.Lambda k + 2 ≤ 5 * parameters.Lambda k := by omega
            _ ≤ 5 * parameters.Lambda k * parameters.A k := by
              simpa only [Nat.mul_one] using
                (Nat.mul_le_mul_left (5 * parameters.Lambda k) positiveA)
            _ = 5 * parameters.A k * parameters.Lambda k := by ring
        · rw [ite_eq_right top]
          calc
            parameters.A k = parameters.A k * 1 := (Nat.mul_one _).symm
            _ ≤ parameters.A k * (5 * parameters.Lambda k) :=
              Nat.mul_le_mul_left _ (by omega : 1 ≤ 5 * parameters.Lambda k)
            _ = 5 * parameters.A k * parameters.Lambda k := by ring
      have clusterBound :
          (if k = ell.1 then 3 * parameters.Lambda ell.1 + 1 else parameters.Lambda k) ≤
            4 * parameters.Lambda k := by
        by_cases top : k = ell.1
        · rw [ite_eq_left top, ← top]
          omega
        · rw [ite_eq_right top]
          omega
      calc
        (if k = ell.1 then 3 * parameters.Lambda ell.1 + 2 else parameters.A k) *
              (if k = ell.1 then 3 * parameters.Lambda ell.1 + 1 else parameters.Lambda k) ^ 2 *
              (1 + 2 * parameters.Gamma) +
            (if k = ell.1 then 3 * parameters.Lambda ell.1 + 2 else parameters.A k) *
              (if k = ell.1 then 3 * parameters.Lambda ell.1 + 1 else parameters.Lambda k) ≤
          80 * parameters.A k * parameters.Lambda k ^ 3 * (2 * parameters.Gamma + 2) :=
          artificial_layer_atom_bound (parameters.A k) (parameters.Lambda k)
            parameters.Gamma _ _ positiveLambda particleBound clusterBound
        _ = 80 * (parameters.A k * parameters.Lambda k ^ 3) *
            (2 * parameters.Gamma + 2) := by ring
        _ ≤ 80 * parameters.A parameters.L ^
              (((10 * parameters.scaleDimension) ^ 2) ^ (parameters.L - 1) *
                (1 + 30 * parameters.scaleDimension)) * (2 * parameters.Gamma + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 80
            (positive_layer_A_mul_Lambda_cube_le parameters positiveDimension lower upper))
    _ = ell.1 * (80 * parameters.A parameters.L ^
          (((10 * parameters.scaleDimension) ^ 2) ^ (parameters.L - 1) *
            (1 + 30 * parameters.scaleDimension)) * (2 * parameters.Gamma + 2)) := by
      rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    _ ≤ parameters.L * (80 * parameters.A parameters.L ^
          (((10 * parameters.scaleDimension) ^ 2) ^ (parameters.L - 1) *
            (1 + 30 * parameters.scaleDimension)) * (2 * parameters.Gamma + 2)) :=
      Nat.mul_le_mul_right _ (Finset.mem_Icc.mp ell.2).2
    _ = 80 * parameters.L * (2 * parameters.Gamma + 2) *
          parameters.A parameters.L ^
            (((10 * parameters.scaleDimension) ^ 2) ^ (parameters.L - 1) *
              (1 + 30 * parameters.scaleDimension)) := by ring

/-- The original Section 15 artificial-root caps have a positive-layer
logarithmic atom bound at the same epsilon and with the original particle
cap A below the top. No output or physical success assumption is used. -/
theorem q97_section15_caps_atom_count_log_bound (d L Gamma : ℕ)
    (dimension : 2 ≤ d) (parameters : Proposition325Parameters)
    (compatible : parameters.DimensionCompatible d) (sameL : parameters.L = L)
    (sameGamma : parameters.Gamma = Gamma)
    (ell : PositiveCumulantLayerIndex parameters.L) (source : InitialGainMolecule)
    (member : source.ExactIsFRepresentative
      (Boltzmann.Estimates.Section15QuantitativeTreeArtificialRoot.artificialParameters parameters ell)) :
    (source.molecule.data.incidence.atomCount : ℝ) ≤
      ((80 * L * (2 * Gamma + 2) : ℕ) : ℝ) * |Real.log parameters.epsilon| ^
        (((10 * d) ^ 2) ^ (L - 1) * (1 + 30 * d)) := by
  have sameDimension : parameters.scaleDimension = d := compatible
  have positiveDimension : 1 ≤ parameters.scaleDimension := by
    rw [sameDimension]
    omega
  have raw := (Proposition97Blueprint.q97_bounded_member_size_bounds
    (Boltzmann.Estimates.Section15QuantitativeTreeArtificialRoot.artificialParameters parameters ell)
    .regular source member).2
  have bounded := raw.trans (artificial_exact_atom_bound parameters positiveDimension ell)
  calc
    (source.molecule.data.incidence.atomCount : ℝ) ≤
        ((80 * parameters.L * (2 * parameters.Gamma + 2) *
          parameters.A parameters.L ^
            (((10 * parameters.scaleDimension) ^ 2) ^ (parameters.L - 1) *
              (1 + 30 * parameters.scaleDimension)) : ℕ) : ℝ) :=
      Nat.cast_le.mpr bounded
    _ = ((80 * parameters.L * (2 * parameters.Gamma + 2) : ℕ) : ℝ) *
          ((parameters.A parameters.L ^
            (((10 * parameters.scaleDimension) ^ 2) ^ (parameters.L - 1) *
              (1 + 30 * parameters.scaleDimension)) : ℕ) : ℝ) := Nat.cast_mul _ _
    _ ≤ ((80 * parameters.L * (2 * parameters.Gamma + 2) : ℕ) : ℝ) *
          |Real.log parameters.epsilon| ^
            (((10 * parameters.scaleDimension) ^ 2) ^ (parameters.L - 1) *
              (1 + 30 * parameters.scaleDimension)) :=
      mul_le_mul_of_nonneg_left (parameters.A_terminal_pow_cast_le_log_pow _)
        (Nat.cast_nonneg _)
    _ = ((80 * L * (2 * Gamma + 2) : ℕ) : ℝ) * |Real.log parameters.epsilon| ^
          (((10 * d) ^ 2) ^ (L - 1) * (1 + 30 * d)) := by
      simp only [sameDimension, sameL, sameGamma]

end
end Boltzmann.HardSphere
