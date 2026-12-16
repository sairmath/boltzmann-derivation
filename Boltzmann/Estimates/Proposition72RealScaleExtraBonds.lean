module

public import Boltzmann.HardSphere.Proposition72ActualLayerExtraBonds
public import Boltzmann.Estimates.Section10RealScaleSize

/-!
# The two-endpoint extra-bond cost on the original real scales

Source: Proposition 7.2, proof part 2, printed p.63. The actual forest
complement and its port-word reader are already constructed. Count all
alternative two-port words, then all layer words, using the original real
regular-F size estimate and the sum of original layer recollision numbers.
No simple-graph collapse, one-endpoint cost, or assumed encoding appears.
The decorated forest encoding and complete molecule reconstruction remain
separate from this proved extra-bond factor.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10

open Boltzmann.HardSphere
noncomputable section

/-- The complete two-port word carrier costs a logarithmic power with
twice the actual number of extra edges; the constant four is absorbed by
two additional powers since the original smallness gives |log epsilon|>=2. -/
theorem proposition72ExtraBondPortWords_card_le_log_pow
    (scales : RealScaleSequence) (dimension : 1 ≤ scales.dimension)
    (Gamma : ℕ) (small : (Gamma : ℝ) + 2 ≤ |Real.log scales.epsilon|)
    (ell : PositiveCumulantLayerIndex scales.layers) (M : LabeledMolecule)
    (source : RealScaleRegularFClauses scales Gamma ell M) (R : ℕ) :
    (Nat.card (Fin R → M.data.incidence.Port × M.data.incidence.Port) : ℝ) ≤
      |Real.log scales.epsilon| ^ (2 * (scales.sizeExponent + 2) * R) := by
  have large : 2 ≤ |Real.log scales.epsilon| := by
    have := Nat.cast_nonneg (α := ℝ) Gamma
    linarith
  have four : (4 : ℝ) ≤ |Real.log scales.epsilon| ^ 2 := by nlinarith
  have size := realScaleRegularF_atomCount_cast_le_log_pow
    scales dimension Gamma small ell M source
  rw [proposition72LayerExtraBondPortWords_card, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
  calc
    _ ≤ (|Real.log scales.epsilon| ^ 2 *
        |Real.log scales.epsilon| ^ scales.sizeExponent) ^ (2 * R) :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul four size (by positivity) (by positivity)) _
    _ = _ := by rw [← pow_add, ← pow_mul]; congr 1; ring

/-- All layer extra-bond words share the original total recollision budget,
which is a summand of Definition 7.1 rho. The actual readers retain every
original remaining bond identity in their own word coordinates. -/
theorem proposition72LayerExtraBondWords_card_le_log_pow_rho
    (scales : RealScaleSequence) (dimension : 1 ≤ scales.dimension)
    (Gamma : ℕ) (small : (Gamma : ℝ) + 2 ≤ |Real.log scales.epsilon|)
    (ell : PositiveCumulantLayerIndex scales.layers) (M : LabeledMolecule)
    (source : RealScaleRegularFClauses scales Gamma ell M) :
    (Nat.card (∀ layer : AtomLayer M.data.layers.bounds,
      Fin (M.layerRecollisionNumber layer).toNat →
        M.data.incidence.Port × M.data.incidence.Port) : ℝ) ≤
      |Real.log scales.epsilon| ^ (2 * (scales.sizeExponent + 2) * M.definition71Rho) := by
  classical
  have large : 1 ≤ |Real.log scales.epsilon| := by
    have := Nat.cast_nonneg (α := ℝ) Gamma
    linarith
  have budget : (∑ layer : AtomLayer M.data.layers.bounds,
      (M.layerRecollisionNumber layer).toNat) ≤ M.definition71Rho := by
    unfold LabeledMolecule.definition71Rho
    omega
  rw [Nat.card_pi, Nat.cast_prod]
  calc
    _ ≤ ∏ layer : AtomLayer M.data.layers.bounds,
        |Real.log scales.epsilon| ^
          (2 * (scales.sizeExponent + 2) * (M.layerRecollisionNumber layer).toNat) := by
      apply Finset.prod_le_prod₀
      · intro layer _; positivity
      · intro layer _
        exact proposition72ExtraBondPortWords_card_le_log_pow
          scales dimension Gamma small ell M source _
    _ = |Real.log scales.epsilon| ^ (2 * (scales.sizeExponent + 2) *
        ∑ layer : AtomLayer M.data.layers.bounds, (M.layerRecollisionNumber layer).toNat) := by
      rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
    _ ≤ _ := pow_le_pow_right₀ large (Nat.mul_le_mul_left _ budget)

end
end Boltzmann.Molecule.Section10
