module

public import Boltzmann.Estimates.Prop97ClassSizeBounds
public import Boltzmann.Estimates.Prop97QualifiedInterface
public import Boltzmann.Estimates.Prop97ActualClassAtomLogBound
public import Boltzmann.Estimates.Prop97ClassSizeBoundsSourceClauses

/-!
# The actual two-family atom cap as a logarithmic power

Read the original natural caps from the SAME Proposition325Parameters record.
The published exact recurrence identities and positive layer indices bound
the actual atom cap by L (Gamma + 2) times a terminal logarithmic power.
Qualified membership supplies the already proved raw carrier bound directly;
the exceptional top retains its original caps. No ceiling adapter, enlarged
recollision cap, or extra epsilon smallness condition is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Estimates
open scoped BigOperators

noncomputable section

private def positiveLayerSizeExponent (parameters : Proposition325Parameters) : ℕ :=
  ((10 * parameters.scaleDimension) ^ 2) ^ (parameters.L - 1) *
    (1 + 20 * parameters.scaleDimension)

private theorem positive_layer_exponent_le (parameters : Proposition325Parameters)
    (dimension : 1 ≤ parameters.scaleDimension) {k : ℕ}
    (lower : 1 ≤ k) :
    ((10 * parameters.scaleDimension) ^ 2) ^ (parameters.L - k) ≤
      ((10 * parameters.scaleDimension) ^ 2) ^ (parameters.L - 1) := by
  apply Nat.pow_le_pow_right
  · exact Nat.one_le_pow _ _ (by omega)
  · omega

private theorem positive_layer_product_sq_le (parameters : Proposition325Parameters)
    (dimension : 1 ≤ parameters.scaleDimension) {k : ℕ}
    (lower : 1 ≤ k) (upper : k ≤ parameters.L) :
    parameters.A k * parameters.Lambda k ^ 2 ≤
      parameters.A parameters.L ^ positiveLayerSizeExponent parameters := by
  calc
    parameters.A k * parameters.Lambda k ^ 2 =
        parameters.A parameters.L ^
          (((10 * parameters.scaleDimension) ^ 2) ^ (parameters.L - k) *
            (1 + 20 * parameters.scaleDimension)) := by
      rw [proposition325_A_eq_terminal_pow parameters upper,
        proposition325_Lambda_eq_terminal_pow parameters upper,
        ← pow_mul (parameters.A parameters.L), ← pow_add (parameters.A parameters.L)]
      congr 1
      ring
    _ ≤ parameters.A parameters.L ^ positiveLayerSizeExponent parameters := by
      apply Nat.pow_le_pow_right parameters.one_le_A_terminal
      unfold positiveLayerSizeExponent
      exact Nat.mul_le_mul_right _
        (positive_layer_exponent_le parameters dimension lower)

private theorem positive_layer_product_le (parameters : Proposition325Parameters)
    (dimension : 1 ≤ parameters.scaleDimension) {k : ℕ}
    (lower : 1 ≤ k) (upper : k ≤ parameters.L) :
    parameters.A k * parameters.Lambda k ≤
      parameters.A parameters.L ^ positiveLayerSizeExponent parameters := by
  calc
    parameters.A k * parameters.Lambda k =
        parameters.A parameters.L ^
          (((10 * parameters.scaleDimension) ^ 2) ^ (parameters.L - k) *
            (1 + 10 * parameters.scaleDimension)) := by
      rw [proposition325_A_eq_terminal_pow parameters upper,
        proposition325_Lambda_eq_terminal_pow parameters upper,
        ← pow_add (parameters.A parameters.L)]
      congr 1
      ring
    _ ≤ parameters.A parameters.L ^ positiveLayerSizeExponent parameters := by
      apply Nat.pow_le_pow_right parameters.one_le_A_terminal
      unfold positiveLayerSizeExponent
      exact Nat.mul_le_mul (positive_layer_exponent_le parameters dimension lower)
        (show 1 + 10 * parameters.scaleDimension ≤
          1 + 20 * parameters.scaleDimension by omega)

private theorem actual_atom_cap_le (parameters : Proposition325Parameters)
    (dimension : 1 ≤ parameters.scaleDimension)
    (ell : PositiveCumulantLayerIndex parameters.L) :
    (parameters.fParameters ell).exactFAtomBound ≤
      parameters.L * (parameters.A parameters.L ^ positiveLayerSizeExponent parameters *
        (parameters.Gamma + 2)) := by
  unfold MoleculeData.Definition320Parameters.exactFAtomBound
  change ∑ k ∈ Finset.Icc 1 ell.1,
    (parameters.A k * parameters.Lambda k ^ 2 * (1 + parameters.Gamma) +
      parameters.A k * parameters.Lambda k) ≤ _
  calc
    ∑ k ∈ Finset.Icc 1 ell.1,
        (parameters.A k * parameters.Lambda k ^ 2 * (1 + parameters.Gamma) +
          parameters.A k * parameters.Lambda k)
        ≤ ∑ _k ∈ Finset.Icc 1 ell.1,
            parameters.A parameters.L ^ positiveLayerSizeExponent parameters *
              (parameters.Gamma + 2) := by
      apply Finset.sum_le_sum
      intro k member
      have lower := (Finset.mem_Icc.mp member).1
      have upper := (Finset.mem_Icc.mp member).2.trans (Finset.mem_Icc.mp ell.2).2
      calc
        parameters.A k * parameters.Lambda k ^ 2 * (1 + parameters.Gamma) +
            parameters.A k * parameters.Lambda k
            ≤ parameters.A parameters.L ^ positiveLayerSizeExponent parameters *
                (1 + parameters.Gamma) +
              parameters.A parameters.L ^ positiveLayerSizeExponent parameters :=
          Nat.add_le_add
            (Nat.mul_le_mul_right _ (positive_layer_product_sq_le parameters dimension lower upper))
            (positive_layer_product_le parameters dimension lower upper)
        _ = parameters.A parameters.L ^ positiveLayerSizeExponent parameters *
            (parameters.Gamma + 2) := by ring
    _ = ell.1 * (parameters.A parameters.L ^ positiveLayerSizeExponent parameters *
        (parameters.Gamma + 2)) := by
      rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    _ ≤ parameters.L * (parameters.A parameters.L ^ positiveLayerSizeExponent parameters *
        (parameters.Gamma + 2)) :=
      Nat.mul_le_mul_right _ (Finset.mem_Icc.mp ell.2).2

/-- The same original source clauses give the logarithmic atom bound.
The caps and parameter record are literal; no target atom/log bound is
supplied. K and B use only d, L and Gamma fixed before epsilon. -/
theorem q97_actual_atom_count_log_bound_of_source_clauses (d L Gamma : ℕ)
    (dimension : 2 ≤ d) (parameters : Proposition325Parameters)
    (compatible : parameters.DimensionCompatible d) (sameL : parameters.L = L)
    (sameGamma : parameters.Gamma = Gamma)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (source : InitialGainMolecule)
    (lowest : source.molecule.data.layers.bounds.ellLo = 1)
    (highest : source.molecule.data.layers.bounds.ellHi = (parameters.fParameters ell).ell)
    (lifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (carrier : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
      ExactLayerCarrierBounded source.molecule.data source.molecule.wellFormed layer
        ((parameters.fParameters ell).particleCap layer.1)
        ((parameters.fParameters ell).clusterCap layer.1) (parameters.fParameters ell).recollisionCap)
    (clauseB : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
      source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
    (forests : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
      source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer) :
    (source.molecule.data.incidence.atomCount : ℝ) ≤
      ((L * (Gamma + 2) : ℕ) : ℝ) * |Real.log parameters.epsilon| ^
        (((10 * d) ^ 2) ^ (L - 1) * (1 + 20 * d)) := by
  have sameDimension : parameters.scaleDimension = d := compatible
  have positiveDimension : 1 ≤ parameters.scaleDimension := by
    rw [sameDimension]
    omega
  have raw := (Proposition97Blueprint.q97_actual_source_size_bounds
    (parameters.fParameters ell) source.molecule lowest highest lifespans carrier clauseB forests).2
  have bounded := raw.trans (actual_atom_cap_le parameters positiveDimension ell)
  calc
    (source.molecule.data.incidence.atomCount : ℝ)
        ≤ ((parameters.L *
          (parameters.A parameters.L ^ positiveLayerSizeExponent parameters *
            (parameters.Gamma + 2)) : ℕ) : ℝ) := Nat.cast_le.mpr bounded
    _ = (parameters.L : ℝ) *
        (((parameters.A parameters.L ^ positiveLayerSizeExponent parameters : ℕ) : ℝ) *
          ((parameters.Gamma + 2 : ℕ) : ℝ)) := by
      simp only [Nat.cast_mul]
    _ ≤ (parameters.L : ℝ) *
        (|Real.log parameters.epsilon| ^ positiveLayerSizeExponent parameters *
          ((parameters.Gamma + 2 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (parameters.A_terminal_pow_cast_le_log_pow _)
          (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ = ((L * (Gamma + 2) : ℕ) : ℝ) * |Real.log parameters.epsilon| ^
        (((10 * d) ^ 2) ^ (L - 1) * (1 + 20 * d)) := by
      simp only [positiveLayerSizeExponent, sameDimension, sameL, sameGamma, Nat.cast_mul]
      ring


end
end Boltzmann.HardSphere
