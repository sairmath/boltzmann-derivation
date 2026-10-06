module

public import Boltzmann.Molecule.Section10.RealScaleSource
public import Boltzmann.Estimates.Section10NaturalCapSize

/-!
# Proposition 10.4(1) from the original real-scale regular-F clauses

Locked source: Definition 1.6(3), Proposition 7.2 proof part 1 and
Proposition 10.4(1), printed pages 14,63,96. The proved one-way ceiling
inclusion supplies the existing parameter-only raw-carrier bounds. The
real recurrence, evaluated before any ceiling, supplies their logarithmic
size. No quantitative enumeration statement from Proposition 7.2 is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10

open scoped BigOperators

noncomputable section

def RealScaleSequence.sizeExponent (scales : RealScaleSequence) : ℕ :=
  scales.layers + scales.layerExponent + 2

theorem realScale_layer_index_bound (scales : RealScaleSequence)
    (large : 2 ≤ |Real.log scales.epsilon|)
    (ell : PositiveCumulantLayerIndex scales.layers) :
    (ell.1 : ℝ) ≤ |Real.log scales.epsilon| ^ scales.layers := by
  calc
    (ell.1 : ℝ) ≤ (scales.layers : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ell.2).2
    _ ≤ (2 : ℝ) ^ scales.layers := by exact_mod_cast (Nat.lt_two_pow_self (n := scales.layers)).le
    _ ≤ |Real.log scales.epsilon| ^ scales.layers :=
      pow_le_pow_left₀ (by norm_num) large _

theorem ceilParameter_line_bound (scales : RealScaleSequence)
    (dimension : 1 ≤ scales.dimension) (large : 2 ≤ |Real.log scales.epsilon|)
    (Gamma : ℕ) (ell : PositiveCumulantLayerIndex scales.layers) :
    ((scales.ceilParameters Gamma ell).exactFLineBound : ℝ) ≤
      (ell.1 : ℝ) * |Real.log scales.epsilon| ^ scales.layerExponent := by
  change ((∑ k ∈ Finset.Icc 1 ell.1, ⌈scales.A k⌉₊ * ⌈scales.Lambda k⌉₊ ^ 2 : ℕ) : ℝ) ≤ _
  push_cast
  calc
    _ ≤ ∑ _k ∈ Finset.Icc 1 ell.1, |Real.log scales.epsilon| ^ scales.layerExponent := by
      apply Finset.sum_le_sum
      intro k member
      have bound := scales.ceil_A_mul_Lambda_sq_cast_le_log_pow dimension large
        ((Finset.mem_Icc.mp member).2.trans (Finset.mem_Icc.mp ell.2).2)
      push_cast at bound
      exact bound
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]

theorem ceilParameter_atom_bound (scales : RealScaleSequence)
    (dimension : 1 ≤ scales.dimension) (large : 2 ≤ |Real.log scales.epsilon|)
    (Gamma : ℕ) (ell : PositiveCumulantLayerIndex scales.layers) :
    ((scales.ceilParameters Gamma ell).exactFAtomBound : ℝ) ≤
      (ell.1 : ℝ) * (|Real.log scales.epsilon| ^ scales.layerExponent * (Gamma + 2)) := by
  change ((∑ k ∈ Finset.Icc 1 ell.1,
    (⌈scales.A k⌉₊ * ⌈scales.Lambda k⌉₊ ^ 2 * (1 + Gamma) +
      ⌈scales.A k⌉₊ * ⌈scales.Lambda k⌉₊) : ℕ) : ℝ) ≤ _
  push_cast
  calc
    _ ≤ ∑ _k ∈ Finset.Icc 1 ell.1,
        (|Real.log scales.epsilon| ^ scales.layerExponent * (Gamma + 2)) := by
      apply Finset.sum_le_sum
      intro k member
      have index := (Finset.mem_Icc.mp member).2.trans (Finset.mem_Icc.mp ell.2).2
      have square := scales.ceil_A_mul_Lambda_sq_cast_le_log_pow dimension large index
      have linear := scales.ceil_A_mul_Lambda_cast_le_log_pow dimension large index
      push_cast at square linear
      have multiplied := mul_le_mul_of_nonneg_right square
        (by positivity : 0 ≤ (1 + (Gamma : ℝ)))
      nlinarith
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]

/-- The full raw particle-line carrier is logarithmically bounded from
the original real source scales and source membership clauses. -/
theorem realScaleRegularF_lineCount_cast_le_log_pow
    (scales : RealScaleSequence) (dimension : 1 ≤ scales.dimension)
    (Gamma : ℕ) (small : (Gamma : ℝ) + 2 ≤ |Real.log scales.epsilon|)
    (ell : PositiveCumulantLayerIndex scales.layers) (M : LabeledMolecule)
    (source : RealScaleRegularFClauses scales Gamma ell M) :
    (M.data.incidence.lineCount : ℝ) ≤ |Real.log scales.epsilon| ^ scales.sizeExponent := by
  have large : 2 ≤ |Real.log scales.epsilon| := by have := Nat.cast_nonneg (α := ℝ) Gamma; linarith
  have original : (M.data.incidence.lineCount : ℝ) ≤
      ((scales.ceilParameters Gamma ell).exactFLineBound : ℝ) := by
    exact_mod_cast source.toExactRepresentative.lineCount_le_exactFLineBound
  calc
    _ ≤ (ell.1 : ℝ) * |Real.log scales.epsilon| ^ scales.layerExponent :=
      original.trans (ceilParameter_line_bound scales dimension large Gamma ell)
    _ ≤ |Real.log scales.epsilon| ^ scales.layers *
        |Real.log scales.epsilon| ^ scales.layerExponent :=
      mul_le_mul_of_nonneg_right (realScale_layer_index_bound scales large ell)
        (pow_nonneg (abs_nonneg _) _)
    _ = |Real.log scales.epsilon| ^ (scales.layers + scales.layerExponent) := (pow_add _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by unfold RealScaleSequence.sizeExponent; omega)

/-- The complete raw atom carrier satisfies the same bound. In particular
O-atoms and C-empty clusters are not removed from the count. -/
theorem realScaleRegularF_atomCount_cast_le_log_pow
    (scales : RealScaleSequence) (dimension : 1 ≤ scales.dimension)
    (Gamma : ℕ) (small : (Gamma : ℝ) + 2 ≤ |Real.log scales.epsilon|)
    (ell : PositiveCumulantLayerIndex scales.layers) (M : LabeledMolecule)
    (source : RealScaleRegularFClauses scales Gamma ell M) :
    (M.data.incidence.atomCount : ℝ) ≤ |Real.log scales.epsilon| ^ scales.sizeExponent := by
  have large : 2 ≤ |Real.log scales.epsilon| := by have := Nat.cast_nonneg (α := ℝ) Gamma; linarith
  have original : (M.data.incidence.atomCount : ℝ) ≤
      ((scales.ceilParameters Gamma ell).exactFAtomBound : ℝ) := by
    exact_mod_cast source.toExactRepresentative.atomCount_le_exactFAtomBound
  calc
    _ ≤ (ell.1 : ℝ) * (|Real.log scales.epsilon| ^ scales.layerExponent * (Gamma + 2)) :=
      original.trans (ceilParameter_atom_bound scales dimension large Gamma ell)
    _ ≤ |Real.log scales.epsilon| ^ scales.layers *
        (|Real.log scales.epsilon| ^ scales.layerExponent * |Real.log scales.epsilon|) := by
      gcongr
      exact realScale_layer_index_bound scales large ell
    _ = |Real.log scales.epsilon| ^ (scales.layers + scales.layerExponent + 1) := by
      rw [pow_add, pow_add, pow_one, mul_assoc]
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by unfold RealScaleSequence.sizeExponent; omega)

/-- The two literal Definition 3.6 readers appearing in Proposition10.4(1),
with an explicit exponent depending only on d,L. -/
theorem proposition104_realScale_size
    (scales : RealScaleSequence) (dimension : 1 ≤ scales.dimension)
    (Gamma : ℕ) (small : (Gamma : ℝ) + 2 ≤ |Real.log scales.epsilon|)
    (ell : PositiveCumulantLayerIndex scales.layers) (M : LabeledMolecule)
    (source : RealScaleRegularFClauses scales Gamma ell M) :
    (M.data.incidence.atomNumber : ℝ) ≤ |Real.log scales.epsilon| ^ scales.sizeExponent ∧
      (M.data.incidence.particleLineNumber : ℝ) ≤ |Real.log scales.epsilon| ^ scales.sizeExponent := by
  rw [RawIncidence.atomNumber_eq_atomCount, RawIncidence.particleLineNumber_eq_lineCount]
  exact ⟨realScaleRegularF_atomCount_cast_le_log_pow scales dimension Gamma small ell M source,
    realScaleRegularF_lineCount_cast_le_log_pow scales dimension Gamma small ell M source⟩

/-- The sum of the two original carriers also has a logarithmic bound. -/
theorem proposition104_realScale_total_size
    (scales : RealScaleSequence) (dimension : 1 ≤ scales.dimension)
    (Gamma : ℕ) (small : (Gamma : ℝ) + 2 ≤ |Real.log scales.epsilon|)
    (ell : PositiveCumulantLayerIndex scales.layers) (M : LabeledMolecule)
    (source : RealScaleRegularFClauses scales Gamma ell M) :
    ((M.data.incidence.atomNumber + M.data.incidence.particleLineNumber : ℕ) : ℝ) ≤
      |Real.log scales.epsilon| ^ (scales.sizeExponent + 1) := by
  obtain ⟨atoms, lines⟩ := proposition104_realScale_size scales dimension Gamma small ell M source
  have large : 2 ≤ |Real.log scales.epsilon| := by have := Nat.cast_nonneg (α := ℝ) Gamma; linarith
  push_cast
  rw [pow_succ]
  nlinarith [pow_nonneg (abs_nonneg (Real.log scales.epsilon)) scales.sizeExponent]

/-- The rho actually used in Remark10.2, without a new quantitative premise. -/
theorem realScaleRegularF_rho_cast_le_log_pow
    (scales : RealScaleSequence) (dimension : 1 ≤ scales.dimension)
    (Gamma : ℕ) (small : (Gamma : ℝ) + 2 ≤ |Real.log scales.epsilon|)
    (ell : PositiveCumulantLayerIndex scales.layers) (M : LabeledMolecule)
    (source : RealScaleRegularFClauses scales Gamma ell M) :
    (M.definition71Rho : ℝ) ≤
      |Real.log scales.epsilon| ^ (scales.sizeExponent + scales.layers + 3) := by
  have large : 2 ≤ |Real.log scales.epsilon| := by have := Nat.cast_nonneg (α := ℝ) Gamma; linarith
  apply definition71Rho_cast_le_pow_of_original_counts M large scales.sizeExponent scales.layers
  · exact realScaleRegularF_atomCount_cast_le_log_pow scales dimension Gamma small ell M source
  · exact realScaleRegularF_lineCount_cast_le_log_pow scales dimension Gamma small ell M source
  · have layerCard : Fintype.card (AtomLayer M.data.layers.bounds) = ell.1 := by
      rw [LayerBounds.card_atomLayer, source.lowest, source.highest]
      simp
    rw [layerCard]
    exact realScale_layer_index_bound scales large ell

/-- The genuine original initial support inherits the real-scale line bound. -/
theorem realScaleRegularF_initialSupport_cast_le_log_pow
    (scales : RealScaleSequence) (dimension : 1 ≤ scales.dimension)
    (Gamma : ℕ) (small : (Gamma : ℝ) + 2 ≤ |Real.log scales.epsilon|)
    (ell : PositiveCumulantLayerIndex scales.layers) (M : LabeledMolecule)
    (source : RealScaleRegularFClauses scales Gamma ell M) :
    ((initialLinkLabelSet M).card : ℝ) ≤ |Real.log scales.epsilon| ^ scales.sizeExponent := by
  have support : (initialLinkLabelSet M).card ≤ M.data.incidence.lineCount := by
    rw [initialLinkLabelSet_card_eq_initialLinkParticleNumber]
    exact M.initialLinkParticleNumber_le_lineCount
  have supportCast : ((initialLinkLabelSet M).card : ℝ) ≤ M.data.incidence.lineCount := by
    exact_mod_cast support
  exact supportCast.trans
    (realScaleRegularF_lineCount_cast_le_log_pow scales dimension Gamma small ell M source)

end
end Boltzmann.Molecule.Section10
