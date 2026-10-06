module

public import Boltzmann.Molecule.Section10.RealScaleErrorSource
public import Boltzmann.Estimates.Proposition72RealScaleCanonicalLineCap

/-!
# Original real error-F size and rho bounds from existing arithmetic

The accepted narrow replacement source gives the existing bounded-error
raw carrier bounds. Reuse the parameter-only ceiling estimates already
proved for regular F, now exposed as public interfaces without changing
their proofs or constants. Both complete original carriers and Definition
7.1 rho have the SAME original-epsilon logarithmic bounds. The recurrence
is evaluated in the real scales before the auxiliary ceiling is taken.
No top clause D, class injection or counting estimate is assumed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10
noncomputable section

/-- All original particle lines, including empty lines, obey the existing
size exponent. Only the shared parameter arithmetic is reused. -/
theorem realScaleErrorF_lineCount_cast_le_log_pow
    (scales : RealScaleSequence) (dimension : 1 ≤ scales.dimension)
    (Gamma : ℕ) (small : (Gamma : ℝ) + 2 ≤ |Real.log scales.epsilon|)
    (ell : PositiveCumulantLayerIndex scales.layers) (M : LabeledMolecule)
    (source : RealScaleErrorFClauses scales Gamma ell M) :
    (M.data.incidence.lineCount : ℝ) ≤ |Real.log scales.epsilon| ^ scales.sizeExponent := by
  have large : 2 ≤ |Real.log scales.epsilon| := by
    have := Nat.cast_nonneg (α := ℝ) Gamma
    linarith
  have original : (M.data.incidence.lineCount : ℝ) ≤
      ((scales.ceilParameters Gamma ell).exactFLineBound : ℝ) := by
    exact_mod_cast source.toExactBoundedRepresentative.lineCount_le_exactFLineBound
  calc
    _ ≤ (ell.1 : ℝ) * |Real.log scales.epsilon| ^ scales.layerExponent :=
      original.trans (ceilParameter_line_bound scales dimension large Gamma ell)
    _ ≤ |Real.log scales.epsilon| ^ scales.layers *
        |Real.log scales.epsilon| ^ scales.layerExponent :=
      mul_le_mul_of_nonneg_right (realScale_layer_index_bound scales large ell)
        (pow_nonneg (abs_nonneg _) _)
    _ = |Real.log scales.epsilon| ^ (scales.layers + scales.layerExponent) := (pow_add _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by unfold RealScaleSequence.sizeExponent; omega)

/-- Every original C and O atom obeys the unchanged logarithmic size bound. -/
theorem realScaleErrorF_atomCount_cast_le_log_pow
    (scales : RealScaleSequence) (dimension : 1 ≤ scales.dimension)
    (Gamma : ℕ) (small : (Gamma : ℝ) + 2 ≤ |Real.log scales.epsilon|)
    (ell : PositiveCumulantLayerIndex scales.layers) (M : LabeledMolecule)
    (source : RealScaleErrorFClauses scales Gamma ell M) :
    (M.data.incidence.atomCount : ℝ) ≤ |Real.log scales.epsilon| ^ scales.sizeExponent := by
  have large : 2 ≤ |Real.log scales.epsilon| := by
    have := Nat.cast_nonneg (α := ℝ) Gamma
    linarith
  have original : (M.data.incidence.atomCount : ℝ) ≤
      ((scales.ceilParameters Gamma ell).exactFAtomBound : ℝ) := by
    exact_mod_cast source.toExactBoundedRepresentative.atomCount_le_exactFAtomBound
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

/-- The two original Definition-3.6 readers in Proposition 10.4(1). -/
theorem proposition104_realScale_error_size
    (scales : RealScaleSequence) (dimension : 1 ≤ scales.dimension)
    (Gamma : ℕ) (small : (Gamma : ℝ) + 2 ≤ |Real.log scales.epsilon|)
    (ell : PositiveCumulantLayerIndex scales.layers) (M : LabeledMolecule)
    (source : RealScaleErrorFClauses scales Gamma ell M) :
    (M.data.incidence.atomNumber : ℝ) ≤ |Real.log scales.epsilon| ^ scales.sizeExponent ∧
      (M.data.incidence.particleLineNumber : ℝ) ≤ |Real.log scales.epsilon| ^ scales.sizeExponent := by
  rw [RawIncidence.atomNumber_eq_atomCount, RawIncidence.particleLineNumber_eq_lineCount]
  exact ⟨realScaleErrorF_atomCount_cast_le_log_pow scales dimension Gamma small ell M source,
    realScaleErrorF_lineCount_cast_le_log_pow scales dimension Gamma small ell M source⟩

/-- The original Definition-7.1 rho inherits the existing count-to-rho bound. -/
theorem realScaleErrorF_rho_cast_le_log_pow
    (scales : RealScaleSequence) (dimension : 1 ≤ scales.dimension)
    (Gamma : ℕ) (small : (Gamma : ℝ) + 2 ≤ |Real.log scales.epsilon|)
    (ell : PositiveCumulantLayerIndex scales.layers) (M : LabeledMolecule)
    (source : RealScaleErrorFClauses scales Gamma ell M) :
    (M.definition71Rho : ℝ) ≤
      |Real.log scales.epsilon| ^ (scales.sizeExponent + scales.layers + 3) := by
  have large : 2 ≤ |Real.log scales.epsilon| := by
    have := Nat.cast_nonneg (α := ℝ) Gamma
    linarith
  apply definition71Rho_cast_le_pow_of_original_counts M large scales.sizeExponent scales.layers
  · exact realScaleErrorF_atomCount_cast_le_log_pow scales dimension Gamma small ell M source
  · exact realScaleErrorF_lineCount_cast_le_log_pow scales dimension Gamma small ell M source
  · have layerCard : Fintype.card (AtomLayer M.data.layers.bounds) = ell.1 := by
      rw [LayerBounds.card_atomLayer, source.lowest, source.highest]
      simp
    rw [layerCard]
    exact realScale_layer_index_bound scales large ell

/-- The existing finite line catalogue uses the ORIGINAL epsilon, unchanged. -/
theorem RealScaleErrorFClauses.lineCount_le_proposition72LineCap
    {scales : RealScaleSequence} {Gamma : ℕ}
    {ell : PositiveCumulantLayerIndex scales.layers} {M : LabeledMolecule}
    (source : RealScaleErrorFClauses scales Gamma ell M)
    (dimension : 1 ≤ scales.dimension)
    (small : (Gamma : ℝ) + 2 ≤ |Real.log scales.epsilon|) :
    M.data.incidence.lineCount ≤ scales.proposition72LineCap :=
  Nat.le_floor (realScaleErrorF_lineCount_cast_le_log_pow scales dimension Gamma small ell M source)

/-- The literal original initial-link support uses the same size exponent. -/
theorem realScaleErrorF_initialSupport_cast_le_log_pow
    (scales : RealScaleSequence) (dimension : 1 ≤ scales.dimension)
    (Gamma : ℕ) (small : (Gamma : ℝ) + 2 ≤ |Real.log scales.epsilon|)
    (ell : PositiveCumulantLayerIndex scales.layers) (M : LabeledMolecule)
    (source : RealScaleErrorFClauses scales Gamma ell M) :
    ((initialLinkLabelSet M).card : ℝ) ≤ |Real.log scales.epsilon| ^ scales.sizeExponent := by
  have support : (initialLinkLabelSet M).card ≤ M.data.incidence.lineCount := by
    rw [initialLinkLabelSet_card_eq_initialLinkParticleNumber]
    exact M.initialLinkParticleNumber_le_lineCount
  have supportCast : ((initialLinkLabelSet M).card : ℝ) ≤ M.data.incidence.lineCount := by
    exact_mod_cast support
  exact supportCast.trans
    (realScaleErrorF_lineCount_cast_le_log_pow scales dimension Gamma small ell M source)

end
end Boltzmann.Molecule.Section10
