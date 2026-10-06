module

public import Boltzmann.Molecule.Section10.RealScaleTruncationSource
public import Boltzmann.Molecule.Section15ExactTruncationLayerCount
public import Boltzmann.Estimates.Section10RealScaleSize

/-!
# Original truncation-error raw sizes and rho at the original real scales

The original top-layer bound in (3.7) is used directly, including all
occurring empty lines. The existing genuine temporal-cut bond theorem
bounds its atoms by its original lines plus induced recollision number.
Lower layers reuse existing complete C/O carrier estimates. No rounded
strict trigger, extra top cluster bound or quantitative counting premise is
introduced. The SAME sizeExponent(d,L) and original epsilon suffice.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10
open Classical
open scoped BigOperators
noncomputable section

variable (scales : RealScaleSequence) (dimension : 1 ≤ scales.dimension)
variable (Gamma : ℕ) (small : (Gamma : ℝ) + 2 ≤ |Real.log scales.epsilon|)
variable (ell : PositiveCumulantLayerIndex scales.layers) (M : LabeledMolecule)
variable (source : RealScaleTruncationFClauses scales Gamma ell M)

include small in
private theorem logLarge : 2 ≤ |Real.log scales.epsilon| := by
  have := Nat.cast_nonneg (α := ℝ) Gamma
  linarith

private theorem layerExponent_ge_two : 2 ≤ scales.layerExponent := by
  unfold RealScaleSequence.layerExponent
  omega

include dimension small in
private theorem top_scale_bound :
    3 * scales.Lambda ell.1 ≤ |Real.log scales.epsilon| ^ scales.layerExponent := by
  have large := logLarge scales Gamma small
  have one : 1 ≤ |Real.log scales.epsilon| := by linarith
  have cluster := scales.Lambda_le_log_pow_maximal dimension one (Finset.mem_Icc.mp ell.2).2
  have exponent : scales.maximalExponent * (10 * scales.dimension) + 2 ≤ scales.layerExponent := by
    unfold RealScaleSequence.layerExponent
    nlinarith [Nat.zero_le scales.maximalExponent, Nat.zero_le scales.dimension]
  calc
    3 * scales.Lambda ell.1 ≤ 3 * |Real.log scales.epsilon| ^
        (scales.maximalExponent * (10 * scales.dimension)) := mul_le_mul_of_nonneg_left cluster (by norm_num)
    _ ≤ |Real.log scales.epsilon| ^
        (scales.maximalExponent * (10 * scales.dimension) + 2) := by
      rw [pow_add]
      have square : (3 : ℝ) ≤ |Real.log scales.epsilon| ^ 2 := by nlinarith
      nlinarith [pow_nonneg (abs_nonneg (Real.log scales.epsilon))
        (scales.maximalExponent * (10 * scales.dimension))]
    _ ≤ _ := pow_le_pow_right₀ one exponent

include small in
private theorem twice_gamma_bound :
    2 * (Gamma : ℝ) ≤ |Real.log scales.epsilon| ^ scales.layerExponent := by
  have large := logLarge scales Gamma small
  have first : 2 * (Gamma : ℝ) ≤ |Real.log scales.epsilon| ^ 2 := by nlinarith
  exact first.trans (pow_le_pow_right₀ (by linarith) (layerExponent_ge_two scales))

include dimension small source in
private theorem layer_lines_bound (layer : AtomLayer M.data.layers.bounds) :
    ((M.data.layers.linesOccurringAt layer).card : ℝ) ≤
      |Real.log scales.epsilon| ^ scales.layerExponent := by
  by_cases earlier : layer.1 < ell.1
  · have natural := MoleculeData.card_linesOccurringAt_le_particleCap_mul_clusterCap_sq
      (scales.ceilParameters Gamma ell) M.data M.wellFormed layer
      (source.lowerExactClauseA layer earlier) (source.roots layer earlier)
    have castBound : ((M.data.layers.linesOccurringAt layer).card : ℝ) ≤
        ((⌈scales.A layer.1⌉₊ * ⌈scales.Lambda layer.1⌉₊ ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast natural
    exact castBound.trans (scales.ceil_A_mul_Lambda_sq_cast_le_log_pow dimension
      (logLarge scales Gamma small) ((AtomLayer.le_upper layer).trans
        (source.highest.le.trans (Finset.mem_Icc.mp ell.2).2)))
  · have equal : layer = M.data.layers.bounds.top := by
      apply Subtype.ext
      have upper := AtomLayer.le_upper layer
      have highest := source.highest
      change layer.1 = M.data.layers.bounds.ellHi
      omega
    rw [equal]
    exact source.topParticles.trans (top_scale_bound scales dimension Gamma small ell)

include dimension small source in
private theorem layer_atoms_bound (layer : AtomLayer M.data.layers.bounds) :
    ((M.data.layers.atomsAt layer).card : ℝ) ≤
      |Real.log scales.epsilon| ^ (scales.layerExponent + 1) := by
  have large := logLarge scales Gamma small
  have nonnegative := pow_nonneg (abs_nonneg (Real.log scales.epsilon)) scales.layerExponent
  by_cases earlier : layer.1 < ell.1
  · have clause := source.lowerExactClauseA layer earlier
    have rootClause := source.roots layer earlier
    have atoms := Nat.add_le_add
      (M.card_layerCAtom_le_particleCap_mul_clusterCap_sq_mul_succ_recollisionCap
        (scales.ceilParameters Gamma ell) layer clause rootClause)
      (M.data.card_layerOAtom_le_particleCap_mul_clusterCap
        (scales.ceilParameters Gamma ell) M.wellFormed layer clause rootClause
        (source.forests layer earlier))
    rw [← M.data.card_atomsAt_eq_card_layerCAtom_add_card_layerOAtom] at atoms
    have castAtoms : ((M.data.layers.atomsAt layer).card : ℝ) ≤
        ((⌈scales.A layer.1⌉₊ * ⌈scales.Lambda layer.1⌉₊ ^ 2 * (1 + Gamma) +
          ⌈scales.A layer.1⌉₊ * ⌈scales.Lambda layer.1⌉₊ : ℕ) : ℝ) := by exact_mod_cast atoms
    have index := (AtomLayer.le_upper layer).trans
      (source.highest.le.trans (Finset.mem_Icc.mp ell.2).2)
    have square := scales.ceil_A_mul_Lambda_sq_cast_le_log_pow dimension large index
    have product := scales.ceil_A_mul_Lambda_cast_le_log_pow dimension large index
    calc
      _ ≤ ((⌈scales.A layer.1⌉₊ * ⌈scales.Lambda layer.1⌉₊ ^ 2 * (1 + Gamma) +
          ⌈scales.A layer.1⌉₊ * ⌈scales.Lambda layer.1⌉₊ : ℕ) : ℝ) := castAtoms
      _ ≤ |Real.log scales.epsilon| ^ scales.layerExponent * ((Gamma : ℝ) + 2) := by
        push_cast at square product ⊢
        have multiplied := mul_le_mul_of_nonneg_right square (by positivity : 0 ≤ (1 + (Gamma : ℝ)))
        nlinarith
      _ ≤ |Real.log scales.epsilon| ^ (scales.layerExponent + 1) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_left small nonnegative
  · have equal : layer = M.data.layers.bounds.top := by
      apply Subtype.ext
      have upper := AtomLayer.le_upper layer
      have highest := source.highest
      change layer.1 = M.data.layers.bounds.ellHi
      omega
    rw [equal]
    have structural := M.data.section15ExactLayer_atom_count_le_lines_add_rank
      M.wellFormed M.data.layers.bounds.top
    have integers : ((M.data.layers.atomsAt M.data.layers.bounds.top).card : ℤ) ≤
        (M.data.layers.linesOccurringAt M.data.layers.bounds.top).card + (2 * Gamma : ℕ) := by
      have cap := source.topRecollisions
      omega
    have castAtoms : ((M.data.layers.atomsAt M.data.layers.bounds.top).card : ℝ) ≤
        (M.data.layers.linesOccurringAt M.data.layers.bounds.top).card + 2 * (Gamma : ℝ) := by
      exact_mod_cast integers
    have lines := source.topParticles.trans (top_scale_bound scales dimension Gamma small ell)
    have twice := twice_gamma_bound scales Gamma small
    rw [pow_succ]
    nlinarith

include small source in
private theorem layer_card_bound :
    (Fintype.card (AtomLayer M.data.layers.bounds) : ℝ) ≤ |Real.log scales.epsilon| ^ scales.layers := by
  have count : Fintype.card (AtomLayer M.data.layers.bounds) = ell.1 := by
    rw [LayerBounds.card_atomLayer, source.lowest, source.highest]
    simp
  rw [count]
  calc
    (ell.1 : ℝ) ≤ scales.layers := by exact_mod_cast (Finset.mem_Icc.mp ell.2).2
    _ ≤ (2 : ℝ) ^ scales.layers := by exact_mod_cast (Nat.lt_two_pow_self (n := scales.layers)).le
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (logLarge scales Gamma small) _

include dimension small source

/-- Every original raw particle line, including empty lines, has the same
original logarithmic bound as the already proved regular-F and T cases. -/
theorem realScaleTruncationF_lineCount_cast_le_log_pow :
    (M.data.incidence.lineCount : ℝ) ≤ |Real.log scales.epsilon| ^ scales.sizeExponent := by
  have large := logLarge scales Gamma small
  have cover := M.data.layers.lineCount_le_sum_card_linesOccurringAt_of_allParticleLines source.lifespans
  have castCover : (M.data.incidence.lineCount : ℝ) ≤
      ∑ layer : AtomLayer M.data.layers.bounds, ((M.data.layers.linesOccurringAt layer).card : ℝ) := by
    exact_mod_cast cover
  calc
    _ ≤ ∑ layer : AtomLayer M.data.layers.bounds, ((M.data.layers.linesOccurringAt layer).card : ℝ) := castCover
    _ ≤ ∑ _layer : AtomLayer M.data.layers.bounds, |Real.log scales.epsilon| ^ scales.layerExponent :=
      Finset.sum_le_sum fun layer _ => layer_lines_bound scales dimension Gamma small ell M source layer
    _ = (Fintype.card (AtomLayer M.data.layers.bounds) : ℝ) * |Real.log scales.epsilon| ^ scales.layerExponent := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ |Real.log scales.epsilon| ^ scales.layers * |Real.log scales.epsilon| ^ scales.layerExponent :=
      mul_le_mul_of_nonneg_right (layer_card_bound scales Gamma small ell M source) (by positivity)
    _ = |Real.log scales.epsilon| ^ (scales.layers + scales.layerExponent) := (pow_add _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by unfold RealScaleSequence.sizeExponent; omega)

/-- All original C/O atoms are bounded; the exceptional top is counted by
the existing true induced-bond identity, with no new top-cluster premise. -/
theorem realScaleTruncationF_atomCount_cast_le_log_pow :
    (M.data.incidence.atomCount : ℝ) ≤ |Real.log scales.epsilon| ^ scales.sizeExponent := by
  have large := logLarge scales Gamma small
  have castCount : (M.data.incidence.atomCount : ℝ) =
      ∑ layer : AtomLayer M.data.layers.bounds, ((M.data.layers.atomsAt layer).card : ℝ) := by
    exact_mod_cast M.data.atomCount_eq_sum_card_atomsAt
  calc
    _ = ∑ layer : AtomLayer M.data.layers.bounds, ((M.data.layers.atomsAt layer).card : ℝ) := castCount
    _ ≤ ∑ _layer : AtomLayer M.data.layers.bounds, |Real.log scales.epsilon| ^ (scales.layerExponent + 1) :=
      Finset.sum_le_sum fun layer _ => layer_atoms_bound scales dimension Gamma small ell M source layer
    _ = (Fintype.card (AtomLayer M.data.layers.bounds) : ℝ) * |Real.log scales.epsilon| ^ (scales.layerExponent + 1) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ |Real.log scales.epsilon| ^ scales.layers * |Real.log scales.epsilon| ^ (scales.layerExponent + 1) :=
      mul_le_mul_of_nonneg_right (layer_card_bound scales Gamma small ell M source) (by positivity)
    _ = |Real.log scales.epsilon| ^ (scales.layers + scales.layerExponent + 1) := by
      rw [← pow_add]
      congr 1
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by unfold RealScaleSequence.sizeExponent; omega)

/-- The SAME original rho follows from the original atom and all-line
bounds, reusing the existing general Definition-7.1 counting identity. -/
theorem realScaleTruncationF_rho_cast_le_log_pow :
    (M.definition71Rho : ℝ) ≤
      |Real.log scales.epsilon| ^ (scales.sizeExponent + scales.layers + 3) := by
  exact definition71Rho_cast_le_pow_of_original_counts M (logLarge scales Gamma small)
    scales.sizeExponent scales.layers
    (realScaleTruncationF_atomCount_cast_le_log_pow scales dimension Gamma small ell M source)
    (realScaleTruncationF_lineCount_cast_le_log_pow scales dimension Gamma small ell M source)
    (layer_card_bound scales Gamma small ell M source)

/-- The original proved size gives the existing common finite line cap. -/
theorem RealScaleTruncationFClauses.lineCount_le_floor_log_pow :
    M.data.incidence.lineCount ≤ ⌊|Real.log scales.epsilon| ^ scales.sizeExponent⌋₊ :=
  Nat.le_floor (realScaleTruncationF_lineCount_cast_le_log_pow scales dimension Gamma small ell M source)

end
end Boltzmann.Molecule.Section10
