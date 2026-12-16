module

public import Boltzmann.HardSphere.ExactDefinition320RawCarrierBounds
public import Boltzmann.Estimates.PageSixtyTwoStepTwoFixedScales

/-!
# Logarithmic size bounds for the existing natural-cap model

Source motivation: Proposition 7.2 proof part 1 (page 63), Proposition
10.4(1) (page 96), and Definition 1.6(2)--(3) (page 14) of the locked paper.

These auxiliary theorems use Proposition325Parameters and the corrected
regular-F predicate with its natural caps. The explicit exponent depends
only on scaleDimension and L. The explicit premise
Gamma + 2 <= |log epsilon| absorbs the layer and Gamma factors.

The model first takes floor(|log epsilon|), then raises that cap to powers.
The paper iterates the REAL recurrence (1.32). These procedures are NOT
identified. These bounds therefore do not cover every member of the
paper's real-parameter F without an additional exact carrier/scale bridge.
The invoked terminal-power theorems concern only the existing natural
recurrences. No paper parameter is rounded by this module.
No quantitative Proposition 7.2 or unrestricted Proposition 10.4 is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open scoped BigOperators
open Boltzmann.Estimates

noncomputable section

namespace Proposition325Parameters

/-- The largest exponent from the existing natural-cap recurrence,
unrolled from the terminal layer down to layer zero. -/
def maximalLayerExponent (parameters : Proposition325Parameters) : ℕ :=
  ((10 * parameters.scaleDimension) ^ 2) ^ parameters.L

/-- The single-layer size exponent `((10 d)^2)^L (1 + 20 d)`, bounding
`A_k Lambda_k^2` by `A_L` to this power for every `k <= L`. -/
def layerSizeExponent (parameters : Proposition325Parameters) : ℕ :=
  parameters.maximalLayerExponent * (1 + 20 * parameters.scaleDimension)

/-- The auxiliary size exponent depends only on dimension and L. -/
def proposition104SizeExponent (parameters : Proposition325Parameters) : ℕ :=
  parameters.L + parameters.layerSizeExponent + 2

theorem one_le_A_terminal (parameters : Proposition325Parameters) :
    1 ≤ parameters.A parameters.L :=
  parameters.A_positive parameters.L le_rfl

/-- Every `A_k` is at most `A_L` to the maximal exponent. -/
theorem A_le_terminal_pow_maximalLayerExponent
    (parameters : Proposition325Parameters)
    (hd : 1 ≤ parameters.scaleDimension) {k : ℕ} (hk : k ≤ parameters.L) :
    parameters.A k ≤ parameters.A parameters.L ^ parameters.maximalLayerExponent := by
  rw [proposition325_A_eq_terminal_pow parameters hk]
  apply Nat.pow_le_pow_right parameters.one_le_A_terminal
  unfold maximalLayerExponent
  apply Nat.pow_le_pow_right
  · exact Nat.one_le_pow _ _ (by omega)
  · exact Nat.sub_le _ _

/-- Every `Lambda_k` is at most `A_L` to the maximal exponent times `10 d`. -/
theorem Lambda_le_terminal_pow_maximalLayerExponent
    (parameters : Proposition325Parameters)
    (hd : 1 ≤ parameters.scaleDimension) {k : ℕ} (hk : k ≤ parameters.L) :
    parameters.Lambda k ≤
      parameters.A parameters.L ^
        (parameters.maximalLayerExponent * (10 * parameters.scaleDimension)) := by
  rw [proposition325_Lambda_eq_terminal_pow parameters hk]
  apply Nat.pow_le_pow_right parameters.one_le_A_terminal
  apply Nat.mul_le_mul_right
  unfold maximalLayerExponent
  apply Nat.pow_le_pow_right
  · exact Nat.one_le_pow _ _ (by omega)
  · exact Nat.sub_le _ _

/-- `A_k Lambda_k^2 <= A_L^{layerSizeExponent}` for every `k <= L`. -/
theorem A_mul_Lambda_sq_le (parameters : Proposition325Parameters)
    (hd : 1 ≤ parameters.scaleDimension) {k : ℕ} (hk : k ≤ parameters.L) :
    parameters.A k * parameters.Lambda k ^ 2 ≤
      parameters.A parameters.L ^ parameters.layerSizeExponent := by
  calc
    parameters.A k * parameters.Lambda k ^ 2
        ≤ parameters.A parameters.L ^ parameters.maximalLayerExponent *
            (parameters.A parameters.L ^
              (parameters.maximalLayerExponent * (10 * parameters.scaleDimension))) ^ 2 :=
          Nat.mul_le_mul (parameters.A_le_terminal_pow_maximalLayerExponent hd hk)
            (Nat.pow_le_pow_left
              (parameters.Lambda_le_terminal_pow_maximalLayerExponent hd hk) 2)
    _ = parameters.A parameters.L ^ parameters.layerSizeExponent := by
          rw [← pow_mul, ← pow_add]
          unfold layerSizeExponent
          ring_nf

/-- `A_k Lambda_k <= A_L^{layerSizeExponent}` for every `k <= L`. -/
theorem A_mul_Lambda_le (parameters : Proposition325Parameters)
    (hd : 1 ≤ parameters.scaleDimension) {k : ℕ} (hk : k ≤ parameters.L) :
    parameters.A k * parameters.Lambda k ≤
      parameters.A parameters.L ^ parameters.layerSizeExponent := by
  calc
    parameters.A k * parameters.Lambda k
        ≤ parameters.A parameters.L ^ parameters.maximalLayerExponent *
            parameters.A parameters.L ^
              (parameters.maximalLayerExponent * (10 * parameters.scaleDimension)) :=
          Nat.mul_le_mul (parameters.A_le_terminal_pow_maximalLayerExponent hd hk)
            (parameters.Lambda_le_terminal_pow_maximalLayerExponent hd hk)
    _ = parameters.A parameters.L ^
          (parameters.maximalLayerExponent * (1 + 10 * parameters.scaleDimension)) := by
          rw [← pow_add]
          ring_nf
    _ ≤ parameters.A parameters.L ^ parameters.layerSizeExponent := by
          apply Nat.pow_le_pow_right parameters.one_le_A_terminal
          unfold layerSizeExponent
          apply Nat.mul_le_mul_left
          omega

/-- The gate-B1 line bound at layer `ell` is at most `ell A_L^{layerSizeExponent}`. -/
theorem exactFLineBound_le (parameters : Proposition325Parameters)
    (hd : 1 ≤ parameters.scaleDimension)
    (ell : PositiveCumulantLayerIndex parameters.L) :
    (parameters.fParameters ell).exactFLineBound ≤
      ell.1 * parameters.A parameters.L ^ parameters.layerSizeExponent := by
  unfold MoleculeData.Definition320Parameters.exactFLineBound
  change ∑ k ∈ Finset.Icc 1 ell.1, parameters.A k * parameters.Lambda k ^ 2 ≤ _
  calc
    ∑ k ∈ Finset.Icc 1 ell.1, parameters.A k * parameters.Lambda k ^ 2
        ≤ ∑ _k ∈ Finset.Icc 1 ell.1,
            parameters.A parameters.L ^ parameters.layerSizeExponent := by
          apply Finset.sum_le_sum
          intro k hk
          exact parameters.A_mul_Lambda_sq_le hd
            ((Finset.mem_Icc.mp hk).2.trans (Finset.mem_Icc.mp ell.2).2)
    _ = ell.1 * parameters.A parameters.L ^ parameters.layerSizeExponent := by
          rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]

/-- The gate-B2.1 atom bound at layer `ell` is at most
`ell A_L^{layerSizeExponent} (Gamma + 2)`. -/
theorem exactFAtomBound_le (parameters : Proposition325Parameters)
    (hd : 1 ≤ parameters.scaleDimension)
    (ell : PositiveCumulantLayerIndex parameters.L) :
    (parameters.fParameters ell).exactFAtomBound ≤
      ell.1 * (parameters.A parameters.L ^ parameters.layerSizeExponent *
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
            parameters.A parameters.L ^ parameters.layerSizeExponent *
              (parameters.Gamma + 2) := by
          apply Finset.sum_le_sum
          intro k hk
          have hkL : k ≤ parameters.L :=
            (Finset.mem_Icc.mp hk).2.trans (Finset.mem_Icc.mp ell.2).2
          have hsq := parameters.A_mul_Lambda_sq_le hd hkL
          have hlin := parameters.A_mul_Lambda_le hd hkL
          calc
            parameters.A k * parameters.Lambda k ^ 2 * (1 + parameters.Gamma) +
                parameters.A k * parameters.Lambda k
                ≤ parameters.A parameters.L ^ parameters.layerSizeExponent *
                    (1 + parameters.Gamma) +
                  parameters.A parameters.L ^ parameters.layerSizeExponent :=
                  Nat.add_le_add (Nat.mul_le_mul_right _ hsq) hlin
            _ = parameters.A parameters.L ^ parameters.layerSizeExponent *
                  (parameters.Gamma + 2) := by ring
    _ = ell.1 * (parameters.A parameters.L ^ parameters.layerSizeExponent *
          (parameters.Gamma + 2)) := by
          rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]

/-- Under the smallness hypothesis, the layer count is absorbed by
`|log eps|^L`. -/
theorem layerIndex_cast_le_log_pow (parameters : Proposition325Parameters)
    (hlog : 2 ≤ |Real.log parameters.epsilon|)
    (ell : PositiveCumulantLayerIndex parameters.L) :
    (ell.1 : ℝ) ≤ |Real.log parameters.epsilon| ^ parameters.L := by
  have hellL : ell.1 ≤ parameters.L := (Finset.mem_Icc.mp ell.2).2
  have hL : (parameters.L : ℝ) ≤ (2 : ℝ) ^ parameters.L := by
    exact_mod_cast (Nat.lt_two_pow_self (n := parameters.L)).le
  calc
    (ell.1 : ℝ) ≤ (parameters.L : ℝ) := by exact_mod_cast hellL
    _ ≤ (2 : ℝ) ^ parameters.L := hL
    _ ≤ |Real.log parameters.epsilon| ^ parameters.L :=
          pow_le_pow_left₀ (by norm_num) hlog parameters.L

/-- The terminal cap to any natural power is at most `|log eps|` to that power. -/
theorem A_terminal_pow_cast_le_log_pow (parameters : Proposition325Parameters) (n : ℕ) :
    ((parameters.A parameters.L ^ n : ℕ) : ℝ) ≤ |Real.log parameters.epsilon| ^ n := by
  rw [Nat.cast_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) parameters.A_terminal_cast_le_log n

end Proposition325Parameters

open Proposition325Parameters

/-- Auxiliary complete particle-line bound for the existing natural-cap
family under the displayed Gamma/epsilon smallness, with exponent
depending only on d,L. No real-recurrence carrier equivalence is claimed. -/
theorem exactF_lineCount_cast_le_log_pow (parameters : Proposition325Parameters)
    (hd : 1 ≤ parameters.scaleDimension)
    (hsmall : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)
    (ell : PositiveCumulantLayerIndex parameters.L) (M : LabeledMolecule)
    (hF : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M) :
    (M.data.incidence.lineCount : ℝ) ≤
      |Real.log parameters.epsilon| ^ parameters.proposition104SizeExponent := by
  have hlog : 2 ≤ |Real.log parameters.epsilon| := by
    have := Nat.cast_nonneg (α := ℝ) parameters.Gamma
    linarith
  have hone : 1 ≤ |Real.log parameters.epsilon| := by linarith
  have hnat : M.data.incidence.lineCount ≤
      ell.1 * parameters.A parameters.L ^ parameters.layerSizeExponent :=
    le_trans hF.lineCount_le_exactFLineBound (parameters.exactFLineBound_le hd ell)
  calc
    (M.data.incidence.lineCount : ℝ)
        ≤ ((ell.1 * parameters.A parameters.L ^ parameters.layerSizeExponent : ℕ) : ℝ) := by
          exact_mod_cast hnat
    _ = (ell.1 : ℝ) * ((parameters.A parameters.L ^ parameters.layerSizeExponent : ℕ) : ℝ) := by
          push_cast
          ring
    _ ≤ |Real.log parameters.epsilon| ^ parameters.L *
          |Real.log parameters.epsilon| ^ parameters.layerSizeExponent :=
          mul_le_mul (parameters.layerIndex_cast_le_log_pow hlog ell)
            (parameters.A_terminal_pow_cast_le_log_pow _) (Nat.cast_nonneg _)
            (pow_nonneg (abs_nonneg _) _)
    _ = |Real.log parameters.epsilon| ^ (parameters.L + parameters.layerSizeExponent) := by
          rw [pow_add]
    _ ≤ |Real.log parameters.epsilon| ^ parameters.proposition104SizeExponent := by
          apply pow_le_pow_right₀ hone
          unfold proposition104SizeExponent
          omega

/-- Auxiliary complete raw-atom bound for the same natural-cap family,
explicit exponent and smallness premise. -/
theorem exactF_atomCount_cast_le_log_pow (parameters : Proposition325Parameters)
    (hd : 1 ≤ parameters.scaleDimension)
    (hsmall : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)
    (ell : PositiveCumulantLayerIndex parameters.L) (M : LabeledMolecule)
    (hF : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M) :
    (M.data.incidence.atomCount : ℝ) ≤
      |Real.log parameters.epsilon| ^ parameters.proposition104SizeExponent := by
  have hlog : 2 ≤ |Real.log parameters.epsilon| := by
    have := Nat.cast_nonneg (α := ℝ) parameters.Gamma
    linarith
  have hone : 1 ≤ |Real.log parameters.epsilon| := by linarith
  have hnat : M.data.incidence.atomCount ≤
      ell.1 * (parameters.A parameters.L ^ parameters.layerSizeExponent *
        (parameters.Gamma + 2)) :=
    le_trans hF.atomCount_le_exactFAtomBound (parameters.exactFAtomBound_le hd ell)
  have hGamma : ((parameters.Gamma + 2 : ℕ) : ℝ) ≤ |Real.log parameters.epsilon| := by
    push_cast
    exact hsmall
  calc
    (M.data.incidence.atomCount : ℝ)
        ≤ ((ell.1 * (parameters.A parameters.L ^ parameters.layerSizeExponent *
            (parameters.Gamma + 2)) : ℕ) : ℝ) := by
          exact_mod_cast hnat
    _ = (ell.1 : ℝ) *
          (((parameters.A parameters.L ^ parameters.layerSizeExponent : ℕ) : ℝ) *
            ((parameters.Gamma + 2 : ℕ) : ℝ)) := by
          push_cast
          ring
    _ ≤ |Real.log parameters.epsilon| ^ parameters.L *
          (|Real.log parameters.epsilon| ^ parameters.layerSizeExponent *
            |Real.log parameters.epsilon|) := by
          apply mul_le_mul (parameters.layerIndex_cast_le_log_pow hlog ell)
          · exact mul_le_mul (parameters.A_terminal_pow_cast_le_log_pow _) hGamma
              (Nat.cast_nonneg _) (pow_nonneg (abs_nonneg _) _)
          · exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          · exact pow_nonneg (abs_nonneg _) _
    _ = |Real.log parameters.epsilon| ^
          (parameters.L + parameters.layerSizeExponent + 1) := by
          rw [pow_add, pow_add, pow_one, mul_assoc]
    _ ≤ |Real.log parameters.epsilon| ^ parameters.proposition104SizeExponent := by
          apply pow_le_pow_right₀ hone
          unfold proposition104SizeExponent
          omega

end

end Boltzmann.Molecule
