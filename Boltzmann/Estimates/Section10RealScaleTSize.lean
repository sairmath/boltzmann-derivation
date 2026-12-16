module

public import Boltzmann.Molecule.Section10.RealScaleTSource
public import Boltzmann.Estimates.Section10RealScaleSize
public import Boltzmann.HardSphere.ExactDefinition320TFinite

/-!
# Original real-scale T size bounds from the existing exact-T carrier bounds

The original T source enters the existing ceiling-cap predicate. Its proved
complete raw atom and line bounds are reused unchanged. Only the original
real-scale comparisons are applied; no enumeration or counting result is
an input, and the original singleton interval and carriers are preserved.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10

noncomputable section

variable (scales : RealScaleSequence) (dimension : 1 ≤ scales.dimension)
variable (Gamma : ℕ) (small : (Gamma : ℝ) + 2 ≤ |Real.log scales.epsilon|)
variable (ell : PositiveCumulantLayerIndex scales.layers) (M : LabeledMolecule)
variable (source : RealScaleTClauses scales Gamma ell M)

include dimension small source

/-- The complete original T line carrier has the same original logarithmic
size exponent as the regular-F family, without changing its real scales. -/
theorem realScaleT_lineCount_cast_le_log_pow :
    (M.data.incidence.lineCount : ℝ) ≤ |Real.log scales.epsilon| ^ scales.sizeExponent := by
  have large : 2 ≤ |Real.log scales.epsilon| := by
    have := Nat.cast_nonneg (α := ℝ) Gamma
    linarith
  have bounded := (source.toExactRepresentative (by linarith)).lineCount_le_exactTLineBound
  change M.data.incidence.lineCount ≤ ⌈scales.A ell.1⌉₊ * ⌈scales.Lambda ell.1⌉₊ ^ 2 at bounded
  calc
    _ ≤ ((⌈scales.A ell.1⌉₊ * ⌈scales.Lambda ell.1⌉₊ ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr bounded
    _ ≤ |Real.log scales.epsilon| ^ scales.layerExponent :=
      scales.ceil_A_mul_Lambda_sq_cast_le_log_pow dimension large (Finset.mem_Icc.mp ell.2).2
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by unfold RealScaleSequence.sizeExponent; omega)

/-- The existing complete T atom bound, transported through the original
real recurrences and the original Gamma-smallness convention. -/
theorem realScaleT_atomCount_cast_le_log_pow :
    (M.data.incidence.atomCount : ℝ) ≤ |Real.log scales.epsilon| ^ scales.sizeExponent := by
  have large : 2 ≤ |Real.log scales.epsilon| := by
    have := Nat.cast_nonneg (α := ℝ) Gamma
    linarith
  have bounded := (source.toExactRepresentative (by linarith)).atomCount_le_exactTAtomBound
  change M.data.incidence.atomCount ≤
    ⌈scales.A ell.1⌉₊ * ⌈scales.Lambda ell.1⌉₊ ^ 2 * (1 + Gamma) +
      ⌈scales.A ell.1⌉₊ * ⌈scales.Lambda ell.1⌉₊ at bounded
  have square := scales.ceil_A_mul_Lambda_sq_cast_le_log_pow dimension large (Finset.mem_Icc.mp ell.2).2
  have product := scales.ceil_A_mul_Lambda_cast_le_log_pow dimension large (Finset.mem_Icc.mp ell.2).2
  have gammaBound : ((1 + Gamma : ℕ) : ℝ) ≤ |Real.log scales.epsilon| := by
    push_cast
    linarith
  calc
    _ ≤ ((⌈scales.A ell.1⌉₊ * ⌈scales.Lambda ell.1⌉₊ ^ 2 * (1 + Gamma) +
      ⌈scales.A ell.1⌉₊ * ⌈scales.Lambda ell.1⌉₊ : ℕ) : ℝ) := Nat.cast_le.mpr bounded
    _ ≤ |Real.log scales.epsilon| ^ scales.layerExponent * |Real.log scales.epsilon| +
        |Real.log scales.epsilon| ^ scales.layerExponent := by
      rw [Nat.cast_add, Nat.cast_mul]
      exact add_le_add (mul_le_mul square gammaBound (Nat.cast_nonneg _) (by positivity)) product
    _ ≤ |Real.log scales.epsilon| ^ (scales.layerExponent + 2) := by
      rw [pow_add]
      have quadratic : |Real.log scales.epsilon| + 1 ≤ |Real.log scales.epsilon| ^ 2 := by nlinarith
      nlinarith [pow_nonneg (abs_nonneg (Real.log scales.epsilon)) scales.layerExponent]
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by unfold RealScaleSequence.sizeExponent; omega)

/-- The common finite line cap uses only the original real size bound. -/
theorem RealScaleTClauses.lineCount_le_floor_log_pow :
    M.data.incidence.lineCount ≤ ⌊|Real.log scales.epsilon| ^ scales.sizeExponent⌋₊ :=
  Nat.le_floor (realScaleT_lineCount_cast_le_log_pow scales dimension Gamma small ell M source)

end
end Boltzmann.Molecule.Section10
