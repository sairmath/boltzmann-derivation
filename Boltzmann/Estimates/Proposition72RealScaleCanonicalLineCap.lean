module

public import Boltzmann.Estimates.Section10RealScaleSize

/-!
# One uniform original-real-scale line cap for the complete finite code

The natural cap is the floor of the ALREADY PROVED original logarithmic
size bound, not a replacement recurrence. Every original real-source
regular-F representative satisfies it. Its real value is at most the
same original logarithmic power, with no auxiliary structural parameter
or auxiliary epsilon entering this quantitative bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10

noncomputable section

/-- A common finite line cap for every original representative at these
fixed real scales, taken only AFTER the proved logarithmic size estimate. -/
def RealScaleSequence.proposition72LineCap (scales : RealScaleSequence) : ℕ :=
  ⌊|Real.log scales.epsilon| ^ scales.sizeExponent⌋₊

/-- The finite cap costs no more than the original real logarithmic power. -/
theorem RealScaleSequence.proposition72LineCap_cast_le (scales : RealScaleSequence) :
    (scales.proposition72LineCap : ℝ) ≤ |Real.log scales.epsilon| ^ scales.sizeExponent :=
  Nat.floor_le (pow_nonneg (abs_nonneg _) _)

/-- The existing original-real-scale size theorem proves the SAME uniform
line bound for every original regular-F representative. -/
theorem RealScaleRegularFClauses.lineCount_le_proposition72LineCap
    {scales : RealScaleSequence} (dimension : 1 ≤ scales.dimension)
    {Gamma : ℕ} (small : (Gamma : ℝ) + 2 ≤ |Real.log scales.epsilon|)
    {ell : PositiveCumulantLayerIndex scales.layers} {M : LabeledMolecule}
    (source : RealScaleRegularFClauses scales Gamma ell M) :
    M.data.incidence.lineCount ≤ scales.proposition72LineCap :=
  Nat.le_floor (realScaleRegularF_lineCount_cast_le_log_pow
    scales dimension Gamma small ell M source)

end
end Boltzmann.Molecule.Section10
