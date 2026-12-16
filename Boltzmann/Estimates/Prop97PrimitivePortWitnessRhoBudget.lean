module

public import Boltzmann.Estimates.Prop97PrimitivePortWitnessNoneBudget
public import Boltzmann.Estimates.Prop97BlueprintInterface
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Binding the original-source witness threshold to corrected rho

The threshold reads the original decorated source's Definition 7.1 rho and
the same I2 combination constant C12. The finite-family budget follows from
the actual none-cell producer, with its nonempty original restriction and
all primitive/uniform/disjoint qualifications retained explicitly.

This module does not produce nonemptiness of a pulled-back native cell or a
complete Proposition 9.7 operation word.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- One more than the natural floor of the SAME original rho/C12 budget. -/
def q97PrimitivePortWitnessRhoThreshold (source : InitialGainMolecule)
    (constants : Proposition97Blueprint.CombinationConstants) : ℕ :=
  ⌊constants.cTwelve⁻¹ * (source.definition71Rho : ℝ)⌋₊ + 1

/-- A large-cell k-witness exceeds the original real rho/C12 threshold. -/
theorem q97_primitive_port_witness_rho_threshold_gt (source : InitialGainMolecule)
    (constants : Proposition97Blueprint.CombinationConstants) :
    constants.cTwelve⁻¹ * (source.definition71Rho : ℝ) <
      (q97PrimitivePortWitnessRhoThreshold source constants : ℝ) := by
  simpa only [q97PrimitivePortWitnessRhoThreshold, Nat.cast_add, Nat.cast_one] using
    (Nat.lt_floor_add_one (constants.cTwelve⁻¹ * (source.definition71Rho : ℝ)))

/-- The actual no-witness cell pays the original corrected-rho finite-family
budget. In particular, target-cell nonemptiness is not used as a substitute
for the explicit nonemptiness of this SAME original restriction. -/
theorem q97_primitive_port_witness_none_rho_budget (source : InitialGainMolecule)
    (constants : Proposition97Blueprint.CombinationConstants) {d : ℕ}
    (D : source.molecule.data.incidence.SplittingData d)
    (R : Set (Definition94Variables d source.molecule.data.incidence))
    (restriction : R ⊆ q97PrimitivePortWitnessCell source.molecule.data D
      (q97PrimitivePortWitnessRhoThreshold source constants)
      (Fin.last (Fintype.card (q97PrimitivePortWitness source.molecule.data
        (q97PrimitivePortWitnessRhoThreshold source constants)))))
    (present : R.Nonempty) (pairs : Finset (Finset source.molecule.data.incidence.Atom))
    (disjoint : ∀ first ∈ pairs, ∀ second ∈ pairs, first ≠ second → Disjoint first second)
    (certified : ∀ pair ∈ pairs, ∃ first second : source.molecule.data.incidence.Atom,
      first ≠ second ∧ pair = {first, second} ∧
        source.molecule.data.incidence.PrimitivePair source.molecule.data.layers first second ∧
        source.molecule.data.incidence.ActualUniformStrongPairPorts D R first second) :
    (pairs.card : ℝ) ≤ constants.cTwelve⁻¹ * (source.definition71Rho : ℝ) := by
  have strict := q97_primitive_port_witness_none_budget source.molecule.data D
    (q97PrimitivePortWitnessRhoThreshold source constants) R restriction present
    pairs disjoint certified
  have belowFloor : pairs.card ≤
      ⌊constants.cTwelve⁻¹ * (source.definition71Rho : ℝ)⌋₊ :=
    Nat.lt_succ_iff.mp strict
  have nonnegative : 0 ≤ constants.cTwelve⁻¹ * (source.definition71Rho : ℝ) :=
    mul_nonneg (inv_nonneg.mpr constants.cTwelve_pos.le) (Nat.cast_nonneg _)
  exact (Nat.le_floor_iff nonnegative).mp belowFloor

end
end Boltzmann.HardSphere
