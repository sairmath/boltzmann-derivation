module

public import Boltzmann.Estimates.Proposition72RealTruncationCounting
public import Boltzmann.Molecule.FiniteEnumerationOfFinite

/-!
# Finite original real truncation root fibers without fixing size and rho

The original source bounds both counts at the original real scales. Its
entire literal-root quotient injects into the finite bounded union of the
already proved original fixed-size/rho fibers. No rounded strict trigger,
legacy natural-cap family or new raw-data encoding is used.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10
open Classical Boltzmann.HardSphere
noncomputable section

/-- The original real truncation quotient at the literal root-label set H. -/
abbrev RealScaleTruncationFRootFiber (scales : RealScaleSequence) (Gamma : ℕ)
    (ell : PositiveCumulantLayerIndex scales.layers) (H : Finset ℕ) :=
  Definition320RootFiber (RealScaleTruncationFClauses scales Gamma ell) H

/-- A finite rho cap obtained AFTER evaluating the original real bound. -/
def RealScaleSequence.proposition72RhoCap (scales : RealScaleSequence) : ℕ :=
  ⌊|Real.log scales.epsilon| ^ (scales.sizeExponent + scales.layers + 3)⌋₊

/-- The original total atom and rho ranges; the atom cap equals the
already proved common floor-log cap, without changing any source clause. -/
abbrev RealScaleSequence.proposition72SizeRhoIndex (scales : RealScaleSequence) :=
  Fin (scales.proposition72LineCap + 1) × Fin (scales.proposition72RhoCap + 1)

variable (scales : RealScaleSequence) (Gamma : ℕ)
variable (ell : PositiveCumulantLayerIndex scales.layers) (H : Finset ℕ)
variable (dimension : 1 ≤ scales.dimension)
variable (small : (Gamma : ℝ) + 2 ≤ |Real.log scales.epsilon|)

/-- Place the same original class in its actual representative's bounded
size/rho fiber. Its original class identity is retained exactly. -/
def proposition72TruncationRootToSizeRho
    (fiber : RealScaleTruncationFRootFiber scales Gamma ell H) :
    Σ index : scales.proposition72SizeRhoIndex,
      RealScaleTruncationFFixedSizeRhoFiber scales Gamma ell H index.1.1 index.2.1 := by
  let M := Quotient.out fiber.1
  have atoms : M.1.data.incidence.atomCount ≤ scales.proposition72LineCap :=
    Nat.le_floor (realScaleTruncationF_atomCount_cast_le_log_pow scales dimension Gamma small ell M.1 M.2)
  have budget : M.1.definition71Rho ≤ scales.proposition72RhoCap :=
    Nat.le_floor (realScaleTruncationF_rho_cast_le_log_pow scales dimension Gamma small ell M.1 M.2)
  exact ⟨(⟨M.1.data.incidence.atomCount, Nat.lt_succ_of_le atoms⟩,
    ⟨M.1.definition71Rho, Nat.lt_succ_of_le budget⟩),
    ⟨fiber, ⟨M, Quotient.out_eq fiber.1, rfl, rfl⟩⟩⟩

/-- The bounded placement preserves original class identity and is injective. -/
theorem proposition72TruncationRootToSizeRho_injective :
    Function.Injective (proposition72TruncationRootToSizeRho scales Gamma ell H dimension small) := by
  intro first second same
  exact congrArg (fun indexed : Σ index : scales.proposition72SizeRhoIndex,
    RealScaleTruncationFFixedSizeRhoFiber scales Gamma ell H index.1.1 index.2.1 => indexed.2.1) same

include dimension small in
/-- The full original real root fiber is finite, by the established actual
code injection on each bounded size/rho fiber. -/
theorem proposition72TruncationRootFiber_finite :
    Finite (RealScaleTruncationFRootFiber scales Gamma ell H) := by
  letI (index : scales.proposition72SizeRhoIndex) :
      Finite (RealScaleTruncationFFixedSizeRhoFiber scales Gamma ell H index.1.1 index.2.1) :=
    proposition72TruncationClass_finite scales Gamma ell H index.1.1 index.2.1 dimension small
  exact Finite.of_injective _
    (proposition72TruncationRootToSizeRho_injective scales Gamma ell H dimension small)

/-- An actual complete duplicate-free enumeration of the original root
fiber, with no supplied finiteness or legacy-fiber equivalence premise. -/
def proposition72TruncationRootEnumeration :
    FiniteEnumeration (RealScaleTruncationFRootFiber scales Gamma ell H) := by
  letI := proposition72TruncationRootFiber_finite scales Gamma ell H dimension small
  exact FiniteEnumeration.ofFinite _

end
end Boltzmann.Molecule.Section10
