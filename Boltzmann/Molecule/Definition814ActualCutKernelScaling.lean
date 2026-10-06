module

public import Boltzmann.Molecule.Definition814GeneralCutProfileKernelComposition

/-!
# Literal finite prefactors through the actual ordered cut operator

The first paragraph of Proposition 8.14 on printed page 72 keeps the
original integer epsilon exponent. For the finite-tree induction this
requires moving the actual two child prefactors through their dependent
free-before-fixed composition, not merely multiplying a root observable.
This is an ordinary-kernel identity, retaining the entire original test
and the same copied boundary. It supplies no native singular fiber law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualCutKernelScaling

open Classical MeasureTheory ProbabilityTheory
open GeneralCutProfileKernelComposition GeneralCutFreeFixedParameters
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOrderedCoordinates
open MoleculeData.GeneralCutAnchoredIntegral
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

/-- Constant multiplication of the actual measure in each kernel fiber. -/
def scaledKernel (coefficient : ℝ≥0∞) (kernel : Kernel A B)
    [IsSFiniteKernel kernel] : Kernel A B :=
  kernel.withDensity (fun _ _ => coefficient)

/-- Exact fiber measure, with no normalization of total mass. -/
theorem scaledKernel_apply (coefficient : ℝ≥0∞) (kernel : Kernel A B)
    [IsSFiniteKernel kernel] (parameter : A) :
    scaledKernel coefficient kernel parameter = coefficient • kernel parameter := by
  rw [scaledKernel, Kernel.withDensity_apply _ measurable_const, withDensity_const]

/-- Finite printed coefficients preserve s-finiteness, including zero. -/
theorem isSFiniteKernel_scaledKernel (coefficient : ℝ≥0∞) (kernel : Kernel A B)
    [IsSFiniteKernel kernel] (finite : coefficient ≠ ∞) :
    IsSFiniteKernel (scaledKernel coefficient kernel) :=
  Kernel.IsSFiniteKernel.withDensity kernel (fun _ _ => finite)

/-- Lower integrals retain arbitrary infinite values under the exact scalar. -/
theorem lintegral_scaledKernel (coefficient : ℝ≥0∞) (kernel : Kernel A B)
    [IsSFiniteKernel kernel] (parameter : A) (Q : B → ℝ≥0∞) :
    (∫⁻ point, Q point ∂scaledKernel coefficient kernel parameter) =
      coefficient * ∫⁻ point, Q point ∂kernel parameter := by
  rw [scaledKernel_apply, lintegral_smul_measure, smul_eq_mul]

attribute [local instance] isSFiniteKernel_composeGeneralCutKernels

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom) (d : ℕ)

local notation "Free" => MoleculeData.incidence (generalCutOutputData data wellFormed selection true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wellFormed selection false)

/-- Both actual child coefficients survive dependent composition, in the
same original input carrier and with the same complete arbitrary Q. -/
theorem composeGeneralCutKernels_scaled
    (free : Kernel (Definition73FixedPhaseConfiguration d Free)
      (Definition73RealAssociatedVariables d Free))
    (fixed : Kernel (Definition73FixedPhaseConfiguration d Fixed)
      (Definition73RealAssociatedVariables d Fixed))
    [IsSFiniteKernel free] [IsSFiniteKernel fixed]
    (left right : ℝ≥0∞) (finiteLeft : left ≠ ∞) (finiteRight : right ≠ ∞) :
    composeGeneralCutKernels data wellFormed selection d
        (scaledKernel left free) (scaledKernel right fixed) =
      scaledKernel (left * right)
        (composeGeneralCutKernels data wellFormed selection d free fixed) := by
  letI := isSFiniteKernel_scaledKernel left free finiteLeft
  letI := isSFiniteKernel_scaledKernel right fixed finiteRight
  apply Kernel.ext
  intro originalFixed
  apply Measure.ext_of_lintegral _
  intro Q hQ
  rw [lintegral_composeGeneralCutKernels data wellFormed selection d
    (scaledKernel left free) (scaledKernel right fixed) originalFixed hQ,
    lintegral_scaledKernel]
  simp_rw [lintegral_scaledKernel]
  rw [lintegral_composeGeneralCutKernels data wellFormed selection d free fixed originalFixed hQ]
  rw [lintegral_const_mul' right _ finiteRight]
  exact (mul_assoc _ _ _).symm

end

end Boltzmann.Molecule.ActualCutKernelScaling
