module

public import Boltzmann.HardSphere.ModifiedFlowForwardNullImage

/-!
# AE congruence of the actual fiber-sum transport from its integral law

The existing integral-preservation law yields FORWARD preservation of null
images under the SAME actual modified flow. Outside the image of the input
disagreement set, every member of an actual output fiber has equal input
values. Exact fiberwise congruence therefore proves output AE equality.

For two multiplier representatives, the disagreement set is fixed BEFORE
choosing a density. A single output AE set works for ALL densities and
their explicit summability proofs. This is not an uncountable intersection
over densities, nor a consequence of ordinary forward QMP or finite fibers.

The existing ModifiedFlowPreservesL1Integral law remains an explicit
hypothesis on this same realization. It is NOT proved here for arbitrary
prescribed dynamics or for a supplied retained-boundary flow. No source-flow
compatibility, positivity theorem for a new operator, or physical (5.59)
is asserted by these conditional analytic consequences.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open MeasureTheory
open scoped NNReal

noncomputable section

variable {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsRealization epsilon Pro)
    (preservesIntegral : ModifiedFlowPreservesL1Integral realization)
    (time : ℝ≥0)

include preservesIntegral

/-- The SAME existing integral law makes actual summable fiber transport
respect input AE equality, without requiring input measurability or
integrability beyond the explicit law used on a null-set indicator. -/
theorem modifiedFlowOperator_ae_eq_of_preservesL1Integral
    {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (first second : Boltzmann.Configuration d N → E)
    (firstSummable : ModifiedFlowFiberSummable realization time first)
    (secondSummable : ModifiedFlowFiberSummable realization time second)
    (equal : first =ᵐ[volume] second) :
    modifiedFlowOperator realization time first firstSummable =ᵐ[volume]
      modifiedFlowOperator realization time second secondSummable := by
  have badNull : volume {input | first input ≠ second input} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [equal] with input agrees
    exact fun different => different agrees
  have imageNull := modifiedFlowMap_image_volume_eq_zero_of_preservesL1Integral
    realization preservesIntegral time badNull
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp imageNull] with output avoids
  simp only [modifiedFlowOperator_eq_tsum]
  apply tsum_congr
  intro input
  by_contra different
  exact avoids ⟨input.1, different, input.2⟩

/-- One output AE set works for EVERY density once two actual multiplier
representatives agree AE. Both signed fiber summability obligations remain
explicit; no density selection or intersection over all densities occurs. -/
theorem modifiedFlowOperator_mul_ae_eq_forall_of_preservesL1Integral
    (first second : Boltzmann.Configuration d N → ℝ)
    (equal : first =ᵐ[volume] second) :
    ∀ᵐ output : Boltzmann.Configuration d N ∂volume,
      ∀ (density : Boltzmann.Configuration d N → ℝ)
        (firstSummable : ModifiedFlowFiberSummable realization time
          (fun input => first input * density input))
        (secondSummable : ModifiedFlowFiberSummable realization time
          (fun input => second input * density input)),
        modifiedFlowOperator realization time
            (fun input => first input * density input) firstSummable output =
          modifiedFlowOperator realization time
            (fun input => second input * density input) secondSummable output := by
  have badNull : volume {input | first input ≠ second input} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [equal] with input agrees
    exact fun different => different agrees
  have imageNull := modifiedFlowMap_image_volume_eq_zero_of_preservesL1Integral
    realization preservesIntegral time badNull
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp imageNull] with output avoids
  intro density firstSummable secondSummable
  simp only [modifiedFlowOperator_eq_tsum]
  apply tsum_congr
  intro input
  have agrees : first input.1 = second input.1 := by
    by_contra different
    exact avoids ⟨input.1, different, input.2⟩
  rw [agrees]

end

end Boltzmann.HardSphere
