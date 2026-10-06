module

public import Boltzmann.HardSphere.PartialDynamicsDisjointOperators

/-!
# Closure laws for coordinate-local multipliers

Equation (5.10) and equation (5.28) use finite products of real-valued
indicator functions.  This file records the elementary closure properties of
`Definition51FunctionDependsOnlyOn` needed to assemble locality proofs for
those products.  The statements concern equality after restriction only; no
continuity, measurability, or summability property is asserted.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open scoped BigOperators

noncomputable section

/-- A constant real-valued multiplier depends on every particle subset. -/
theorem definition51FunctionDependsOnlyOn_const
    {d N : ℕ} (selected : Definition51ParticleSubset N) (value : ℝ) :
    Definition51FunctionDependsOnlyOn selected
      (fun _ : Definition51FullConfiguration d N ↦ value) := by
  intro _ _ _
  rfl

/-- Coordinate dependence is monotone in the selected support: a function
depending on `smaller` also depends on any larger particle subset. -/
theorem definition51FunctionDependsOnlyOn_mono
    {d N : ℕ} {smaller larger : Definition51ParticleSubset N}
    (hsubset : smaller ⊆ larger)
    (function : Definition51FullConfiguration d N → ℝ)
    (depends : Definition51FunctionDependsOnlyOn smaller function) :
    Definition51FunctionDependsOnlyOn larger function := by
  intro first second hlarger
  apply depends first second
  funext label
  exact congrFun hlarger ⟨label.1, hsubset label.2⟩

/-- The pointwise product of two multipliers depending on the same particle
subset still depends only on that subset. -/
theorem definition51FunctionDependsOnlyOn_mul
    {d N : ℕ} (selected : Definition51ParticleSubset N)
    (first second : Definition51FullConfiguration d N → ℝ)
    (firstDepends : Definition51FunctionDependsOnlyOn selected first)
    (secondDepends : Definition51FunctionDependsOnlyOn selected second) :
    Definition51FunctionDependsOnlyOn selected
      (fun z0 ↦ first z0 * second z0) := by
  intro left right hrestriction
  change first left * second left = first right * second right
  rw [firstDepends left right hrestriction,
    secondDepends left right hrestriction]

/-- A finite product of multipliers depending on one particle subset still
depends only on that subset. -/
theorem definition51FunctionDependsOnlyOn_fintypeProduct
    {d N : ℕ} (selected : Definition51ParticleSubset N)
    {Index : Type*} [Fintype Index]
    (factor : Index → Definition51FullConfiguration d N → ℝ)
    (factorDepends : ∀ index,
      Definition51FunctionDependsOnlyOn selected (factor index)) :
    Definition51FunctionDependsOnlyOn selected
      (fun z0 ↦ ∏ index, factor index z0) := by
  classical
  intro left right hrestriction
  apply Finset.prod_congr rfl
  intro index _
  exact factorDepends index left right hrestriction

end

end Boltzmann.HardSphere
