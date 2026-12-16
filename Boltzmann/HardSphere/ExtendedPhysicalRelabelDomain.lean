module

public import Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput
public import Boltzmann.Statistical.ConfigurationAppend

/-!
# One initial null exceptional set for all physical relabelings

Locked source: arXiv:2408.07818v3, Definitions 3.7 and 4.1 and
Proposition 4.5(1), printed pages 27 and 35. The existing physical action
is precomposition: `relabelConfiguration sigma z i = z (sigma i)`.
The original Alexander exceptional set need not be invariant. Its union
of preimages under all permutations is explicitly proved null, and its
complement is invariant under every physical relabeling. No time-indexed
union or pointwise assertion at exceptional inputs is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput

open MeasureTheory Set Boltzmann.Statistical
open scoped NNReal

noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
  {reading : Definition43ClusterSizeReading}
  {context : Definition43TruncationContext d N epsilon tau Lambda Gamma}

/-- The explicit finite permutation saturation of the original initial
exceptional set. It does not remove collisions at all observation times. -/
def physicalRelabelExceptional
    (input : Proposition45AlexanderAERegularityInput reading context) :
    Set (Configuration d N) :=
  ⋃ sigma : Equiv.Perm (Fin N), relabelConfiguration sigma ⁻¹' input.exceptional

/-- Physical relabeling preserves volume, so the finite saturation of the
original exceptional set remains outer-null without a measurability premise. -/
theorem physicalRelabelExceptional_null
    (input : Proposition45AlexanderAERegularityInput reading context) :
    volume input.physicalRelabelExceptional = 0 := by
  apply measure_iUnion_null
  intro sigma
  exact (measurePreserving_relabelConfiguration sigma).quasiMeasurePreserving.preimage_null
    input.exceptional_null

/-- Outside the common exceptional set, every relabeled initial state has
an actual Alexander certificate. -/
theorem not_mem_physicalRelabelExceptional_iff
    (input : Proposition45AlexanderAERegularityInput reading context)
    (initial : Configuration d N) :
    initial ∉ input.physicalRelabelExceptional ↔
      ∀ sigma : Equiv.Perm (Fin N), relabelConfiguration sigma initial ∉ input.exceptional := by
  simp only [physicalRelabelExceptional, mem_iUnion, mem_preimage, not_exists]

/-- The new exceptional set explicitly contains the original one. -/
theorem exceptional_subset_physicalRelabelExceptional
    (input : Proposition45AlexanderAERegularityInput reading context) :
    input.exceptional ⊆ input.physicalRelabelExceptional := by
  intro initial inside
  exact mem_iUnion.mpr ⟨Equiv.refl (Fin N), inside⟩

/-- The good domain is invariant under every physical relabeling. -/
theorem not_mem_physicalRelabelExceptional_relabel
    (input : Proposition45AlexanderAERegularityInput reading context)
    (initial : Configuration d N) (outside : initial ∉ input.physicalRelabelExceptional)
    (sigma : Equiv.Perm (Fin N)) :
    relabelConfiguration sigma initial ∉ input.physicalRelabelExceptional := by
  rw [input.not_mem_physicalRelabelExceptional_iff] at outside ⊢
  intro rho
  exact outside (rho.trans sigma)

/-- Relabeling preserves membership in the explicitly enlarged null set. -/
theorem physicalRelabelExceptional_relabel_iff
    (input : Proposition45AlexanderAERegularityInput reading context)
    (initial : Configuration d N) (sigma : Equiv.Perm (Fin N)) :
    relabelConfiguration sigma initial ∈ input.physicalRelabelExceptional ↔
      initial ∈ input.physicalRelabelExceptional := by
  have forward := input.not_mem_physicalRelabelExceptional_relabel initial
  have backward := input.not_mem_physicalRelabelExceptional_relabel
    (relabelConfiguration sigma initial)
  constructor
  · intro inside
    by_contra outside
    exact forward outside sigma inside
  · intro inside
    by_contra outside
    have originalOutside := backward outside sigma.symm
    rw [relabelConfiguration_symm] at originalOutside
    exact originalOutside inside

end

end Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput
