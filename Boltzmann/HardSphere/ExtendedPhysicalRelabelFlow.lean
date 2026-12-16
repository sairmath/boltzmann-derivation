module

public import Boltzmann.HardSphere.ExtendedPhysicalRelabelCertificate
public import Boltzmann.HardSphere.ExtendedPhysicalRelabelDomain
public import Boltzmann.HardSphere.ExtendedAEFiniteHistoryCoverage

/-!
# Actual E-flow covariance under physical particle relabeling

Locked source: arXiv:2408.07818v3, Definitions 3.7 and 4.1,
Proposition 4.5(1), and its complete Appendix A proof, printed pages
27, 35 and 186--188. The literal relabeled E certificate satisfies the
same constant-true gate. Alexander uniqueness identifies it with every
certificate selected at the relabeled initial configuration.

The explicitly enlarged initial exceptional set is null and works before
all finite particle permutations, all times, and all fallback choices.
Fallbacks are used only outside their exceptional set; no covariance is
asserted for arbitrary bad-state values or history-dependent T gates.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput

open MeasureTheory Boltzmann.Statistical
open scoped NNReal

noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
  {reading : Definition43ClusterSizeReading}
  {context : Definition43TruncationContext d N epsilon tau Lambda Gamma}

/-- On the explicit common good domain, every target E certificate is
the literal relabeling of every source E certificate, as whole trajectories. -/
theorem allExtendedCertificates_physicalRelabel_of_not_mem
    (input : Proposition45AlexanderAERegularityInput reading context)
    (initial : Configuration d N) (outside : initial ∉ input.physicalRelabelExceptional)
    (sigma : Equiv.Perm (Fin N))
    (source : ExtendedDynamicsCertificate epsilon initial)
    (target : ExtendedDynamicsCertificate epsilon (relabelConfiguration sigma initial)) :
    target.trajectory = fun time => relabelConfiguration sigma (source.trajectory time) := by
  have targetOutside := (input.not_mem_physicalRelabelExceptional_iff initial).mp outside sigma
  obtain ⟨reference, unique⟩ :=
    input.extended_wellDefined_off_exceptional (relabelConfiguration sigma initial) targetOutside
  exact (unique target).trans (unique (source.physicalRelabel sigma)).symm

/-- Raw totalizations with arbitrary separate fallbacks commute with physical
relabeling on the proved common good domain, uniformly for every time. -/
theorem extendedAEFlowMapWithFallback_physicalRelabel_of_not_mem
    (input : Proposition45AlexanderAERegularityInput reading context)
    (initial : Configuration d N) (outside : initial ∉ input.physicalRelabelExceptional)
    (sigma : Equiv.Perm (Fin N))
    (first second : ℝ≥0 → Configuration d N → Configuration d N) (query : ℝ≥0) :
    input.extendedAERealization.flowMapWithFallback first query
        (relabelConfiguration sigma initial) =
      relabelConfiguration sigma
        (input.extendedAERealization.flowMapWithFallback second query initial) := by
  have sourceOutside : initial ∉ input.exceptional :=
    fun inside => outside (input.exceptional_subset_physicalRelabelExceptional inside)
  have targetOutside := (input.not_mem_physicalRelabelExceptional_iff initial).mp outside sigma
  rw [input.extendedAERealization.flowMapWithFallback_apply_of_not_mem
      first query (relabelConfiguration sigma initial) targetOutside,
    input.extendedAERealization.flowMapWithFallback_apply_of_not_mem
      second query initial sourceOutside]
  exact congrFun (input.allExtendedCertificates_physicalRelabel_of_not_mem
    initial outside sigma (input.extendedCertificate initial sourceOutside)
      (input.extendedCertificate (relabelConfiguration sigma initial) targetOutside)) query

/-- One initial AE domain precedes all physical permutations, all fallback
choices on both sides, and all observation times. -/
theorem ae_allPermutations_allFallbacks_allTimes_extendedAEFlowMap_physicalRelabel
    (input : Proposition45AlexanderAERegularityInput reading context) :
    ∀ᵐ initial : Configuration d N ∂volume, ∀ sigma : Equiv.Perm (Fin N),
      ∀ first second : ℝ≥0 → Configuration d N → Configuration d N,
        ∀ query : ℝ≥0,
          input.extendedAERealization.flowMapWithFallback first query
              (relabelConfiguration sigma initial) =
            relabelConfiguration sigma
              (input.extendedAERealization.flowMapWithFallback second query initial) := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp input.physicalRelabelExceptional_null]
    with initial outside
  exact input.extendedAEFlowMapWithFallback_physicalRelabel_of_not_mem initial outside

/-- The actual selected identity-fallback E-flow commutes with all physical
permutations at all times on the same initial full-volume set. -/
theorem ae_allPermutations_allTimes_extendedAEFlowMap_physicalRelabel
    (input : Proposition45AlexanderAERegularityInput reading context) :
    ∀ᵐ initial : Configuration d N ∂volume, ∀ sigma : Equiv.Perm (Fin N),
      ∀ query : ℝ≥0,
        input.extendedAERealization.flowMap query (relabelConfiguration sigma initial) =
          relabelConfiguration sigma (input.extendedAERealization.flowMap query initial) :=
  input.ae_allPermutations_allFallbacks_allTimes_extendedAEFlowMap_physicalRelabel.mono
    (fun _ agrees sigma => agrees sigma (fun _ state => state) (fun _ state => state))

end

end Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput
