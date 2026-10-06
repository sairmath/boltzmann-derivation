module

public import Boltzmann.HardSphere.ClusterExpansion

/-!
# Extended and partial flow fibers for Proposition 5.12

Definition 5.1 presents the same selected-particle flow in two ways: as a
flow on the selected configuration alone and as an extended flow on the
full configuration that freezes the complementary coordinates.  This file
proves that a fiber of the extended flow is exactly equivalent to the
corresponding selected-flow fiber.  It then transports signed summability
and identifies the full fiber-sum operator with the ambient partial-flow
operator from Definition 5.1.

These are carrier and series results for an arbitrary certified partial
dynamics family.  They assert no measure preservation, dynamical
compatibility with Section 4, or complement-flow `L1` identity.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open scoped NNReal

noncomputable section

/-! ## Exact extended-to-selected fiber equivalence -/

/-- Extend any actual selected-coordinate map by freezing its complement. -/
def definition512ExtendedConfigurationMap {d N : ℕ}
    (lambda : Definition51ParticleSubset N)
    (flow : Definition51PartialConfiguration d lambda → Definition51PartialConfiguration d lambda)
    (initial : Definition51FullConfiguration d N) : Definition51FullConfiguration d N :=
  definition51MergeConfiguration lambda (flow (definition51RestrictConfiguration lambda initial))
    (definition51RestrictComplementConfiguration lambda initial)

@[simp] theorem definition512ExtendedConfigurationMap_apply_mem {d N : ℕ}
    (lambda : Definition51ParticleSubset N)
    (flow : Definition51PartialConfiguration d lambda → Definition51PartialConfiguration d lambda)
    (initial : Definition51FullConfiguration d N)
    (label : Definition46ParticleLabel N) (member : label ∈ lambda) :
    definition512ExtendedConfigurationMap lambda flow initial label =
      flow (definition51RestrictConfiguration lambda initial) ⟨label, member⟩ :=
  definition51MergeConfiguration_apply_mem lambda _ _ label member

@[simp] theorem definition512ExtendedConfigurationMap_apply_not_mem {d N : ℕ}
    (lambda : Definition51ParticleSubset N)
    (flow : Definition51PartialConfiguration d lambda → Definition51PartialConfiguration d lambda)
    (initial : Definition51FullConfiguration d N)
    (label : Definition46ParticleLabel N) (absent : label ∉ lambda) :
    definition512ExtendedConfigurationMap lambda flow initial label = initial label :=
  definition51MergeConfiguration_apply_not_mem lambda _ _ label absent

/-- The existing fiber equivalence only uses a selected-coordinate map,
so it also applies to actual AE representatives without a total dynamics certificate. -/
def definition512ExtendedMapPreimageEquiv {d N : ℕ}
    (lambda : Definition51ParticleSubset N)
    (flow : Definition51PartialConfiguration d lambda → Definition51PartialConfiguration d lambda)
    (output : Definition51FullConfiguration d N) :
    Definition55FlowPreimage (definition512ExtendedConfigurationMap lambda flow) output ≃
      {input // flow input = definition51RestrictConfiguration lambda output} where
  toFun input := ⟨definition51RestrictConfiguration lambda input.1, by
    funext label
    have h := congrFun input.2 label.1
    rw [definition512ExtendedConfigurationMap_apply_mem lambda flow
      input.1 label.1 label.2] at h
    exact h⟩
  invFun input :=
    ⟨definition51MergeConfiguration lambda input.1
        (definition51RestrictComplementConfiguration lambda output), by
      funext label
      classical
      by_cases hlabel : label ∈ lambda
      · rw [definition512ExtendedConfigurationMap_apply_mem lambda flow
          _ label hlabel]
        have h := congrFun input.2 ⟨label, hlabel⟩
        have restrict_merge : definition51RestrictConfiguration lambda
            (definition51MergeConfiguration lambda input.1
              (definition51RestrictComplementConfiguration lambda output)) =
            input.1 := by
          exact congrArg Prod.fst
            ((definition51SplitConfiguration lambda).apply_symm_apply
              (input.1,
                definition51RestrictComplementConfiguration lambda output))
        rw [restrict_merge]
        exact h
      · rw [definition512ExtendedConfigurationMap_apply_not_mem lambda flow _ label hlabel]
        rw [definition51MergeConfiguration_apply_not_mem lambda input.1
          (definition51RestrictComplementConfiguration lambda output)
          label hlabel]
        rfl⟩
  left_inv input := by
    apply Subtype.ext
    change definition51MergeConfiguration lambda
        (definition51RestrictConfiguration lambda input.1)
        (definition51RestrictComplementConfiguration lambda output) = input.1
    have complement_eq :
        definition51RestrictComplementConfiguration lambda output =
          definition51RestrictComplementConfiguration lambda input.1 := by
      funext label
      have flow_eq : definition512ExtendedConfigurationMap lambda flow
          input.1 = output := input.2
      have h := congrFun flow_eq label.1
      rw [definition512ExtendedConfigurationMap_apply_not_mem lambda flow input.1 label.1 label.2] at h
      exact h.symm
    rw [complement_eq]
    exact definition51Merge_restrictConfiguration lambda input.1
  right_inv input := by
    apply Subtype.ext
    funext label
    exact definition51MergeConfiguration_apply_mem lambda input.1
      (definition51RestrictComplementConfiguration lambda output)
      label.1 label.2


/-- A fiber of the full-carrier extension of a selected flow is exactly the
selected-flow fiber above the selected part of the output. -/
def definition512ExtendedPartialFlowPreimageEquiv
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (lambda : Definition51ParticleSubset N) (time : ℝ≥0)
    (output : Definition51FullConfiguration d N) :
    Definition55FlowPreimage
        (definition51ExtendedPartialFlowMap family lambda time) output ≃
      Definition51PartialFlowPreimage family lambda time
        (definition51RestrictConfiguration lambda output) :=
  definition512ExtendedMapPreimageEquiv lambda (definition51PartialFlowMap family lambda time) output

@[simp]
theorem definition512ExtendedPartialFlowPreimageEquiv_apply_val
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (lambda : Definition51ParticleSubset N) (time : ℝ≥0)
    (output : Definition51FullConfiguration d N)
    (input : Definition55FlowPreimage
      (definition51ExtendedPartialFlowMap family lambda time) output) :
    (definition512ExtendedPartialFlowPreimageEquiv family lambda time output
      input).1 = definition51RestrictConfiguration lambda input.1 :=
  rfl

@[simp]
theorem definition512ExtendedPartialFlowPreimageEquiv_symm_val
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (lambda : Definition51ParticleSubset N) (time : ℝ≥0)
    (output : Definition51FullConfiguration d N)
    (input : Definition51PartialFlowPreimage family lambda time
      (definition51RestrictConfiguration lambda output)) :
    ((definition512ExtendedPartialFlowPreimageEquiv family lambda time output
      ).symm input).1 =
      definition51MergeConfiguration lambda input.1
        (definition51RestrictComplementConfiguration lambda output) :=
  rfl

/-! ## Summability and operator transport -/

/-- Full extended-flow summability is equivalent to the ambient
Definition-5.1 partial-fiber summability for the same full density. -/
theorem definition512_extendedPartialFlowFiberSummable_iff
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (lambda : Definition51ParticleSubset N) (time : ℝ≥0)
    (density : Definition51FullConfiguration d N → ℝ) :
    Definition55FlowFiberSummable
        (definition51ExtendedPartialFlowMap family lambda time) density ↔
      Definition51AmbientPartialFlowFiberSummable family lambda time
        density := by
  constructor
  · intro fullSummable output
    let reindex := definition512ExtendedPartialFlowPreimageEquiv family
      lambda time output
    let ambientTerm := fun input : Definition51PartialFlowPreimage family
        lambda time (definition51RestrictConfiguration lambda output) =>
      density (definition51MergeConfiguration lambda input.1
        (definition51RestrictComplementConfiguration lambda output))
    have composed_eq : ambientTerm ∘ reindex =
        fun input : Definition55FlowPreimage
          (definition51ExtendedPartialFlowMap family lambda time) output =>
            density input.1 := by
      funext input
      change density
          ((reindex.symm (reindex input)).1) = density input.1
      rw [reindex.symm_apply_apply]
    apply reindex.summable_iff.mp
    rw [composed_eq]
    exact fullSummable output
  · intro ambientSummable output
    let reindex := definition512ExtendedPartialFlowPreimageEquiv family
      lambda time output
    let ambientTerm := fun input : Definition51PartialFlowPreimage family
        lambda time (definition51RestrictConfiguration lambda output) =>
      density (definition51MergeConfiguration lambda input.1
        (definition51RestrictComplementConfiguration lambda output))
    have composed_eq : ambientTerm ∘ reindex =
        fun input : Definition55FlowPreimage
          (definition51ExtendedPartialFlowMap family lambda time) output =>
            density input.1 := by
      funext input
      change density
          ((reindex.symm (reindex input)).1) = density input.1
      rw [reindex.symm_apply_apply]
    have composedSummable : Summable (ambientTerm ∘ reindex) :=
      reindex.summable_iff.mpr (ambientSummable output)
    rw [composed_eq] at composedSummable
    exact composedSummable

/-- The full extended-flow fiber sum is exactly the ambient partial-flow
operator from the second display of Definition 5.1. -/
theorem definition512_extendedPartialFlowOperator_eq_ambientPartialFlowOperator
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (lambda : Definition51ParticleSubset N) (time : ℝ≥0)
    (density : Definition51FullConfiguration d N → ℝ)
    (fullSummable : Definition55FlowFiberSummable
      (definition51ExtendedPartialFlowMap family lambda time) density) :
    definition55FlowOperator
        (definition51ExtendedPartialFlowMap family lambda time) density
        fullSummable =
      definition51AmbientPartialFlowOperator family lambda time density
        ((definition512_extendedPartialFlowFiberSummable_iff family lambda
          time density).mp fullSummable) := by
  funext output
  rw [definition55FlowOperator_eq_tsum,
    definition51AmbientPartialFlowOperator_eq_tsum]
  let reindex := definition512ExtendedPartialFlowPreimageEquiv family
    lambda time output
  let ambientTerm := fun input : Definition51PartialFlowPreimage family
      lambda time (definition51RestrictConfiguration lambda output) =>
    density (definition51MergeConfiguration lambda input.1
      (definition51RestrictComplementConfiguration lambda output))
  have composed_eq : ambientTerm ∘ reindex =
      fun input : Definition55FlowPreimage
        (definition51ExtendedPartialFlowMap family lambda time) output =>
          density input.1 := by
    funext input
    change density ((reindex.symm (reindex input)).1) = density input.1
    rw [reindex.symm_apply_apply]
  calc
    (∑' input : Definition55FlowPreimage
        (definition51ExtendedPartialFlowMap family lambda time) output,
        density input.1) = ∑' input, ambientTerm (reindex input) := by
      apply tsum_congr
      intro input
      exact congrFun composed_eq input |>.symm
    _ = ∑' input, ambientTerm input := reindex.tsum_eq ambientTerm

/-! ## Fixed complementary-coordinate slices -/

/-- Ambient partial-flow summability restricts to the selected-coordinate
fiber series at every fixed complementary configuration. -/
theorem definition512_partialSliceFlowFiberSummable_of_ambient
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (lambda : Definition51ParticleSubset N) (time : ℝ≥0)
    (density : Definition51FullConfiguration d N → ℝ)
    (ambientSummable : Definition51AmbientPartialFlowFiberSummable
      family lambda time density)
    (complement : Definition51ComplementConfiguration d lambda) :
    Definition51PartialFlowFiberSummable family lambda time
      (fun selected =>
        density (definition51MergeConfiguration lambda selected complement)) := by
  intro output
  have split_eq := (definition51SplitConfiguration lambda).apply_symm_apply
    (output, complement)
  have selected_eq : definition51RestrictConfiguration lambda
      (definition51MergeConfiguration lambda output complement) = output :=
    congrArg Prod.fst split_eq
  have complement_eq : definition51RestrictComplementConfiguration lambda
      (definition51MergeConfiguration lambda output complement) = complement :=
    congrArg Prod.snd split_eq
  have summable := ambientSummable
    (definition51MergeConfiguration lambda output complement)
  rw [selected_eq, complement_eq] at summable
  exact summable

/-- At a merged output with fixed complementary coordinates, the ambient
Definition-5.1 operator is literally the selected partial-flow operator on
the corresponding density slice. -/
theorem definition512_ambientPartialFlowOperator_merge_eq_partialFlowOperator
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (lambda : Definition51ParticleSubset N) (time : ℝ≥0)
    (density : Definition51FullConfiguration d N → ℝ)
    (ambientSummable : Definition51AmbientPartialFlowFiberSummable
      family lambda time density)
    (complement : Definition51ComplementConfiguration d lambda)
    (output : Definition51PartialConfiguration d lambda) :
    definition51AmbientPartialFlowOperator family lambda time density
        ambientSummable
        (definition51MergeConfiguration lambda output complement) =
      definition51PartialFlowOperator family lambda time
        (fun selected => density
          (definition51MergeConfiguration lambda selected complement))
        (definition512_partialSliceFlowFiberSummable_of_ambient family lambda
          time density ambientSummable complement) output := by
  rw [definition51AmbientPartialFlowOperator_eq_tsum,
    definition51PartialFlowOperator_eq_tsum]
  have split_eq := (definition51SplitConfiguration lambda).apply_symm_apply
    (output, complement)
  have selected_eq : definition51RestrictConfiguration lambda
      (definition51MergeConfiguration lambda output complement) = output :=
    congrArg Prod.fst split_eq
  have complement_eq : definition51RestrictComplementConfiguration lambda
      (definition51MergeConfiguration lambda output complement) = complement :=
    congrArg Prod.snd split_eq
  rw [selected_eq, complement_eq]

end

end Boltzmann.HardSphere
