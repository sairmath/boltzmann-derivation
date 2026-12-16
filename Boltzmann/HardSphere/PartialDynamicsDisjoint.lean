module

public import Boltzmann.HardSphere.PartialDynamics

/-!
# Disjoint partial dynamics

Definition 5.1(3) composes partial dynamics on disjoint particle subsets.
This file proves the coordinate-level commutation facts behind that
composition.  It deliberately stops at flow maps: commutation of the
corresponding fiber-sum operators additionally requires a justified
interchange of the two fiber sums and is not inferred here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open scoped NNReal

noncomputable section

/-- Evolving a particle subset disjoint from `selected` does not change the
configuration restricted to `selected`. -/
theorem definition51RestrictConfiguration_extended_of_disjoint
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (selected evolved : Definition51ParticleSubset N)
    (hdisjoint : Disjoint selected evolved) (t : ℝ≥0)
    (z0 : Definition51FullConfiguration d N) :
    definition51RestrictConfiguration selected
        (definition51ExtendedPartialFlowMap family evolved t z0) =
      definition51RestrictConfiguration selected z0 := by
  funext label
  change definition51ExtendedPartialFlowMap family evolved t z0 label.1 =
    z0 label.1
  apply definition51ExtendedPartialFlowMap_apply_not_mem
  intro hevolved
  exact (Finset.disjoint_left.mp hdisjoint) label.2 hevolved

/-- The extended partial flow maps on two disjoint particle subsets commute
pointwise.  Both maps use the same time as in Definition 5.1(3). -/
theorem definition51ExtendedPartialFlowMap_commute_of_disjoint
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (first second : Definition51ParticleSubset N)
    (hdisjoint : Disjoint first second) (t : ℝ≥0)
    (z0 : Definition51FullConfiguration d N) :
    definition51ExtendedPartialFlowMap family first t
        (definition51ExtendedPartialFlowMap family second t z0) =
      definition51ExtendedPartialFlowMap family second t
        (definition51ExtendedPartialFlowMap family first t z0) := by
  funext label
  classical
  by_cases hfirst : label ∈ first
  · have hnotSecond : label ∉ second := by
      intro hsecond
      exact (Finset.disjoint_left.mp hdisjoint) hfirst hsecond
    rw [definition51ExtendedPartialFlowMap_apply_mem
      family first t
        (definition51ExtendedPartialFlowMap family second t z0)
          label hfirst]
    rw [definition51RestrictConfiguration_extended_of_disjoint
      family first second hdisjoint t z0]
    rw [definition51ExtendedPartialFlowMap_apply_not_mem
      family second t
        (definition51ExtendedPartialFlowMap family first t z0)
          label hnotSecond]
    rw [definition51ExtendedPartialFlowMap_apply_mem
      family first t z0 label hfirst]
  · by_cases hsecond : label ∈ second
    · rw [definition51ExtendedPartialFlowMap_apply_not_mem
        family first t
          (definition51ExtendedPartialFlowMap family second t z0)
            label hfirst]
      rw [definition51ExtendedPartialFlowMap_apply_mem
        family second t z0 label hsecond]
      rw [definition51ExtendedPartialFlowMap_apply_mem
        family second t
          (definition51ExtendedPartialFlowMap family first t z0)
            label hsecond]
      rw [definition51RestrictConfiguration_extended_of_disjoint
        family second first hdisjoint.symm t z0]
    · rw [definition51ExtendedPartialFlowMap_apply_not_mem
        family first t
          (definition51ExtendedPartialFlowMap family second t z0)
            label hfirst]
      rw [definition51ExtendedPartialFlowMap_apply_not_mem
        family second t z0 label hsecond]
      rw [definition51ExtendedPartialFlowMap_apply_not_mem
        family second t
          (definition51ExtendedPartialFlowMap family first t z0)
            label hsecond]
      rw [definition51ExtendedPartialFlowMap_apply_not_mem
        family first t z0 label hfirst]

/-- Function-level form of disjoint partial-flow commutation. -/
theorem definition51ExtendedPartialFlowMap_comp_of_disjoint
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (first second : Definition51ParticleSubset N)
    (hdisjoint : Disjoint first second) (t : ℝ≥0) :
    (definition51ExtendedPartialFlowMap family first t) ∘
        (definition51ExtendedPartialFlowMap family second t) =
      (definition51ExtendedPartialFlowMap family second t) ∘
        (definition51ExtendedPartialFlowMap family first t) := by
  funext z0
  exact definition51ExtendedPartialFlowMap_commute_of_disjoint
    family first second hdisjoint t z0

namespace Definition51DisjointParticleSubsets

/-- Any two distinct blocks in a Definition-5.1(3) disjoint family have
commuting ambient partial flow maps. -/
theorem extendedPartialFlowMap_commute
    {d N k : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (subsets : Definition51DisjointParticleSubsets N k)
    (first second : Fin k) (hne : first ≠ second) (t : ℝ≥0)
    (z0 : Definition51FullConfiguration d N) :
    definition51ExtendedPartialFlowMap family (subsets.subset first) t
        (definition51ExtendedPartialFlowMap family
          (subsets.subset second) t z0) =
      definition51ExtendedPartialFlowMap family (subsets.subset second) t
        (definition51ExtendedPartialFlowMap family
          (subsets.subset first) t z0) :=
  definition51ExtendedPartialFlowMap_commute_of_disjoint family
    (subsets.subset first) (subsets.subset second)
      (subsets.pairwise_disjoint first second hne) t z0

/-- Function-level version for two distinct blocks of a supplied disjoint
family. -/
theorem extendedPartialFlowMap_comp
    {d N k : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (subsets : Definition51DisjointParticleSubsets N k)
    (first second : Fin k) (hne : first ≠ second) (t : ℝ≥0) :
    (definition51ExtendedPartialFlowMap family (subsets.subset first) t) ∘
        (definition51ExtendedPartialFlowMap family
          (subsets.subset second) t) =
      (definition51ExtendedPartialFlowMap family (subsets.subset second) t) ∘
        (definition51ExtendedPartialFlowMap family
          (subsets.subset first) t) :=
  definition51ExtendedPartialFlowMap_comp_of_disjoint family
    (subsets.subset first) (subsets.subset second)
      (subsets.pairwise_disjoint first second hne) t

end Definition51DisjointParticleSubsets

end

end Boltzmann.HardSphere
