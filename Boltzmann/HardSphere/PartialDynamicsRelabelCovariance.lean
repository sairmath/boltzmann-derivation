module

public import Boltzmann.HardSphere.PartialDynamics

/-!
# Relabel covariance of a partial-dynamics realization

A permutation of the ambient particle labels carries each particle
subset onto its image and each partial configuration along with it.  The
relabel-covariance interface states that the realization's selected
partial trajectories commute with this action: evolving the relabeled
initial data on the image subset is the relabeling of the evolved data.

Neither the evolution-rule family nor the realization structure carries
any intrinsic relation between different subsets, so this covariance is
a genuine named premise on the chosen realization.  It is the common
root of the flow-map conjugacy and of the permuted ambient coherence of
the canonical carrier boundaries; no inhabitant is asserted here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open scoped NNReal

noncomputable section

variable {d N : ℕ}

/-- A label permutation carries the subset labels of a particle subset
onto the subset labels of its image. -/
def definition51SubsetLabelRelabelEquiv
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (lambda : Definition51ParticleSubset N) :
    Definition51SubsetLabel lambda ≃
      Definition51SubsetLabel (lambda.image sigma) :=
  Equiv.subtypeEquiv sigma (fun label => by
    constructor
    · intro hmem
      exact Finset.mem_image_of_mem sigma hmem
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨current, hcurrent, hvalue⟩
      rwa [← sigma.injective hvalue])

/-- Relabel a partial configuration along a label permutation:
precomposition with the inverse subset-label correspondence. -/
def definition51RelabelPartialConfiguration
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    {lambda : Definition51ParticleSubset N}
    (z : Definition51PartialConfiguration d lambda) :
    Definition51PartialConfiguration d (lambda.image sigma) :=
  fun label => z ((definition51SubsetLabelRelabelEquiv sigma lambda).symm
    label)

@[simp]
theorem definition51RelabelPartialConfiguration_apply
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    {lambda : Definition51ParticleSubset N}
    (z : Definition51PartialConfiguration d lambda)
    (label : Definition51SubsetLabel (lambda.image sigma)) :
    definition51RelabelPartialConfiguration sigma z label =
      z ((definition51SubsetLabelRelabelEquiv sigma lambda).symm label) :=
  rfl

/-- Relabel covariance of a partial-dynamics realization: the selected
partial trajectories commute with every ambient label permutation.  This
is a named premise on the chosen realization; nothing in the rule family
or the realization interface implies it. -/
def Definition51PartialDynamicsRelabelCovariance
    {epsilon : ℝ} {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule) :
    Prop :=
  ∀ (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (lambda : Definition51ParticleSubset N)
    (z0 : Definition51PartialConfiguration d lambda) (t : ℝ≥0),
    definition51PartialTrajectory family (lambda.image sigma)
        (definition51RelabelPartialConfiguration sigma z0) t =
      definition51RelabelPartialConfiguration sigma
        (definition51PartialTrajectory family lambda z0 t)

/-- Under relabel covariance, the partial flow maps are conjugated by the
relabeling of partial configurations. -/
theorem definition51PartialFlowMap_relabel
    {epsilon : ℝ} {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {family : Definition51PartialDynamicsRealization d N epsilon rule}
    (hcovariant : Definition51PartialDynamicsRelabelCovariance family)
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (lambda : Definition51ParticleSubset N) (t : ℝ≥0)
    (z0 : Definition51PartialConfiguration d lambda) :
    definition51PartialFlowMap family (lambda.image sigma) t
        (definition51RelabelPartialConfiguration sigma z0) =
      definition51RelabelPartialConfiguration sigma
        (definition51PartialFlowMap family lambda t z0) :=
  hcovariant sigma lambda z0 t

end

end Boltzmann.HardSphere
