module

public import Boltzmann.HardSphere.InteractionIndicators
public import Boltzmann.Molecule.Cutting.ToyTrajectoryAppendAdmissible
public import Boltzmann.Molecule.AssociatedReductionIsoTransport

/-!
# Full-axis admissibility of the actual composed partial trajectory

The two selected partial-dynamics certificates supply their individual
admissibility. Disjoint actual velocity-event times and discreteness of
their union then give admissibility of the actual canonical composition.
The proof reuses the native append collision lifts and constructs the exact
finite-coordinate equivalence to the original union particle carrier.
The two joint time-set conditions remain explicit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-- Full-axis admissibility of the native append, using the existing
ordered collision lifts and the supplied discrete union of actual events. -/
private theorem composedAppend_admissible
    {d leftCount rightCount : ℕ} {epsilon : ℝ}
    (left : RawTrajectory d leftCount) (right : RawTrajectory d rightCount)
    (hleft : AdmissibleTrajectory epsilon left)
    (hright : AdmissibleTrajectory epsilon right)
    (hdisjoint : Disjoint (velocityDiscontinuityTimes left)
      (velocityDiscontinuityTimes right))
    (hdiscrete : IsDiscrete
      (velocityDiscontinuityTimes left ∪ velocityDiscontinuityTimes right)) :
    AdmissibleTrajectory epsilon (toyAppendTrajectory left right) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro particle
    refine Fin.addCases (fun i => ?_) (fun i => ?_) particle
    · simpa only [PiecewiseAffineParticle, ParticleFreeFlightOn,
        toyAppendTrajectory_position_castAdd, toyAppendTrajectory_velocity_castAdd] using
        hleft.piecewiseAffine i
    · simpa only [PiecewiseAffineParticle, ParticleFreeFlightOn,
        toyAppendTrajectory_position_natAdd, toyAppendTrajectory_velocity_natAdd] using
        hright.piecewiseAffine i
  · intro particle
    refine Fin.addCases (fun i => ?_) (fun i => ?_) particle
    · simpa only [toyAppendTrajectory_position_castAdd] using hleft.positionContinuous i
    · simpa only [toyAppendTrajectory_position_natAdd] using hright.positionContinuous i
  · intro particle time
    refine Fin.addCases (fun i => ?_) (fun i => ?_) particle
    · simpa only [VelocityLeftContinuousAt, toyAppendTrajectory_velocity_castAdd] using
        hleft.velocityLeftContinuous i time
    · simpa only [VelocityLeftContinuousAt, toyAppendTrajectory_velocity_natAdd] using
        hright.velocityLeftContinuous i time
  · rw [toyAppendTrajectory_discontinuityTimes]
    exact hdiscrete
  · intro time hevent
    rw [toyAppendTrajectory_discontinuityTimes] at hevent
    rcases hevent with hleftEvent | hrightEvent
    · obtain ⟨first, second, normal, hcollision⟩ := hleft.collisionLaw hleftEvent
      refine ⟨Fin.castAdd rightCount first, Fin.castAdd rightCount second, normal,
        toyAppendTrajectory_collision_castAdd left right hcollision ?_⟩
      intro particle
      by_contra hnot
      exact Set.disjoint_left.mp hdisjoint hleftEvent ⟨particle, hnot⟩
    · obtain ⟨first, second, normal, hcollision⟩ := hright.collisionLaw hrightEvent
      refine ⟨Fin.natAdd leftCount first, Fin.natAdd leftCount second, normal,
        toyAppendTrajectory_collision_natAdd left right hcollision ?_⟩
      intro particle
      by_contra hnot
      exact Set.disjoint_left.mp hdisjoint ⟨particle, hnot⟩ hrightEvent

private def composedLabelSumEquiv {N ell : ℕ}
    (molecules : Definition53DisjointMoleculePair N ell) :
    (Definition51SubsetLabel molecules.first.particleSet ⊕
      Definition51SubsetLabel molecules.second.particleSet) ≃
        Definition51SubsetLabel molecules.unionParticleSet :=
  Equiv.Finset.union molecules.first.particleSet molecules.second.particleSet
    molecules.particleSets_disjoint

private def composedParticleEquiv {N ell : ℕ}
    (molecules : Definition53DisjointMoleculePair N ell) :
    Fin (Fintype.card (Definition51SubsetLabel molecules.first.particleSet) +
      Fintype.card (Definition51SubsetLabel molecules.second.particleSet)) ≃
        Fin (Fintype.card (Definition51SubsetLabel molecules.unionParticleSet)) :=
  finSumFinEquiv.symm.trans
    ((Equiv.sumCongr
      (Fintype.equivFin (Definition51SubsetLabel molecules.first.particleSet)).symm
      (Fintype.equivFin (Definition51SubsetLabel molecules.second.particleSet)).symm).trans
        ((composedLabelSumEquiv molecules).trans molecules.unionLabelEquivFin))

private theorem composedTrajectory_firstLabel
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (molecules : Definition53DisjointMoleculePair N ell)
    (z0 : Definition51FullConfiguration d N) (time : ℝ≥0)
    (label : Definition51SubsetLabel molecules.first.particleSet) :
    definition53ComposedUnionTrajectory truncated molecules z0 time
        (molecules.unionLabelEquivFin (molecules.firstLabelInUnion label)) =
      (definition51PartialDynamicsCertificate truncated.partialDynamics
        molecules.first.particleSet
        (definition51RestrictConfiguration molecules.first.particleSet z0)).trajectory
          time ((Fintype.equivFin _) label) := by
  have hflow := definition51AmbientComposedPartialFlowMap_apply_mem
    truncated.partialDynamics molecules.composedSubsets time z0 (0 : Fin 2)
    label.1 (by
      simpa only [Definition53DisjointMoleculePair.composedSubsets_zero] using label.2)
  change definition51AmbientComposedPartialFlowMap truncated.partialDynamics
      molecules.composedSubsets time z0 label.1 =
    (definition51PartialDynamicsCertificate truncated.partialDynamics
      molecules.first.particleSet
      (definition51RestrictConfiguration molecules.first.particleSet z0)).trajectory
        time ((Fintype.equivFin _) label) at hflow
  simpa only [definition53ComposedUnionTrajectory,
    Definition53DisjointMoleculePair.unionLabelEquivFin,
    definition51SubsetConfigurationEquiv, canonicalFiniteLabelConfigurationEquiv,
    finiteLabelConfigurationEquiv, Equiv.symm_apply_apply,
    definition51RestrictConfiguration,
    Definition53DisjointMoleculePair.firstLabelInUnion, Equiv.coe_fn_mk] using hflow

private theorem composedTrajectory_secondLabel
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (molecules : Definition53DisjointMoleculePair N ell)
    (z0 : Definition51FullConfiguration d N) (time : ℝ≥0)
    (label : Definition51SubsetLabel molecules.second.particleSet) :
    definition53ComposedUnionTrajectory truncated molecules z0 time
        (molecules.unionLabelEquivFin (molecules.secondLabelInUnion label)) =
      (definition51PartialDynamicsCertificate truncated.partialDynamics
        molecules.second.particleSet
        (definition51RestrictConfiguration molecules.second.particleSet z0)).trajectory
          time ((Fintype.equivFin _) label) := by
  have hflow := definition51AmbientComposedPartialFlowMap_apply_mem
    truncated.partialDynamics molecules.composedSubsets time z0 (1 : Fin 2)
    label.1 (by
      simpa only [Definition53DisjointMoleculePair.composedSubsets_one] using label.2)
  change definition51AmbientComposedPartialFlowMap truncated.partialDynamics
      molecules.composedSubsets time z0 label.1 =
    (definition51PartialDynamicsCertificate truncated.partialDynamics
      molecules.second.particleSet
      (definition51RestrictConfiguration molecules.second.particleSet z0)).trajectory
        time ((Fintype.equivFin _) label) at hflow
  simpa only [definition53ComposedUnionTrajectory,
    Definition53DisjointMoleculePair.unionLabelEquivFin,
    definition51SubsetConfigurationEquiv, canonicalFiniteLabelConfigurationEquiv,
    finiteLabelConfigurationEquiv, Equiv.symm_apply_apply,
    definition51RestrictConfiguration,
    Definition53DisjointMoleculePair.secondLabelInUnion, Equiv.coe_fn_mk] using hflow

private theorem composedAppend_conjugate
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (molecules : Definition53DisjointMoleculePair N ell)
    (z0 : Definition51FullConfiguration d N) :
    TrajectoryConjugate
      (toyAppendTrajectory
        (definition51PartialDynamicsCertificate truncated.partialDynamics
          molecules.first.particleSet
          (definition51RestrictConfiguration molecules.first.particleSet z0)).trajectory
        (definition51PartialDynamicsCertificate truncated.partialDynamics
          molecules.second.particleSet
          (definition51RestrictConfiguration molecules.second.particleSet z0)).trajectory)
      (definition53ComposedUnionTrajectory truncated molecules z0)
      (composedParticleEquiv molecules) := by
  intro time index
  refine Fin.addCases (fun particle => ?_) (fun particle => ?_) index
  · have indexMap : composedParticleEquiv molecules (Fin.castAdd _ particle) =
        molecules.unionLabelEquivFin
          (molecules.firstLabelInUnion ((Fintype.equivFin _).symm particle)) := by
      simp only [composedParticleEquiv, Equiv.trans_apply,
        finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
        composedLabelSumEquiv,
        Definition53DisjointMoleculePair.firstLabelInUnion]
      apply congrArg molecules.unionLabelEquivFin
      apply Subtype.ext
      exact congrArg Subtype.val (Equiv.Finset.union_inl
        molecules.particleSets_disjoint ((Fintype.equivFin _).symm particle))
    rw [toyAppendTrajectory_castAdd, indexMap]
    simpa only [Equiv.apply_symm_apply] using
      (composedTrajectory_firstLabel truncated molecules z0 time
        ((Fintype.equivFin _).symm particle)).symm
  · have indexMap : composedParticleEquiv molecules (Fin.natAdd _ particle) =
        molecules.unionLabelEquivFin
          (molecules.secondLabelInUnion ((Fintype.equivFin _).symm particle)) := by
      simp only [composedParticleEquiv, Equiv.trans_apply,
        finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
        composedLabelSumEquiv,
        Definition53DisjointMoleculePair.secondLabelInUnion]
      apply congrArg molecules.unionLabelEquivFin
      apply Subtype.ext
      exact congrArg Subtype.val (Equiv.Finset.union_inr
        molecules.particleSets_disjoint ((Fintype.equivFin _).symm particle))
    rw [toyAppendTrajectory_natAdd, indexMap]
    simpa only [Equiv.apply_symm_apply] using
      (composedTrajectory_secondLabel truncated molecules z0 time
        ((Fintype.equivFin _).symm particle)).symm

/-- The actual canonical two-block composition is admissible on the entire
nonnegative time axis when its selected block trajectories have disjoint
velocity-event time sets and a discrete union of those sets. -/
theorem definition53ComposedUnionTrajectory_admissible_of_disjoint_discontinuities
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (molecules : Definition53DisjointMoleculePair N ell)
    (z0 : Definition51FullConfiguration d N) :
    let first := definition51PartialDynamicsCertificate
      truncated.partialDynamics molecules.first.particleSet
      (definition51RestrictConfiguration molecules.first.particleSet z0)
    let second := definition51PartialDynamicsCertificate
      truncated.partialDynamics molecules.second.particleSet
      (definition51RestrictConfiguration molecules.second.particleSet z0)
    Disjoint (velocityDiscontinuityTimes first.trajectory)
      (velocityDiscontinuityTimes second.trajectory) →
    IsDiscrete (velocityDiscontinuityTimes first.trajectory ∪
      velocityDiscontinuityTimes second.trajectory) →
    AdmissibleTrajectory epsilon
      (definition53ComposedUnionTrajectory truncated molecules z0) := by
  dsimp only
  intro hdisjoint hdiscrete
  apply (composedAppend_conjugate truncated molecules z0).admissibleTrajectory_map
  exact composedAppend_admissible _ _
    (definition51PartialDynamicsCertificate truncated.partialDynamics
      molecules.first.particleSet
      (definition51RestrictConfiguration molecules.first.particleSet z0)).admissible
    (definition51PartialDynamicsCertificate truncated.partialDynamics
      molecules.second.particleSet
      (definition51RestrictConfiguration molecules.second.particleSet z0)).admissible
    hdisjoint hdiscrete

end

end Boltzmann.HardSphere
