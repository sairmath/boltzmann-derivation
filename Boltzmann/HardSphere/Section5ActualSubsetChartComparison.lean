module

public import Boltzmann.HardSphere.Section5ActualMoleculeChartComparison

/-!
# Actual subset and no-cross conditions across exact physical charts

Reuse actual causal covariance for a bijection of selected coordinates.
The original union collision condition then transports with both component
coordinate maps. All frozen ambient inputs follow the selected-input AE
quantifier, and the complete closed observation interval is retained.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d K N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (Lambda Gamma : ℕ)

/-- The exact raw-index correspondence induced by selected physical labels. -/
def actualSubsetIndexEquiv {source : Definition51ParticleSubset K} {target : Definition51ParticleSubset N}
    (labels : Definition51SubsetLabel source ≃ Definition51SubsetLabel target) :
    Fin (actualSubsetParticleCount source) ≃ Fin (actualSubsetParticleCount target) :=
  (Fintype.equivFin (Definition51SubsetLabel source)).symm.trans
    (labels.trans (Fintype.equivFin (Definition51SubsetLabel target)))

/-- Independently selected actual subset trajectories agree in the exact
label chart on one selected-input set before all matching target inputs. -/
theorem ae_subsetTrajectory_chart_allInputs
    {source : Definition51ParticleSubset K} {target : Definition51ParticleSubset N}
    (labels : Definition51SubsetLabel source ≃ Definition51SubsetLabel target) :
    ∀ᵐ selected : Definition51PartialConfiguration d source ∂volume,
      ∀ other : Definition51PartialConfiguration d target,
      (∀ label, other (labels label) = selected label) →
      TrajectoryConjugate (subsetRawTrajectory hd positive Lambda Gamma source selected)
        (subsetRawTrajectory hd positive Lambda Gamma target other) (actualSubsetIndexEquiv labels) := by
  let indices := actualSubsetIndexEquiv labels
  filter_upwards [(measurePreserving_definition51SubsetConfigurationEquiv d source).quasiMeasurePreserving.ae
    (ae_actualCausalTrajectory_equiv hd positive Lambda Gamma indices.symm)] with selected comparison
  intro other phases
  have initialEq : definition51SubsetConfigurationEquiv d target other =
      fun particle => definition51SubsetConfigurationEquiv d source selected (indices.symm particle) := by
    funext particle
    have same := phases (labels.symm ((Fintype.equivFin (Definition51SubsetLabel target)).symm particle))
    simpa only [indices, actualSubsetIndexEquiv, Equiv.trans_apply, Equiv.symm_trans_apply,
      Equiv.symm_symm, Equiv.apply_symm_apply, Equiv.symm_apply_apply,
      definition51SubsetConfigurationEquiv, canonicalFiniteLabelConfigurationEquiv,
      finiteLabelConfigurationEquiv, Equiv.coe_fn_mk] using same
  intro time particle
  have same := comparison time (indices particle)
  rw [← initialEq, indices.symm_apply_apply] at same
  exact same.symm

variable (source : Definition53DisjointMoleculePair K ell) (target : Definition53DisjointMoleculePair N ell)
  (labels : Definition51SubsetLabel source.unionParticleSet ≃ Definition51SubsetLabel target.unionParticleSet)
  (firstLabels : Definition51SubsetLabel source.first.particleSet ≃ Definition51SubsetLabel target.first.particleSet)
  (secondLabels : Definition51SubsetLabel source.second.particleSet ≃ Definition51SubsetLabel target.second.particleSet)
  (firstUnion : ∀ label, labels (source.firstLabelInUnion label) = target.firstLabelInUnion (firstLabels label))
  (secondUnion : ∀ label, labels (source.secondLabelInUnion label) = target.secondLabelInUnion (secondLabels label))

include firstUnion secondUnion

/-- Original pair-UNION no-cross events correspond under the exact physical
chart, on one selected-input set before all frozen ambient inputs and widths. -/
theorem ae_pairNoCrossCollision_chart_allInputs :
    ∀ᵐ selected : Definition51PartialConfiguration d source.unionParticleSet ∂volume,
      ∀ (firstInput : Definition51FullConfiguration d K) (secondInput : Definition51FullConfiguration d N),
      definition51RestrictConfiguration source.unionParticleSet firstInput = selected →
      (∀ label, secondInput (labels label).1 = firstInput label.1) → ∀ tau : ℝ≥0,
      NoCrossCollision hd positive Lambda Gamma tau source firstInput ↔
        NoCrossCollision hd positive Lambda Gamma tau target secondInput := by
  filter_upwards [ae_subsetTrajectory_chart_allInputs hd positive Lambda Gamma labels]
    with selected comparison
  intro firstInput secondInput restriction phases tau
  have equalInputs : ∀ label, definition51RestrictConfiguration target.unionParticleSet secondInput (labels label) =
      selected label := by
    intro label
    rw [← restriction]
    exact phases label
  have paths := comparison (definition51RestrictConfiguration target.unionParticleSet secondInput) equalInputs
  rw [← restriction] at paths
  have collisions (time : ℝ≥0) (first : Definition51SubsetLabel source.first.particleSet)
      (second : Definition51SubsetLabel source.second.particleSet) :
      ParticlePairCollisionAt epsilon (unionPartialTrajectory hd positive Lambda Gamma source firstInput) time
          (distinctParticlePair (source.unionLabelEquivFin (source.firstLabelInUnion first))
            (source.unionLabelEquivFin (source.secondLabelInUnion second)) (by
              apply source.unionLabelEquivFin.injective.ne
              exact source.firstLabelInUnion_ne_secondLabelInUnion _ _)) ↔
        ParticlePairCollisionAt epsilon (unionPartialTrajectory hd positive Lambda Gamma target secondInput) time
          (distinctParticlePair (target.unionLabelEquivFin (target.firstLabelInUnion (firstLabels first)))
            (target.unionLabelEquivFin (target.secondLabelInUnion (secondLabels second))) (by
              apply target.unionLabelEquivFin.injective.ne
              exact target.firstLabelInUnion_ne_secondLabelInUnion _ _)) := by
    rw [particlePairCollisionAt_distinctParticlePair_iff, particlePairCollisionAt_distinctParticlePair_iff]
    apply exists_congr
    intro normal
    have same := paths.collisionAtPair_iff epsilon time
      (source.unionLabelEquivFin (source.firstLabelInUnion first))
      (source.unionLabelEquivFin (source.secondLabelInUnion second)) normal
    simpa only [actualSubsetIndexEquiv, Definition53DisjointMoleculePair.unionLabelEquivFin,
      Equiv.trans_apply, Equiv.symm_apply_apply, firstUnion, secondUnion, unionPartialTrajectory] using same
  constructor
  · intro noCross time window first second
    obtain ⟨left, rfl⟩ := firstLabels.surjective first
    obtain ⟨right, rfl⟩ := secondLabels.surjective second
    exact fun collision => noCross time window left right ((collisions time left right).mpr collision)
  · intro noCross time window first second
    exact fun collision => noCross time window (firstLabels first) (secondLabels second)
      ((collisions time first second).mp collision)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
