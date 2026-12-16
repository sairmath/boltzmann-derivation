module

public import Boltzmann.HardSphere.Section5ActualAETopologicalEvent
public import Boltzmann.HardSphere.Section5ActualAEInteractions

/-!
# The actual component product in Lemma 5.6

The original pair-union no-collision conditions imply equality of the
actual full flow and the actual disjoint component product on the whole
closed observation interval. The existing causal subsystem theorem supplies
the dynamics; this file identifies its native charts with the actual paper
pair events and the full physical product. One initial conull set precedes
all families, horizons, and queries. No total certificate family is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (Lambda Gamma : ℕ)

/-- The selected causal Alexander full flow in the original physical labels,
including its stationary exceptional extension. -/
def actualFullFlowMap (query : ℝ≥0) (initial : Definition51FullConfiguration d N) :
    Definition51FullConfiguration d N :=
  (definition51FullConfigurationEquiv d N).symm
    ((alexanderModifiedDynamicsRegularRealization hd positive
      (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).flowMap query
      (definition51FullConfigurationEquiv d N initial))

/-- The physical pair-union condition, with both orientations quantified.
This uses the actual UNION trajectory, not the independent product. -/
def componentPairNoCross {ell k : ℕ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    (family : Definition55IndexedComponentFamily (k := k) IsComponent ambient)
    (tau : ℝ≥0) (initial : Definition51FullConfiguration d N) : Prop :=
  ∀ (first second : Definition55ComponentLabel k) (different : first ≠ second),
    NoCrossCollision hd positive Lambda Gamma tau (family.pair first second different) initial

/-- Lemma 5.6's component support using the actual Definition 5.3 body
events and the same physical pair-union noninteraction conditions. -/
def componentConditions {ell k : ℕ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    (family : Definition55IndexedComponentFamily (k := k) IsComponent ambient)
    (tau : ℝ≥0) (initial : Definition51FullConfiguration d N) : Prop :=
  (∀ index : Definition55ComponentLabel k,
    actualTopologicalMoleculeEvent hd positive Lambda Gamma tau (family.component index) initial) ∧
  componentPairNoCross hd positive Lambda Gamma family tau initial

/-- The SAME actual full flow factors into the actual partial product on
one initial conull set, before all families and the entire closed interval.
Only the original pair-union no-collision condition is required here. -/
theorem ae_actualFullFlow_eq_componentProduct :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (ell k : ℕ) (IsComponent : Definition55ComponentRealizationPredicate N ell)
        (ambient : Definition55FullOneLayerCMolecule N ell)
        (family : Definition55IndexedComponentFamily (k := k) IsComponent ambient)
        (tau : ℝ≥0),
        componentPairNoCross hd positive Lambda Gamma family tau initial →
        ∀ query : ℝ≥0, query ≤ tau →
          actualFullFlowMap hd positive Lambda Gamma query initial =
            ambientComposedPartialFlowMap hd positive Lambda Gamma family.particleSubsets query initial := by
  filter_upwards [section5Causal_ae_component_prefixEquivalent_of_pairNoCross
    (N := N) hd positive .particleLineCount Lambda Gamma] with initial comparison
  intro ell k IsComponent ambient family tau noCross
  have nativeNoCross : ∀ (first second : Fin k) (_different : first ≠ second)
      (time : ℝ≥0), time ∈ Set.Icc 0 tau →
      ∀ (left right : Fin (Fintype.card (Definition51SubsetLabel
        ((family.componentAtFin first).particleSet ∪ (family.componentAtFin second).particleSet))))
        (normal : Velocity d),
        ((Fintype.equivFin (Definition51SubsetLabel
          ((family.componentAtFin first).particleSet ∪ (family.componentAtFin second).particleSet))).symm left).1
            ∈ (family.componentAtFin first).particleSet →
        ((Fintype.equivFin (Definition51SubsetLabel
          ((family.componentAtFin first).particleSet ∪ (family.componentAtFin second).particleSet))).symm right).1
            ∈ (family.componentAtFin second).particleSet →
        ¬ CollisionAtPair epsilon
          (subsetRawTrajectory hd positive Lambda Gamma
            ((family.componentAtFin first).particleSet ∪ (family.componentAtFin second).particleSet)
            (definition51RestrictConfiguration _ initial)) time left right normal := by
    intro first second different time inWindow left right normal leftMember rightMember collision
    let firstLabel := (definition46ParticleLabelEquivFin k).symm first
    let secondLabel := (definition46ParticleLabelEquivFin k).symm second
    have labelsDifferent : firstLabel ≠ secondLabel :=
      (definition46ParticleLabelEquivFin k).symm.injective.ne different
    let pair := family.pair firstLabel secondLabel labelsDifferent
    let leftLabel : Definition51SubsetLabel pair.first.particleSet :=
      ⟨((Fintype.equivFin (Definition51SubsetLabel pair.unionParticleSet)).symm left).1, leftMember⟩
    let rightLabel : Definition51SubsetLabel pair.second.particleSet :=
      ⟨((Fintype.equivFin (Definition51SubsetLabel pair.unionParticleSet)).symm right).1, rightMember⟩
    have leftRead : pair.unionLabelEquivFin (pair.firstLabelInUnion leftLabel) = left := by
      change (Fintype.equivFin (Definition51SubsetLabel pair.unionParticleSet))
        ((Fintype.equivFin (Definition51SubsetLabel pair.unionParticleSet)).symm left) = left
      exact Equiv.apply_symm_apply _ _
    have rightRead : pair.unionLabelEquivFin (pair.secondLabelInUnion rightLabel) = right := by
      change (Fintype.equivFin (Definition51SubsetLabel pair.unionParticleSet))
        ((Fintype.equivFin (Definition51SubsetLabel pair.unionParticleSet)).symm right) = right
      exact Equiv.apply_symm_apply _ _
    apply noCross firstLabel secondLabel labelsDifferent time inWindow leftLabel rightLabel
    rw [particlePairCollisionAt_distinctParticlePair_iff]
    refine ⟨normal, ?_⟩
    change CollisionAtPair epsilon (unionPartialTrajectory hd positive Lambda Gamma pair initial)
      time (pair.unionLabelEquivFin (pair.firstLabelInUnion leftLabel))
        (pair.unionLabelEquivFin (pair.secondLabelInUnion rightLabel)) normal
    rw [leftRead, rightRead]
    exact collision
  have prefixes := comparison tau ell k IsComponent ambient family nativeNoCross
  intro query bounded
  funext label
  have covered : label ∈ Finset.univ.biUnion family.particleSubsets.subset := by
    rw [family.particleSubsets_cover]
    exact Finset.mem_univ _
  obtain ⟨index, _, member⟩ := Finset.mem_biUnion.mp covered
  rw [ambientComposedPartialFlowMap_apply_mem hd positive Lambda Gamma
    family.particleSubsets query initial index label member]
  let particle := (Fintype.equivFin (Definition51SubsetLabel
    (family.componentAtFin index).particleSet)) ⟨label, member⟩
  have read := congrFun ((trajectoryPrefixEquivalent_iff.mp (prefixes index)) query bounded) particle
  change (alexanderModifiedDynamicsRegularRealization hd positive
    (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).trajectory
      (definition51FullConfigurationEquiv d N initial) query (definition46ParticleLabelEquivFin N label) =
    subsetRawTrajectory hd positive Lambda Gamma (family.componentAtFin index).particleSet
      (definition51RestrictConfiguration _ initial) query particle
  simpa only [particle, Equiv.symm_apply_apply, subsetRawTrajectory, subsetRealization] using read.symm

end
end Boltzmann.HardSphere.Section5ActualAE
