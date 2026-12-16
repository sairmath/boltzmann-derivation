module

public import Boltzmann.Molecule.Section5LayerCutActualPast
public import Boltzmann.Molecule.Section5AssociatedReductionReplay

/-!
# Genuine interior-layer collisions satisfy the actual cut gate

Source: Definitions 3.8(4), 3.17 and the supported layer composition
(5.92)--(5.94), arXiv:2408.07818v3, pp.28, 30, 58--59. The real event
clock, actual collision correspondence and reduction-induced physical
line chart identify a genuine chronological collision with a CURRENT
layer atom when its time is strictly inside that layer. Both particles
then lie on actual cut lines. Their constructed non-diagonal cut pair
embeds to the very same physical event pair and satisfies the existing
cut prescribed gate on the actual strict past.

Both time inequalities here are strict. Unlike strict-past decomposition,
event-at-query identification cannot include the upper boundary, since
Definition 3.8 permits either adjacent layer there. This result does not
identify a selected local trajectory or prove full flow composition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.Section5LayerCutGoverning
open Boltzmann.HardSphere
open scoped NNReal
noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (layer : AtomLayer data.layers.bounds)

/-- The original layer-time certificate puts an actual event at an
interior query in the current layer; neither neighboring layer qualifies. -/
theorem atom_layer_eq_of_eventTime_mem_interior
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (r : AssociatedTopologicalReduction data epsilon gamma tau) (query : ℝ≥0)
    (afterLower : (((layer.1 - data.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau) < query)
    (beforeUpper : query < (((layer.1 - data.layers.bounds.ellLo + 1 : ℕ) : ℝ≥0) * tau))
    (atom : data.incidence.Atom) (atQuery : r.events.eventTime atom = query) :
    data.layers.atomLayer atom = layer := by
  rcases lt_trichotomy (data.layers.atomLayer atom).1 layer.1 with lower | same | upper
  · have before := eventTime_lt_query_of_lower_layer data layer r query afterLower lower
    rw [atQuery] at before
    exact (lt_irrefl query before).elim
  · exact Subtype.ext same
  · have after := query_le_eventTime_of_upper_layer data layer r
        (((layer.1 - data.layers.bounds.ellLo + 1 : ℕ) : ℝ≥0) * tau) le_rfl upper
    rw [atQuery] at after
    exact (not_lt_of_ge after beforeUpper).elim

/-- Every ambient physical pair intersecting a genuine current-layer
atom has an actual non-diagonal cut-particle preimage, with exact pair
equality and the original local incidence witness. -/
theorem exists_particlePair_preimage_of_intersects
    (localLabels : NormalizedLineLabeling (data.layerCutMoleculeData wellFormed layer).incidence)
    (ambientLabels : NormalizedLineLabeling data.incidence)
    (pair : DistinctParticlePair data.incidence.lineCount)
    (atom : data.incidence.AtomIn (data.layers.atomsAt layer))
    (intersects : NormalizedParticlePairIntersectsAtAtom data ambientLabels pair atom.1) :
    ∃ localPair : DistinctParticlePair
        (data.layerCutMoleculeData wellFormed layer).incidence.lineCount,
      particlePair data wellFormed layer localLabels ambientLabels localPair = pair ∧
      NormalizedParticlePairIntersectsAtAtom (data.layerCutMoleculeData wellFormed layer)
        localLabels localPair (data.layerCutAtomEquivIdentity layer atom) := by
  obtain ⟨first, second, pairEq, firstOn, secondOn⟩ := intersects
  have atomLayer := (data.layers.mem_atomsAt layer atom.1).mp atom.2
  have firstOccurs : first ∈ data.layers.linesOccurringAt layer := by
    apply (data.layers.mem_linesOccurringAt layer first).mpr
    rw [← atomLayer]
    exact wellFormed.layerWellFormed.atomsWithinLifespans firstOn
  have secondOccurs : second ∈ data.layers.linesOccurringAt layer := by
    apply (data.layers.mem_linesOccurringAt layer second).mpr
    rw [← atomLayer]
    exact wellFormed.layerWellFormed.atomsWithinLifespans secondOn
  let firstRetained : data.ExactLayerLine layer := ⟨first, firstOccurs⟩
  let secondRetained : data.ExactLayerLine layer := ⟨second, secondOccurs⟩
  have ambientDifferent : ambientLabels first ≠ ambientLabels second := by
    intro same
    apply pair.2
    rw [pairEq, same]
    exact Sym2.mk_isDiag_iff.mpr rfl
  have localDifferent :
      localLabels (data.layerCutLineEquivIdentity layer firstRetained) ≠
        localLabels (data.layerCutLineEquivIdentity layer secondRetained) := by
    intro same
    have mapped := congrArg
      (particleEmbedding data wellFormed layer localLabels ambientLabels) same
    rw [particleEmbedding_apply_line, particleEmbedding_apply_line] at mapped
    exact ambientDifferent mapped
  let localPair := distinctParticlePair
    (localLabels (data.layerCutLineEquivIdentity layer firstRetained))
    (localLabels (data.layerCutLineEquivIdentity layer secondRetained)) localDifferent
  have imageEq : particlePair data wellFormed layer localLabels ambientLabels localPair = pair := by
    apply Subtype.ext
    change Sym2.map _ (Sym2.mk _ _) = pair.1
    rw [Sym2.map_mk, particleEmbedding_apply_line, particleEmbedding_apply_line]
    exact pairEq.symm
  refine ⟨localPair, imageEq, ?_⟩
  apply (normalizedPairIntersectsAtAtom_iff data wellFormed layer
    localLabels ambientLabels localPair atom).mpr
  rw [imageEq]
  exact ⟨first, second, pairEq, firstOn, secondOn⟩

/-- A real chronological collision inside this layer lifts to a genuine
cut prescribed gate on the actual represented strict past. The ambient
pair is the original physical event pair, and its chart is the reduction's
derived physical owner chart, not an independent labeling assumption. -/
theorem actual_strict_collision_has_cut_gate
    {d : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d data.incidence.lineCount} {tau : ℝ≥0}
    (r : AssociatedTopologicalReduction data epsilon gamma tau)
    (regular : RegularTrajectoryOn epsilon gamma (associatedTransportTime data tau))
    (index : Fin regular.strictPastCollisionCount)
    (afterLower : (((layer.1 - data.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau) <
      regular.strictPastCollisionTime index)
    (beforeUpper : regular.strictPastCollisionTime index <
      (((layer.1 - data.layers.bounds.ellLo + 1 : ℕ) : ℝ≥0) * tau))
    (localLabels : NormalizedLineLabeling (data.layerCutMoleculeData wellFormed layer).incidence) :
    ∃ localPair : DistinctParticlePair
        (data.layerCutMoleculeData wellFormed layer).incidence.lineCount,
      particlePair data wellFormed layer localLabels r.lineParticleEquiv localPair =
        distinctParticlePair (regular.strictPastCollisionOrderedPair index).1.1
          (regular.strictPastCollisionOrderedPair index).1.2
          (regular.strictPastCollisionOrderedPair index).2 ∧
      MoleculePrescribedGate (data.layerCutMoleculeData wellFormed layer) localLabels
        (localCompletedBefore data wellFormed layer r (regular.strictPastCollisionTime index))
        localPair := by
  let atom := r.section5StrictReplayAtom regular index
  have current : data.layers.atomLayer atom.1 = layer :=
    atom_layer_eq_of_eventTime_mem_interior data layer r
      (regular.strictPastCollisionTime index) afterLower beforeUpper atom.1
      (r.section5StrictReplayAtom_time regular index)
  let retained : data.incidence.AtomIn (data.layers.atomsAt layer) :=
    ⟨atom.1, (data.layers.mem_atomsAt layer atom.1).mpr current⟩
  obtain ⟨localPair, pairEq, localAt⟩ :=
    exists_particlePair_preimage_of_intersects data wellFormed layer localLabels
      r.lineParticleEquiv _ retained (r.section5StrictReplayAtom_intersects regular index)
  refine ⟨localPair, pairEq, data.layerCutAtomEquivIdentity layer retained, ?_, localAt⟩
  apply (enabledNextCollisionAtom_completedBefore_naming_iff data wellFormed layer r
    (regular.strictPastCollisionTime index) afterLower beforeUpper.le retained).mpr
  exact r.section5StrictReplayAtom_enabled regular index

end
end Boltzmann.Molecule.MoleculeData.Section5LayerCutGoverning
