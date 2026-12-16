module

public import Boltzmann.HardSphere.Section5TopologicalPenroseSource

/-!
# Locality of the actual original BODY and interaction events

Changing particles outside the relevant components leaves their actual
subset trajectories, full maximal pieces and composed-path truncation test
unchanged. This is pointwise, including the neutral off-support extension.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE
open Classical Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (Lambda Gamma : ℕ)

/-- The actual subset trajectory uses exactly its original physical input. -/
theorem moleculePartialTrajectory_input_congr
    (M : Definition53OneLayerCMolecule N ell)
    {first second : Definition51FullConfiguration d N}
    (same : ∀ label ∈ M.particleSet, first label = second label) :
    moleculePartialTrajectory hd positive Lambda Gamma M first =
      moleculePartialTrajectory hd positive Lambda Gamma M second := by
  have inputs : definition51RestrictConfiguration M.particleSet first =
      definition51RestrictConfiguration M.particleSet second :=
    funext fun label => same label.1 label.2
  unfold moleculePartialTrajectory
  rw [inputs]

/-- The exact BODY event is local to the molecule's physical particles. -/
theorem actualTopologicalMoleculeEvent_input_congr
    (tau : ℝ≥0) (M : Definition53OneLayerCMolecule N ell)
    {first second : Definition51FullConfiguration d N}
    (same : ∀ label ∈ M.particleSet, first label = second label) :
    actualTopologicalMoleculeEvent hd positive Lambda Gamma tau M first ↔
      actualTopologicalMoleculeEvent hd positive Lambda Gamma tau M second := by
  unfold actualTopologicalMoleculeEvent
  rw [moleculePartialTrajectory_input_congr hd positive Lambda Gamma M same]

/-- The entire composed union path is local to the two original components. -/
theorem composedUnionTrajectory_input_congr
    (molecules : Definition53DisjointMoleculePair N ell)
    {first second : Definition51FullConfiguration d N}
    (sameFirst : ∀ label ∈ molecules.first.particleSet, first label = second label)
    (sameSecond : ∀ label ∈ molecules.second.particleSet, first label = second label) :
    composedUnionTrajectory hd positive Lambda Gamma molecules first =
      composedUnionTrajectory hd positive Lambda Gamma molecules second := by
  have inputs (index : Fin 2) :
      definition51RestrictConfiguration (molecules.composedSubsets.subset index) first =
        definition51RestrictConfiguration (molecules.composedSubsets.subset index) second := by
    fin_cases index
    · exact funext fun label => sameFirst label.1 label.2
    · exact funext fun label => sameSecond label.1 label.2
  funext time particle
  let label := (Fintype.equivFin (Definition51SubsetLabel molecules.unionParticleSet)).symm particle
  change ambientComposedPartialFlowMap hd positive Lambda Gamma molecules.composedSubsets time first label.1 =
    ambientComposedPartialFlowMap hd positive Lambda Gamma molecules.composedSubsets time second label.1
  have member : label.1 ∈ molecules.first.particleSet ∪ molecules.second.particleSet := label.2
  have active : ∃ index, label.1 ∈ molecules.composedSubsets.subset index := by
    rcases Finset.mem_union.mp member with left | right
    · exact ⟨0, left⟩
    · exact ⟨1, right⟩
  obtain ⟨index, inSet⟩ := active
  rw [ambientComposedPartialFlowMap_apply_mem hd positive Lambda Gamma molecules.composedSubsets
      time first index label.1 inSet,
    ambientComposedPartialFlowMap_apply_mem hd positive Lambda Gamma molecules.composedSubsets
      time second index label.1 inSet, inputs index]

namespace Topological

/-- The existing contact/noninteraction formula with the three actual paths
exposed as arguments, solely to permit equality transport of dependent witnesses. -/
private def interactionOnPaths
    (tau : ℝ≥0) (molecules : Definition53DisjointMoleculePair N ell)
    (firstPath : RawTrajectory d molecules.first.data.incidence.lineCount)
    (secondPath : RawTrajectory d molecules.second.data.incidence.lineCount)
    (unionPath : RawTrajectory d (Fintype.card (Definition51SubsetLabel molecules.unionParticleSet)))
    (firstEdge : molecules.first.data.incidence.Edge)
    (secondEdge : molecules.second.data.incidence.Edge) : Prop :=
  ∃ first : TopologicalMoleculeWitness (epsilon := epsilon) tau molecules.first firstPath,
    ∃ second : TopologicalMoleculeWitness (epsilon := epsilon) tau molecules.second secondPath,
      let contact := fun time => time ∈ Set.Icc 0 tau ∧
        time ∈ ((first.reduction.segmentPieceEquiv
          (molecules.first.data.incidence.maximalOvSegmentOf firstEdge)).1).times ∧
        time ∈ ((second.reduction.segmentPieceEquiv
          (molecules.second.data.incidence.maximalOvSegmentOf secondEdge)).1).times ∧
        ParticlePairPrecollisionalAt epsilon unionPath time (molecules.edgeParticlePair firstEdge secondEdge)
      ¬ ((∀ time, ¬ contact time) ∨
        ∃ time, contact time ∧ rawCausalGoverningValue (epsilon := epsilon) Lambda Gamma
          unionPath time (molecules.edgeParticlePair firstEdge secondEdge) = false)

private theorem existsEdgeInteraction_iff_paths
    (tau : ℝ≥0) (molecules : Definition53DisjointMoleculePair N ell)
    (initial : Definition51FullConfiguration d N)
    (firstEdge : molecules.first.data.incidence.Edge)
    (secondEdge : molecules.second.data.incidence.Edge) :
    (∃ context : EdgeContext hd positive Lambda Gamma tau molecules initial,
      EdgeInteraction context firstEdge secondEdge) ↔
    interactionOnPaths (epsilon := epsilon) Lambda Gamma tau molecules
      (moleculePartialTrajectory hd positive Lambda Gamma molecules.first initial)
      (moleculePartialTrajectory hd positive Lambda Gamma molecules.second initial)
      (composedUnionTrajectory hd positive Lambda Gamma molecules initial) firstEdge secondEdge := by
  constructor
  · rintro ⟨context, interaction⟩
    exact ⟨context.firstReduction, context.secondReduction, interaction⟩
  · rintro ⟨first, second, interaction⟩
    exact ⟨⟨first, second⟩, interaction⟩

/-- The complete original interaction event depends only on its two
component inputs, retaining the actual pieces and the raw truncation Boolean. -/
theorem existsEdgeInteraction_input_congr
    (tau : ℝ≥0) (molecules : Definition53DisjointMoleculePair N ell)
    {first second : Definition51FullConfiguration d N}
    (sameFirst : ∀ label ∈ molecules.first.particleSet, first label = second label)
    (sameSecond : ∀ label ∈ molecules.second.particleSet, first label = second label)
    (firstEdge : molecules.first.data.incidence.Edge)
    (secondEdge : molecules.second.data.incidence.Edge) :
    (∃ context : EdgeContext hd positive Lambda Gamma tau molecules first,
      EdgeInteraction context firstEdge secondEdge) ↔
    (∃ context : EdgeContext hd positive Lambda Gamma tau molecules second,
      EdgeInteraction context firstEdge secondEdge) := by
  rw [existsEdgeInteraction_iff_paths hd positive Lambda Gamma,
    existsEdgeInteraction_iff_paths hd positive Lambda Gamma,
    moleculePartialTrajectory_input_congr hd positive Lambda Gamma molecules.first sameFirst,
    moleculePartialTrajectory_input_congr hd positive Lambda Gamma molecules.second sameSecond,
    composedUnionTrajectory_input_congr hd positive Lambda Gamma molecules sameFirst sameSecond]

/-- Expose the same three paths while retaining one specified contact time. -/
private def timedInteractionOnPaths
    (tau : ℝ≥0) (molecules : Definition53DisjointMoleculePair N ell)
    (firstPath : RawTrajectory d molecules.first.data.incidence.lineCount)
    (secondPath : RawTrajectory d molecules.second.data.incidence.lineCount)
    (unionPath : RawTrajectory d (Fintype.card (Definition51SubsetLabel molecules.unionParticleSet)))
    (firstEdge : molecules.first.data.incidence.Edge)
    (secondEdge : molecules.second.data.incidence.Edge) (query : ℝ≥0) : Prop :=
  ∃ first : TopologicalMoleculeWitness (epsilon := epsilon) tau molecules.first firstPath,
    ∃ second : TopologicalMoleculeWitness (epsilon := epsilon) tau molecules.second secondPath,
      let contact := fun time => time ∈ Set.Icc 0 tau ∧
        time ∈ ((first.reduction.segmentPieceEquiv
          (molecules.first.data.incidence.maximalOvSegmentOf firstEdge)).1).times ∧
        time ∈ ((second.reduction.segmentPieceEquiv
          (molecules.second.data.incidence.maximalOvSegmentOf secondEdge)).1).times ∧
        ParticlePairPrecollisionalAt epsilon unionPath time (molecules.edgeParticlePair firstEdge secondEdge)
      (¬ ((∀ time, ¬ contact time) ∨
        ∃ time, contact time ∧ rawCausalGoverningValue (epsilon := epsilon) Lambda Gamma
          unionPath time (molecules.edgeParticlePair firstEdge secondEdge) = false)) ∧ contact query

private theorem existsTimedEdgeInteraction_iff_paths
    (tau : ℝ≥0) (molecules : Definition53DisjointMoleculePair N ell)
    (initial : Definition51FullConfiguration d N)
    (firstEdge : molecules.first.data.incidence.Edge)
    (secondEdge : molecules.second.data.incidence.Edge) (query : ℝ≥0) :
    (∃ context : EdgeContext hd positive Lambda Gamma tau molecules initial,
      EdgeInteraction context firstEdge secondEdge ∧ EdgePrecollisionAt context firstEdge secondEdge query) ↔
    timedInteractionOnPaths (epsilon := epsilon) Lambda Gamma tau molecules
      (moleculePartialTrajectory hd positive Lambda Gamma molecules.first initial)
      (moleculePartialTrajectory hd positive Lambda Gamma molecules.second initial)
      (composedUnionTrajectory hd positive Lambda Gamma molecules initial) firstEdge secondEdge query := by
  constructor
  · rintro ⟨context, interaction, contact⟩
    exact ⟨context.firstReduction, context.secondReduction, interaction, contact⟩
  · rintro ⟨first, second, interaction, contact⟩
    exact ⟨⟨first, second⟩, interaction, contact⟩

/-- Locality preserves the specified original O clock as well as its
positive interaction; no contact is selected again after changing input. -/
theorem existsTimedEdgeInteraction_input_congr
    (tau : ℝ≥0) (molecules : Definition53DisjointMoleculePair N ell)
    {first second : Definition51FullConfiguration d N}
    (sameFirst : ∀ label ∈ molecules.first.particleSet, first label = second label)
    (sameSecond : ∀ label ∈ molecules.second.particleSet, first label = second label)
    (firstEdge : molecules.first.data.incidence.Edge)
    (secondEdge : molecules.second.data.incidence.Edge) (query : ℝ≥0) :
    (∃ context : EdgeContext hd positive Lambda Gamma tau molecules first,
      EdgeInteraction context firstEdge secondEdge ∧ EdgePrecollisionAt context firstEdge secondEdge query) ↔
    (∃ context : EdgeContext hd positive Lambda Gamma tau molecules second,
      EdgeInteraction context firstEdge secondEdge ∧ EdgePrecollisionAt context firstEdge secondEdge query) := by
  rw [existsTimedEdgeInteraction_iff_paths hd positive Lambda Gamma,
    existsTimedEdgeInteraction_iff_paths hd positive Lambda Gamma,
    moleculePartialTrajectory_input_congr hd positive Lambda Gamma molecules.first sameFirst,
    moleculePartialTrajectory_input_congr hd positive Lambda Gamma molecules.second sameSecond,
    composedUnionTrajectory_input_congr hd positive Lambda Gamma molecules sameFirst sameSecond]

/-- The original totalized noninteraction factor has the same exact locality. -/
theorem possibleOverlapNoninteractionFactor_input_congr
    (base : Definition55FullOneLayerCMolecule N ell) (tau : ℝ≥0)
    (overlap : Definition510PossibleOverlap base)
    {first second : Definition51FullConfiguration d N}
    (sameFirst : ∀ label ∈ (componentMolecule base overlap.firstEdge).particleSet,
      first label = second label)
    (sameSecond : ∀ label ∈ (componentMolecule base overlap.secondEdge).particleSet,
      first label = second label) :
    possibleOverlapNoninteractionFactor base hd positive Lambda Gamma tau overlap first =
      possibleOverlapNoninteractionFactor base hd positive Lambda Gamma tau overlap second := by
  have events := existsEdgeInteraction_input_congr hd positive Lambda Gamma tau
    (possibleOverlapMolecules base overlap) sameFirst sameSecond
    (componentEdge base overlap.firstEdge) (componentEdge base overlap.secondEdge)
  unfold possibleOverlapNoninteractionFactor PossibleOverlapInteraction
  rw [propext events]

end Topological
end
end Boltzmann.HardSphere.Section5ActualAE
