module

public import Boltzmann.HardSphere.Section5CreationTraceRerooting
public import Boltzmann.HardSphere.Section5TopologicalPenroseSource
public import Boltzmann.HardSphere.Section5ActualAEInteractionPresentation

/-!
# Original component and overlap events under fixed rerooting

Only the finish markers change. The original component restrictions retain
incidence, physical labels, actual subset trajectories and every event clock.
The witness maps below keep those fields verbatim, including original pieces.
Consequently the original Penrose interaction and AL factors are unchanged.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

variable {d N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
  (roots : Finset ℕ) (component : base.1.data.incidence.MoleculeComponent)

/-- Retain the literal original reduction and particle-line reader under the finish-marker change. -/
def componentWitnessReroot
    {epsilon : ℝ} {tau : ℝ≥0}
    {gamma : RawTrajectory d (definition55CanonicalComponentMolecule base component).data.incidence.lineCount}
    (witness : TopologicalMoleculeWitness (epsilon := epsilon) tau
      (definition55CanonicalComponentMolecule base component) gamma) :
    TopologicalMoleculeWitness (epsilon := epsilon) tau
      (definition55CanonicalComponentMolecule (rerootFullC base roots) component) gamma where
  reduction := {
    dimension_at_least_two := witness.reduction.dimension_at_least_two
    lowestLayerPositive := witness.reduction.lowestLayerPositive
    epsilon_pos := witness.reduction.epsilon_pos
    tau_pos := witness.reduction.tau_pos
    moleculeWellFormed := (definition55CanonicalComponentMolecule (rerootFullC base roots) component).wellFormed
    trajectoryAdmissible := witness.reduction.trajectoryAdmissible
    segmentPieceEquiv := witness.reduction.segmentPieceEquiv
    events := {
      eventTime := witness.reduction.events.eventTime
      collisionEquiv := witness.reduction.events.collisionEquiv
      overlapEmbedding := witness.reduction.events.overlapEmbedding
      collision_time := witness.reduction.events.collision_time
      overlap_time := witness.reduction.events.overlap_time }
    collision_incidence := witness.reduction.collision_incidence
    overlap_incidence := witness.reduction.overlap_incidence
    parent_time_order := witness.reduction.parent_time_order
    sameLine_sameParticle := witness.reduction.sameLine_sameParticle
    layer_time := witness.reduction.layer_time }
  particleLines := witness.particleLines

/-- Retain the literal original reduction and particle-line reader under the finish-marker change. -/
def componentWitnessUnroot
    {epsilon : ℝ} {tau : ℝ≥0}
    {gamma : RawTrajectory d (definition55CanonicalComponentMolecule base component).data.incidence.lineCount}
    (witness : TopologicalMoleculeWitness (epsilon := epsilon) tau
      (definition55CanonicalComponentMolecule (rerootFullC base roots) component) gamma) :
    TopologicalMoleculeWitness (epsilon := epsilon) tau
      (definition55CanonicalComponentMolecule base component) gamma where
  reduction := {
    dimension_at_least_two := witness.reduction.dimension_at_least_two
    lowestLayerPositive := witness.reduction.lowestLayerPositive
    epsilon_pos := witness.reduction.epsilon_pos
    tau_pos := witness.reduction.tau_pos
    moleculeWellFormed := (definition55CanonicalComponentMolecule base component).wellFormed
    trajectoryAdmissible := witness.reduction.trajectoryAdmissible
    segmentPieceEquiv := witness.reduction.segmentPieceEquiv
    events := {
      eventTime := witness.reduction.events.eventTime
      collisionEquiv := witness.reduction.events.collisionEquiv
      overlapEmbedding := witness.reduction.events.overlapEmbedding
      collision_time := witness.reduction.events.collision_time
      overlap_time := witness.reduction.events.overlap_time }
    collision_incidence := witness.reduction.collision_incidence
    overlap_incidence := witness.reduction.overlap_incidence
    parent_time_order := witness.reduction.parent_time_order
    sameLine_sameParticle := witness.reduction.sameLine_sameParticle
    layer_time := witness.reduction.layer_time }
  particleLines := witness.particleLines

/-- The original canonical component BODY event is unchanged at every input. -/
theorem actualCanonicalComponentEvent_reroot_iff
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) (initial : Definition51FullConfiguration d N) :
    actualTopologicalMoleculeEvent hd positive Lambda Gamma tau
        (definition55CanonicalComponentMolecule (rerootFullC base roots) component) initial ↔
      actualTopologicalMoleculeEvent hd positive Lambda Gamma tau
        (definition55CanonicalComponentMolecule base component) initial :=
  ⟨fun ⟨witness⟩ => ⟨componentWitnessUnroot base roots component witness⟩,
    fun ⟨witness⟩ => ⟨componentWitnessReroot base roots component witness⟩⟩

variable {component}

private def actualCanonicalComponentWitnessReroot
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) (initial : Definition51FullConfiguration d N)
    (index : base.1.data.incidence.MoleculeComponent)
    (witness : ActualMoleculeWitness hd positive Lambda Gamma tau
      (definition55CanonicalComponentMolecule base index) initial) :
    ActualMoleculeWitness hd positive Lambda Gamma tau
      (definition55CanonicalComponentMolecule (rerootFullC base roots) index) initial :=
  componentWitnessReroot base roots index witness

private def componentEdgeWitnessReroot
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) (initial : Definition51FullConfiguration d N)
    (edge : base.1.data.incidence.Edge)
    (witness : ActualMoleculeWitness hd positive Lambda Gamma tau (componentMolecule base edge) initial) :
    ActualMoleculeWitness hd positive Lambda Gamma tau (componentMolecule (rerootFullC base roots) edge) initial := by
  dsimp only [componentMolecule, definition510Equation527ComponentMoleculeOfEdge,
    definition510Equation527ComponentIndexOfEdge, definition55CanonicalIndexedComponentFamily] at witness ⊢
  exact actualCanonicalComponentWitnessReroot base roots hd positive Lambda Gamma tau initial
    (definition55AmbientComponentEnumeration base
      (definition510Equation527ComponentIndexOfEdge
        (definition55CanonicalIndexedComponentFamily base) edge)) witness

private def actualCanonicalComponentWitnessUnroot
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) (initial : Definition51FullConfiguration d N)
    (index : base.1.data.incidence.MoleculeComponent)
    (witness : ActualMoleculeWitness hd positive Lambda Gamma tau
      (definition55CanonicalComponentMolecule (rerootFullC base roots) index) initial) :
    ActualMoleculeWitness hd positive Lambda Gamma tau
      (definition55CanonicalComponentMolecule base index) initial :=
  componentWitnessUnroot base roots index witness

private def componentEdgeWitnessUnroot
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) (initial : Definition51FullConfiguration d N)
    (edge : base.1.data.incidence.Edge)
    (witness : ActualMoleculeWitness hd positive Lambda Gamma tau (componentMolecule (rerootFullC base roots) edge) initial) :
    ActualMoleculeWitness hd positive Lambda Gamma tau (componentMolecule base edge) initial := by
  dsimp only [componentMolecule, definition510Equation527ComponentMoleculeOfEdge,
    definition510Equation527ComponentIndexOfEdge, definition55CanonicalIndexedComponentFamily] at witness ⊢
  exact actualCanonicalComponentWitnessUnroot base roots hd positive Lambda Gamma tau initial
    (definition55AmbientComponentEnumeration base
      (definition510Equation527ComponentIndexOfEdge
        (definition55CanonicalIndexedComponentFamily base) edge)) witness

/-- The same original overlap context, with only the finish markers changed. -/
def originalOverlapContextReroot
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) (initial : Definition51FullConfiguration d N)
    (overlap : Definition510PossibleOverlap base)
    (context : EdgeContext hd positive Lambda Gamma tau (possibleOverlapMolecules base overlap) initial) :
    EdgeContext hd positive Lambda Gamma tau (possibleOverlapMolecules (rerootFullC base roots) overlap) initial where
  firstReduction := componentEdgeWitnessReroot base roots hd positive Lambda Gamma tau initial overlap.firstEdge context.firstReduction
  secondReduction := componentEdgeWitnessReroot base roots hd positive Lambda Gamma tau initial overlap.secondEdge context.secondReduction

/-- Reverse the marker change while retaining the same original edge pieces. -/
def originalOverlapContextUnroot
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) (initial : Definition51FullConfiguration d N)
    (overlap : Definition510PossibleOverlap base)
    (context : EdgeContext hd positive Lambda Gamma tau (possibleOverlapMolecules (rerootFullC base roots) overlap) initial) :
    EdgeContext hd positive Lambda Gamma tau (possibleOverlapMolecules base overlap) initial where
  firstReduction := componentEdgeWitnessUnroot base roots hd positive Lambda Gamma tau initial overlap.firstEdge context.firstReduction
  secondReduction := componentEdgeWitnessUnroot base roots hd positive Lambda Gamma tau initial overlap.secondEdge context.secondReduction

/-- Every original contact, including its complete edge pieces, survives the marker transport. -/
theorem originalOverlapContextReroot_contact_iff
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) (initial : Definition51FullConfiguration d N)
    (overlap : Definition510PossibleOverlap base)
    (context : EdgeContext hd positive Lambda Gamma tau (possibleOverlapMolecules base overlap) initial)
    (time : ℝ≥0) :
    EdgePrecollisionAt (originalOverlapContextReroot base roots hd positive Lambda Gamma tau initial overlap context)
        (componentEdge (rerootFullC base roots) overlap.firstEdge) (componentEdge (rerootFullC base roots) overlap.secondEdge) time ↔
      EdgePrecollisionAt context (componentEdge base overlap.firstEdge) (componentEdge base overlap.secondEdge) time := by
  dsimp only [EdgePrecollisionAt, EdgeContext.firstEdgePiece, EdgeContext.secondEdgePiece,
    originalOverlapContextReroot, componentEdgeWitnessReroot,
    actualCanonicalComponentWitnessReroot, componentWitnessReroot,
    possibleOverlapMolecules, componentMolecule, componentEdge,
    definition510Equation527ComponentMoleculeOfEdge, definition510Equation527ComponentIndexOfEdge,
    definition55CanonicalIndexedComponentFamily, definition55Canonical_componentRestriction,
    definition55AmbientComponentEnumeration, definition55AmbientComponentCount,
    definition55AmbientComponentFintype, rerootFullC, definition57RerootMoleculeData,
    definition510BaseLabeledMolecule]
  rfl

private theorem canonicalComponent_particleSet_reroot
    (index : base.1.data.incidence.MoleculeComponent) :
    (definition55CanonicalComponentMolecule (rerootFullC base roots) index).particleSet =
      (definition55CanonicalComponentMolecule base index).particleSet := rfl

private theorem componentMolecule_particleSet_reroot
    (edge : base.1.data.incidence.Edge) :
    (componentMolecule (rerootFullC base roots) edge).particleSet =
      (componentMolecule base edge).particleSet := by
  dsimp only [componentMolecule, definition510Equation527ComponentMoleculeOfEdge,
    definition510Equation527ComponentIndexOfEdge, definition55CanonicalIndexedComponentFamily]
  exact canonicalComponent_particleSet_reroot base roots _

private theorem sameSets_edgeParticlePair_of_labels
    (source target : Definition53DisjointMoleculePair N ell)
    (firstSet : target.first.particleSet = source.first.particleSet)
    (secondSet : target.second.particleSet = source.second.particleSet)
    (first : source.first.data.incidence.Edge) (second : source.second.data.incidence.Edge)
    (first' : target.first.data.incidence.Edge) (second' : target.second.data.incidence.Edge)
    (firstLabel : target.first.particleLabel (target.first.data.incidence.lineOfEdge first') =
      source.first.particleLabel (source.first.data.incidence.lineOfEdge first))
    (secondLabel : target.second.particleLabel (target.second.data.incidence.lineOfEdge second') =
      source.second.particleLabel (source.second.data.incidence.lineOfEdge second)) :
    distinctLabelPairCongr (definition53SameParticleSetsUnionIndexEquiv source target firstSet secondSet)
        (source.edgeParticlePair first second) = target.edgeParticlePair first' second' := by
  have firstRead : definition53SameParticleSetsUnionIndexEquiv source target firstSet secondSet
      (source.firstEdgeParticle first) = target.firstEdgeParticle first' := by
    change (Fintype.equivFin _)
      ((definition53SameParticleSetsUnionCastEquiv source target firstSet secondSet)
        ((Fintype.equivFin _).symm ((Fintype.equivFin _) (source.firstLabelInUnion
          (source.first.lineLabelEquiv (source.first.data.incidence.lineOfEdge first)))))) = _
    rw [Equiv.symm_apply_apply]
    exact congrArg (Fintype.equivFin _) (Subtype.ext firstLabel.symm)
  have secondRead : definition53SameParticleSetsUnionIndexEquiv source target firstSet secondSet
      (source.secondEdgeParticle second) = target.secondEdgeParticle second' := by
    change (Fintype.equivFin _)
      ((definition53SameParticleSetsUnionCastEquiv source target firstSet secondSet)
        ((Fintype.equivFin _).symm ((Fintype.equivFin _) (source.secondLabelInUnion
          (source.second.lineLabelEquiv (source.second.data.incidence.lineOfEdge second)))))) = _
    rw [Equiv.symm_apply_apply]
    exact congrArg (Fintype.equivFin _) (Subtype.ext secondLabel.symm)
  apply Subtype.ext
  rw [distinctLabelPairCongr_coe]
  change Sym2.map _ (Sym2.mk (source.firstEdgeParticle first) (source.secondEdgeParticle second)) =
    Sym2.mk (target.firstEdgeParticle first') (target.secondEdgeParticle second')
  rw [Sym2.map_mk, firstRead, secondRead]

private theorem possibleOverlapRawGate_reroot
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (initial : Definition51FullConfiguration d N)
    (overlap : Definition510PossibleOverlap base) (time : ℝ≥0) :
    rawCausalGoverningValue (epsilon := epsilon) Lambda Gamma
        (composedUnionTrajectory hd positive Lambda Gamma (possibleOverlapMolecules (rerootFullC base roots) overlap) initial)
        time ((possibleOverlapMolecules (rerootFullC base roots) overlap).edgeParticlePair
          (componentEdge (rerootFullC base roots) overlap.firstEdge) (componentEdge (rerootFullC base roots) overlap.secondEdge)) =
      rawCausalGoverningValue (epsilon := epsilon) Lambda Gamma
        (composedUnionTrajectory hd positive Lambda Gamma (possibleOverlapMolecules base overlap) initial)
        time ((possibleOverlapMolecules base overlap).edgeParticlePair
          (componentEdge base overlap.firstEdge) (componentEdge base overlap.secondEdge)) := by
  let source := possibleOverlapMolecules base overlap
  let target := possibleOverlapMolecules (rerootFullC base roots) overlap
  have firstSet : target.first.particleSet = source.first.particleSet :=
    componentMolecule_particleSet_reroot base roots overlap.firstEdge
  have secondSet : target.second.particleSet = source.second.particleSet :=
    componentMolecule_particleSet_reroot base roots overlap.secondEdge
  have paths := composedUnionTrajectory_sameParticleSets hd positive Lambda Gamma source target firstSet secondSet initial
  have pairs := sameSets_edgeParticlePair_of_labels source target firstSet secondSet
    (componentEdge base overlap.firstEdge) (componentEdge base overlap.secondEdge)
    (componentEdge (rerootFullC base roots) overlap.firstEdge) (componentEdge (rerootFullC base roots) overlap.secondEdge)
    ((componentEdge_particleLabel (rerootFullC base roots) overlap.firstEdge).trans
      (componentEdge_particleLabel base overlap.firstEdge).symm)
    ((componentEdge_particleLabel (rerootFullC base roots) overlap.secondEdge).trans
      (componentEdge_particleLabel base overlap.secondEdge).symm)
  have gate := rawCausalGoverningValue_conjugate (epsilon := epsilon) paths Lambda Gamma time
    (source.edgeParticlePair (componentEdge base overlap.firstEdge) (componentEdge base overlap.secondEdge))
  rw [pairs] at gate
  exact gate.symm

/-- The exact interaction complement survives the same marker transport. -/
theorem originalOverlapContextReroot_interaction_iff
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) (initial : Definition51FullConfiguration d N)
    (overlap : Definition510PossibleOverlap base)
    (context : EdgeContext hd positive Lambda Gamma tau (possibleOverlapMolecules base overlap) initial) :
    EdgeInteraction (originalOverlapContextReroot base roots hd positive Lambda Gamma tau initial overlap context)
        (componentEdge (rerootFullC base roots) overlap.firstEdge) (componentEdge (rerootFullC base roots) overlap.secondEdge) ↔
      EdgeInteraction context (componentEdge base overlap.firstEdge) (componentEdge base overlap.secondEdge) := by
  unfold EdgeInteraction EdgeNoninteraction NoOverlap TruncatedOverlap
  simp only [originalOverlapContextReroot_contact_iff base roots hd positive Lambda Gamma tau initial overlap context,
    possibleOverlapRawGate_reroot base roots hd positive Lambda Gamma initial overlap]

/-- Every original contact, including its complete edge pieces, survives the marker transport. -/
theorem originalOverlapContextUnroot_contact_iff
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) (initial : Definition51FullConfiguration d N)
    (overlap : Definition510PossibleOverlap base)
    (context : EdgeContext hd positive Lambda Gamma tau (possibleOverlapMolecules (rerootFullC base roots) overlap) initial)
    (time : ℝ≥0) :
    EdgePrecollisionAt (originalOverlapContextUnroot base roots hd positive Lambda Gamma tau initial overlap context)
        (componentEdge base overlap.firstEdge) (componentEdge base overlap.secondEdge) time ↔
      EdgePrecollisionAt context (componentEdge (rerootFullC base roots) overlap.firstEdge) (componentEdge (rerootFullC base roots) overlap.secondEdge) time := by
  dsimp only [EdgePrecollisionAt, EdgeContext.firstEdgePiece, EdgeContext.secondEdgePiece,
    originalOverlapContextUnroot, componentEdgeWitnessUnroot,
    actualCanonicalComponentWitnessUnroot, componentWitnessUnroot,
    possibleOverlapMolecules, componentMolecule, componentEdge,
    definition510Equation527ComponentMoleculeOfEdge, definition510Equation527ComponentIndexOfEdge,
    definition55CanonicalIndexedComponentFamily, definition55Canonical_componentRestriction,
    definition55AmbientComponentEnumeration, definition55AmbientComponentCount,
    definition55AmbientComponentFintype, rerootFullC, definition57RerootMoleculeData,
    definition510BaseLabeledMolecule]
  rfl

/-- The exact interaction complement survives the same marker transport. -/
theorem originalOverlapContextUnroot_interaction_iff
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) (initial : Definition51FullConfiguration d N)
    (overlap : Definition510PossibleOverlap base)
    (context : EdgeContext hd positive Lambda Gamma tau (possibleOverlapMolecules (rerootFullC base roots) overlap) initial) :
    EdgeInteraction (originalOverlapContextUnroot base roots hd positive Lambda Gamma tau initial overlap context)
        (componentEdge base overlap.firstEdge) (componentEdge base overlap.secondEdge) ↔
      EdgeInteraction context (componentEdge (rerootFullC base roots) overlap.firstEdge) (componentEdge (rerootFullC base roots) overlap.secondEdge) := by
  unfold EdgeInteraction EdgeNoninteraction NoOverlap TruncatedOverlap
  simp only [originalOverlapContextUnroot_contact_iff base roots hd positive Lambda Gamma tau initial overlap context,
    possibleOverlapRawGate_reroot base roots hd positive Lambda Gamma initial overlap]

/-- Original possible-overlap support is pointwise unchanged under rerooting. -/
theorem possibleOverlapInteraction_reroot_iff
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) (initial : Definition51FullConfiguration d N)
    (overlap : Definition510PossibleOverlap base) :
    PossibleOverlapInteraction (rerootFullC base roots) hd positive Lambda Gamma tau overlap initial ↔
      PossibleOverlapInteraction base hd positive Lambda Gamma tau overlap initial := by
  constructor
  · rintro ⟨context, interaction⟩
    exact ⟨originalOverlapContextUnroot base roots hd positive Lambda Gamma tau initial overlap context,
      (originalOverlapContextUnroot_interaction_iff base roots hd positive Lambda Gamma tau initial overlap context).mpr interaction⟩
  · rintro ⟨context, interaction⟩
    exact ⟨originalOverlapContextReroot base roots hd positive Lambda Gamma tau initial overlap context,
      (originalOverlapContextReroot_interaction_iff base roots hd positive Lambda Gamma tau initial overlap context).mpr interaction⟩

/-- The COMPLETE original AL product, on the same selected forest, is unchanged. -/
theorem allowedNoninteractionMultiplier_reroot
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) {s : ℕ} (s_le_N : s ≤ N) (two : 2 ≤ Lambda)
    (forest : Definition510SelectionForest base s_le_N Lambda) (initial : Definition51FullConfiguration d N) :
    allowedNoninteractionMultiplier (rerootFullC base roots) hd positive Lambda Gamma tau s_le_N two forest initial =
      allowedNoninteractionMultiplier base hd positive Lambda Gamma tau s_le_N two forest initial := by
  apply Finset.prod_congr rfl
  intro overlap _
  unfold possibleOverlapNoninteractionFactor
  rw [propext (possibleOverlapInteraction_reroot_iff base roots hd positive Lambda Gamma tau initial overlap)]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
