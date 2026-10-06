module

public import Boltzmann.HardSphere.Section5ActualAEClusterSupport
public import Boltzmann.HardSphere.ReductionWitnessComparison
public import Boltzmann.Molecule.TrajectoryPieceVirtualPhaseContact

/-!
# Literal Definition 5.3 interactions of actual AE subset trajectories

The no-collision event uses the actual trajectory on the UNION. Edge
contacts instead use the actual COMPOSITION of the two disjoint subsets,
including both complete original maximal-piece carriers. The truncation
Boolean is exactly Chapter 4's particle-count regular-extension formula on
that same raw prefix. Its agreement with the existing admissible-history
governing property is proved below; no total semantic realization or free
history is supplied. Off the admissible-prefix domain the same existential
formula gives false. This defines events, not a partition of T inputs.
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

/-- Actual truncated dynamics on the literal union carrier, for 5.3(2). -/
def unionPartialTrajectory (molecules : Definition53DisjointMoleculePair N ell)
    (initial : Definition51FullConfiguration d N) :
    RawTrajectory d (Fintype.card (Definition51SubsetLabel molecules.unionParticleSet)) :=
  subsetRawTrajectory hd positive Lambda Gamma molecules.unionParticleSet
    (definition51RestrictConfiguration molecules.unionParticleSet initial)

/-- The literal disjoint partial-flow composition, read on the union. -/
def composedUnionTrajectory (molecules : Definition53DisjointMoleculePair N ell)
    (initial : Definition51FullConfiguration d N) :
    RawTrajectory d (Fintype.card (Definition51SubsetLabel molecules.unionParticleSet)) :=
  fun time => definition51SubsetConfigurationEquiv d molecules.unionParticleSet
    (definition51RestrictConfiguration molecules.unionParticleSet
      (ambientComposedPartialFlowMap hd positive Lambda Gamma molecules.composedSubsets time initial))

/-- Definition 5.3(2), with its original union trajectory and closed window. -/
def NoCrossCollision (tau : ℝ≥0) (molecules : Definition53DisjointMoleculePair N ell)
    (initial : Definition51FullConfiguration d N) : Prop :=
  ∀ time : ℝ≥0, time ∈ Set.Icc 0 tau →
    ∀ (first : Definition51SubsetLabel molecules.first.particleSet)
      (second : Definition51SubsetLabel molecules.second.particleSet),
      ¬ ParticlePairCollisionAt epsilon
        (unionPartialTrajectory hd positive Lambda Gamma molecules initial) time
        (distinctParticlePair
          (molecules.unionLabelEquivFin (molecules.firstLabelInUnion first))
          (molecules.unionLabelEquivFin (molecules.secondLabelInUnion second)) (by
            apply molecules.unionLabelEquivFin.injective.ne
            exact molecules.firstLabelInUnion_ne_secondLabelInUnion _ _))

/-- The exact Chapter-4 regular-extension gate evaluated on a given RAW
prefix. No admissibility certificate or arbitrary history is inserted. -/
def rawCausalGoverningValue {k : ℕ} (gamma : RawTrajectory d k)
    (query : ℝ≥0) (pair : DistinctParticlePair k) : Bool :=
  decide (∃ candidate : RawTrajectory d k,
    ∃ regular : RegularTrajectoryOn epsilon candidate query,
      restrictTrajectory candidate query = restrictTrajectory gamma query ∧
        regular.section4FiniteHistoryPairGate .particleLineCount Lambda Gamma pair)

/-- On every admissible prefix this is literally the existing concrete
Chapter-4 governing property, independently of its admissibility proof. -/
theorem rawCausalGoverningValue_eq_governing {k : ℕ}
    (gamma : RawTrajectory d k) (query : ℝ≥0) (pair : DistinctParticlePair k)
    (history : AdmissibleHistory d k epsilon query)
    (same : restrictTrajectory gamma query = history.1) :
    rawCausalGoverningValue (epsilon := epsilon) Lambda Gamma gamma query pair =
      section4CausalHistoryGoverning .particleLineCount Lambda Gamma query history pair := by
  unfold rawCausalGoverningValue section4CausalHistoryGoverning Section4CausalHistoryGate
  rw [same]

/-- The exact actual reduction witnesses required to interpret edge factors.
Their paths are already fixed by the actual subset representatives. -/
structure EdgeContext (tau : ℝ≥0) (molecules : Definition53DisjointMoleculePair N ell)
    (initial : Definition51FullConfiguration d N) where
  firstReduction : ActualMoleculeWitness hd positive Lambda Gamma tau molecules.first initial
  secondReduction : ActualMoleculeWitness hd positive Lambda Gamma tau molecules.second initial

variable {hd positive Lambda Gamma}

namespace EdgeContext
variable {tau : ℝ≥0} {molecules : Definition53DisjointMoleculePair N ell}
  {initial : Definition51FullConfiguration d N}
  (context : EdgeContext hd positive Lambda Gamma tau molecules initial)

/-- The complete original first-edge maximal piece. -/
def firstEdgePiece (edge : molecules.first.data.incidence.Edge) :=
  (context.firstReduction.reduction.segmentPieceEquiv
    (molecules.first.data.incidence.maximalOvSegmentOf edge)).1

/-- The complete original second-edge maximal piece. -/
def secondEdgePiece (edge : molecules.second.data.incidence.Edge) :=
  (context.secondReduction.reduction.segmentPieceEquiv
    (molecules.second.data.incidence.maximalOvSegmentOf edge)).1
end EdgeContext

variable {tau : ℝ≥0} {molecules : Definition53DisjointMoleculePair N ell}
  {initial : Definition51FullConfiguration d N}

/-- Definition 5.3(3)'s contact, with the closed window and BOTH original
piece carriers. The physical pair is read on the COMPOSED union path. -/
def EdgePrecollisionAt (context : EdgeContext hd positive Lambda Gamma tau molecules initial)
    (firstEdge : molecules.first.data.incidence.Edge)
    (secondEdge : molecules.second.data.incidence.Edge) (time : ℝ≥0) : Prop :=
  time ∈ Set.Icc 0 tau ∧ time ∈ (context.firstEdgePiece firstEdge).times ∧
    time ∈ (context.secondEdgePiece secondEdge).times ∧
    ParticlePairPrecollisionalAt epsilon
      (composedUnionTrajectory hd positive Lambda Gamma molecules initial)
      time (molecules.edgeParticlePair firstEdge secondEdge)

/-- Definition 5.3(3a), with no additional first-contact requirement. -/
def NoOverlap (context : EdgeContext hd positive Lambda Gamma tau molecules initial)
    (firstEdge : molecules.first.data.incidence.Edge)
    (secondEdge : molecules.second.data.incidence.Edge) : Prop :=
  ∀ time, ¬ EdgePrecollisionAt context firstEdge secondEdge time

/-- Definition 5.3(3b), testing particle-count truncation on the SAME
composed prefix, rather than either component or the union evolution. -/
def TruncatedOverlap (context : EdgeContext hd positive Lambda Gamma tau molecules initial)
    (firstEdge : molecules.first.data.incidence.Edge)
    (secondEdge : molecules.second.data.incidence.Edge) : Prop :=
  ∃ time, EdgePrecollisionAt context firstEdge secondEdge time ∧
    rawCausalGoverningValue (epsilon := epsilon) Lambda Gamma
      (composedUnionTrajectory hd positive Lambda Gamma molecules initial)
      time (molecules.edgeParticlePair firstEdge secondEdge) = false

/-- The original disjunction in Definition 5.3(3). -/
def EdgeNoninteraction (context : EdgeContext hd positive Lambda Gamma tau molecules initial)
    (firstEdge : molecules.first.data.incidence.Edge)
    (secondEdge : molecules.second.data.incidence.Edge) : Prop :=
  NoOverlap context firstEdge secondEdge ∨ TruncatedOverlap context firstEdge secondEdge

/-- Remark 5.4's exact logical complement. -/
def EdgeInteraction (context : EdgeContext hd positive Lambda Gamma tau molecules initial)
    (firstEdge : molecules.first.data.incidence.Edge)
    (secondEdge : molecules.second.data.incidence.Edge) : Prop :=
  ¬ EdgeNoninteraction context firstEdge secondEdge

/-- A genuine positive interaction supplies a natural overlap on the exact
pieces; its time is not assumed to be first or unique. -/
theorem EdgeInteraction.naturalOverlap
    {context : EdgeContext hd positive Lambda Gamma tau molecules initial}
    {firstEdge : molecules.first.data.incidence.Edge}
    {secondEdge : molecules.second.data.incidence.Edge}
    (interaction : EdgeInteraction context firstEdge secondEdge) :
    ∃ time, EdgePrecollisionAt context firstEdge secondEdge time := by
  by_contra none
  exact interaction (Or.inl (fun time contact => none ⟨time, contact⟩))

/-- The composed first coordinate is the actual first molecule trajectory. -/
theorem composedUnionTrajectory_firstEdgeParticle
    (time : ℝ≥0) (edge : molecules.first.data.incidence.Edge) :
    composedUnionTrajectory hd positive Lambda Gamma molecules initial time
        (molecules.firstEdgeParticle edge) =
      moleculePartialTrajectory hd positive Lambda Gamma molecules.first initial time
        (molecules.first.edgeParticle edge) := by
  have read := ambientComposedPartialFlowMap_apply_mem hd positive Lambda Gamma
    molecules.composedSubsets time initial (0 : Fin 2)
    (molecules.first.lineLabelEquiv (molecules.first.data.incidence.lineOfEdge edge)).1
    (by simpa only [Definition53DisjointMoleculePair.composedSubsets_zero] using
      (molecules.first.lineLabelEquiv (molecules.first.data.incidence.lineOfEdge edge)).2)
  change ambientComposedPartialFlowMap hd positive Lambda Gamma molecules.composedSubsets time initial
      (molecules.first.lineLabelEquiv (molecules.first.data.incidence.lineOfEdge edge)).1 =
    subsetRawTrajectory hd positive Lambda Gamma molecules.first.particleSet
      (definition51RestrictConfiguration molecules.first.particleSet initial) time
      ((Fintype.equivFin _) (molecules.first.lineLabelEquiv
        (molecules.first.data.incidence.lineOfEdge edge))) at read
  simp only [composedUnionTrajectory, Definition53DisjointMoleculePair.firstEdgeParticle,
    Definition53DisjointMoleculePair.unionLabelEquivFin, definition51SubsetConfigurationEquiv,
    canonicalFiniteLabelConfigurationEquiv, finiteLabelConfigurationEquiv,
    definition51RestrictConfiguration, Definition53DisjointMoleculePair.firstLabelInUnion,
    Equiv.coe_fn_mk, Equiv.symm_apply_apply]
  change ambientComposedPartialFlowMap hd positive Lambda Gamma molecules.composedSubsets time initial
      (molecules.first.lineLabelEquiv (molecules.first.data.incidence.lineOfEdge edge)).1 =
    subsetRawTrajectory hd positive Lambda Gamma molecules.first.particleSet
      (definition51RestrictConfiguration molecules.first.particleSet initial) time
      (molecules.first.lineToSubsetIndexEquiv (molecules.first.edgeParticle edge))
  simpa only [Definition53OneLayerCMolecule.lineToSubsetIndexEquiv,
    Definition53OneLayerCMolecule.edgeParticle, Equiv.trans_apply, Equiv.symm_apply_apply] using read

/-- The composed second coordinate is the actual second molecule trajectory. -/
theorem composedUnionTrajectory_secondEdgeParticle
    (time : ℝ≥0) (edge : molecules.second.data.incidence.Edge) :
    composedUnionTrajectory hd positive Lambda Gamma molecules initial time
        (molecules.secondEdgeParticle edge) =
      moleculePartialTrajectory hd positive Lambda Gamma molecules.second initial time
        (molecules.second.edgeParticle edge) := by
  have read := ambientComposedPartialFlowMap_apply_mem hd positive Lambda Gamma
    molecules.composedSubsets time initial (1 : Fin 2)
    (molecules.second.lineLabelEquiv (molecules.second.data.incidence.lineOfEdge edge)).1
    (by simpa only [Definition53DisjointMoleculePair.composedSubsets_one] using
      (molecules.second.lineLabelEquiv (molecules.second.data.incidence.lineOfEdge edge)).2)
  change ambientComposedPartialFlowMap hd positive Lambda Gamma molecules.composedSubsets time initial
      (molecules.second.lineLabelEquiv (molecules.second.data.incidence.lineOfEdge edge)).1 =
    subsetRawTrajectory hd positive Lambda Gamma molecules.second.particleSet
      (definition51RestrictConfiguration molecules.second.particleSet initial) time
      ((Fintype.equivFin _) (molecules.second.lineLabelEquiv
        (molecules.second.data.incidence.lineOfEdge edge))) at read
  simp only [composedUnionTrajectory, Definition53DisjointMoleculePair.secondEdgeParticle,
    Definition53DisjointMoleculePair.unionLabelEquivFin, definition51SubsetConfigurationEquiv,
    canonicalFiniteLabelConfigurationEquiv, finiteLabelConfigurationEquiv,
    definition51RestrictConfiguration, Definition53DisjointMoleculePair.secondLabelInUnion,
    Equiv.coe_fn_mk, Equiv.symm_apply_apply]
  change ambientComposedPartialFlowMap hd positive Lambda Gamma molecules.composedSubsets time initial
      (molecules.second.lineLabelEquiv (molecules.second.data.incidence.lineOfEdge edge)).1 =
    subsetRawTrajectory hd positive Lambda Gamma molecules.second.particleSet
      (definition51RestrictConfiguration molecules.second.particleSet initial) time
      (molecules.second.lineToSubsetIndexEquiv (molecules.second.edgeParticle edge))
  simpa only [Definition53OneLayerCMolecule.lineToSubsetIndexEquiv,
    Definition53OneLayerCMolecule.edgeParticle, Equiv.trans_apply, Equiv.symm_apply_apply] using read

end
end Boltzmann.HardSphere.Section5ActualAE
