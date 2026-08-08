import Boltzmann.HardSphere.PartialDynamics
import Boltzmann.Molecule.AssociatedTopologicalReduction

/-!
# Interaction indicators for partial dynamics

This file formalizes paper Definition 5.3 and Footnote 7.  A molecule in this
definition is a labeled C-molecule whose physical layer interval is the
singleton `{ell}`.  Its particle set is a literal subset of the one-based
ambient labels `[N]`, and an equivalence identifies those labels with the
particle lines of the molecule.

Definition 5.3 uses two different dynamics:

* parts (1) and (2) use the truncated partial dynamics on one particle set;
* part (3) detects an overlap in the composition of two disjoint partial
  dynamics, while evaluating `Pro` on the history of that composed dynamics
  with the union particle set.

The second point is essential.  The history supplied to `Pro` below is never
the history of either component trajectory.  Since Definition 5.1 constructs
elapsed-time flows from the boundary configuration whereas Definition 5.3
prints the absolute interval `[(ell-1)tau,ell*tau]`, an admissible absolute
history and its exact agreement with the elapsed-time composition are explicit
data.  No unproved restart, semigroup, or history-reduction compatibility is
silently asserted.

Footnote 7 states that `1_M^{Lambda,Gamma}` not only realizes all collisions
of `M`, but also prohibits pre-collisional configurations not represented by
`M`.  That extra clause is stored explicitly in
`Definition53MoleculeReductionWitness`; it is not inferred from the
overlap-injective topological-reduction interface.
-/

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-! ## The layer clock and labeled one-layer C-molecules -/

/-- The left endpoint `(ell-1)tau` of Definition 5.3's absolute interval. -/
def definition53LayerStart (ell : ℕ) (tau : ℝ≥0) : ℝ≥0 :=
  ((ell - 1 : ℕ) : ℝ≥0) * tau

/-- Translate elapsed time in a partial flow to Definition 5.3's absolute
time coordinate. -/
def definition53AbsoluteTime (ell : ℕ) (tau elapsed : ℝ≥0) : ℝ≥0 :=
  definition53LayerStart ell tau + elapsed

@[simp]
theorem definition53AbsoluteTime_zero (ell : ℕ) (tau : ℝ≥0) :
    definition53AbsoluteTime ell tau 0 = definition53LayerStart ell tau := by
  simp [definition53AbsoluteTime]

/-- A C-molecule with the single physical layer `ell`, together with its
literal ambient particle set `p(M)` and exact particle-line labeling. -/
structure Definition53OneLayerCMolecule (N ell : ℕ) where
  data : MoleculeData
  wellFormed : data.WellFormed
  isCMolecule : data.IsCMolecule
  layer_positive : 1 ≤ ell
  lowestLayer_eq : data.layers.bounds.ellLo = ell
  highestLayer_eq : data.layers.bounds.ellHi = ell
  particleSet : Definition51ParticleSubset N
  lineLabelEquiv : data.incidence.Line ≃
    Definition51SubsetLabel particleSet

namespace Definition53OneLayerCMolecule

/-- The selected particle label on one molecule particle line. -/
def particleLabel {N ell : ℕ} (M : Definition53OneLayerCMolecule N ell)
    (line : M.data.incidence.Line) : Definition46ParticleLabel N :=
  (M.lineLabelEquiv line).1

@[simp]
theorem particleLabel_mem {N ell : ℕ}
    (M : Definition53OneLayerCMolecule N ell)
    (line : M.data.incidence.Line) :
    M.particleLabel line ∈ M.particleSet :=
  (M.lineLabelEquiv line).2

/-- The canonical `Fin` index of a molecule line inside its selected partial
configuration. -/
def lineToSubsetIndexEquiv {N ell : ℕ}
    (M : Definition53OneLayerCMolecule N ell) :
    Fin M.data.incidence.lineCount ≃
      Fin (Fintype.card (Definition51SubsetLabel M.particleSet)) :=
  Identity.equivFin.symm.trans
    (M.lineLabelEquiv.trans
      (Fintype.equivFin (Definition51SubsetLabel M.particleSet)))

/-- The canonical particle coordinate corresponding to an edge of `M`. -/
def edgeParticle {N ell : ℕ} (M : Definition53OneLayerCMolecule N ell)
    (edge : M.data.incidence.Edge) : Fin M.data.incidence.lineCount :=
  Identity.equivFin (M.data.incidence.lineOfEdge edge)

/-- A one-layer molecule has associated local transport time exactly `tau`. -/
@[simp]
theorem associatedTransportTime_eq {N ell : ℕ}
    (M : Definition53OneLayerCMolecule N ell) (tau : ℝ≥0) :
    associatedTransportTime M.data tau = tau := by
  simp [associatedTransportTime, associatedLayerCount,
    M.lowestLayer_eq, M.highestLayer_eq]

end Definition53OneLayerCMolecule

/-! ## Truncated partial-dynamics compatibility -/

/-- A Definition-5.1 partial-dynamics family certified to use the
Definition-4.3 truncated governing property on every selected subset.

The Definition-4.3 history-reduction context is subset-dependent because its
particle carrier has cardinality `|lambda|`.  Both the source-supported size
reading and the semantic soundness of each reduction oracle remain explicit.
-/
structure Definition53TruncatedPartialDynamicsRealization
    (d N : ℕ) (epsilon : ℝ) (tau : ℝ≥0) (Lambda Gamma : ℕ)
    (rule : Definition51ModifiedEvolutionRule d N epsilon) where
  reading : Definition43ClusterSizeReading
  partialDynamics : Definition51PartialDynamicsRealization d N epsilon rule
  truncationContext : (lambda : Definition51ParticleSubset N) →
    SemanticallyCertifiedDefinition43TruncationContext d
      (Fintype.card (Definition51SubsetLabel lambda)) epsilon tau Lambda Gamma
  rule_eq_truncated : ∀ lambda,
    rule lambda = definition43GoverningProperty reading
      (truncationContext lambda).toDefinition43TruncationContext

/-! ## The partial trajectory attached to one molecule -/

/-- The selected subset trajectory, reindexed by the molecule's own canonical
`Fin lineCount` particle coordinates. -/
def definition53MoleculePartialTrajectory
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N) :
    RawTrajectory d M.data.incidence.lineCount :=
  fun t =>
    (finiteLabelConfigurationEquiv M.lineToSubsetIndexEquiv).symm
      ((definition51PartialDynamicsCertificate truncated.partialDynamics
        M.particleSet
        (definition51RestrictConfiguration M.particleSet z0)).trajectory t)

@[simp]
theorem definition53MoleculePartialTrajectory_zero
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N) :
    definition53MoleculePartialTrajectory truncated M z0 0 =
      (finiteLabelConfigurationEquiv M.lineToSubsetIndexEquiv).symm
        (definition51SubsetConfigurationEquiv d M.particleSet
          (definition51RestrictConfiguration M.particleSet z0)) := by
  rw [definition53MoleculePartialTrajectory,
    (definition51PartialDynamicsCertificate truncated.partialDynamics
      M.particleSet
      (definition51RestrictConfiguration M.particleSet z0)).initial]

/-! ## Definition 5.3(1) and Footnote 7 -/

/-- A pre-collision is represented by `M` when it occurs at the event time of
a C-atom and its unordered pair is given by two bottom-incidence segments of
that atom.  The segment particles, rather than arbitrary edge choices, make
the correspondence invariant under the molecule's finite presentation. -/
def Definition53PrecollisionRepresentedByMolecule
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (M : Definition53OneLayerCMolecule N ell)
    {gamma : RawTrajectory d M.data.incidence.lineCount}
    (reduction : AssociatedTopologicalReduction M.data epsilon gamma tau)
    (time : ℝ≥0) (pair : DistinctParticlePair M.data.incidence.lineCount) : Prop :=
  ∃ (atom : M.data.incidence.CollisionAtom)
    (first second : M.data.incidence.MaximalOvSegment),
    first.IncidentAtOnSide atom.1 .bottom ∧
      second.IncidentAtOnSide atom.1 .bottom ∧
      reduction.events.eventTime atom.1 = time ∧
      pair.1 = Sym2.mk
        (reduction.segmentPieceEquiv first).1.particle
        (reduction.segmentPieceEquiv second).1.particle

/-- Exact correspondence between the topological reduction's particle
coordinates and the particle line containing each edge. -/
def Definition53ReductionMatchesParticleLines
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (M : Definition53OneLayerCMolecule N ell)
    {gamma : RawTrajectory d M.data.incidence.lineCount}
    (reduction : AssociatedTopologicalReduction M.data epsilon gamma tau) : Prop :=
  ∀ edge : M.data.incidence.Edge,
    (reduction.segmentPieceEquiv
      (M.data.incidence.maximalOvSegmentOf edge)).1.particle =
        M.edgeParticle edge

/-- Definition 5.3(1), including Footnote 7.

The reduction uses the local one-layer clock of Definition 3.22, whose
horizon is exactly `tau`.  The last field is Footnote 7's prohibition of any
pre-collisional configuration not represented by a molecule C-atom. -/
structure Definition53MoleculeReductionWitness
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N) where
  reduction : AssociatedTopologicalReduction M.data epsilon
    (definition53MoleculePartialTrajectory truncated M z0) tau
  particleLines : Definition53ReductionMatchesParticleLines M reduction
  noUnexpectedPrecollisions :
    ∀ (time : ℝ≥0)
      (pair : DistinctParticlePair M.data.incidence.lineCount),
      time ∈ Set.Icc 0 tau →
      ParticlePairPrecollisionalAt epsilon
        (definition53MoleculePartialTrajectory truncated M z0) time pair →
      Definition53PrecollisionRepresentedByMolecule M reduction time pair

/-- The proposition indicated by `1_M^{Lambda,Gamma}(z0)`. -/
def Definition53TruncatedMoleculeEvent
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N) : Prop :=
  Nonempty (Definition53MoleculeReductionWitness truncated M z0)

/-- Definition 5.3(1)'s real-valued indicator. -/
noncomputable def definition53TruncatedMoleculeIndicator
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N) : ℝ := by
  classical
  exact if Definition53TruncatedMoleculeEvent truncated M z0 then 1 else 0

@[simp]
theorem definition53TruncatedMoleculeIndicator_eq_one_iff
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N) :
    definition53TruncatedMoleculeIndicator truncated M z0 = 1 ↔
      Definition53TruncatedMoleculeEvent truncated M z0 := by
  classical
  simp [definition53TruncatedMoleculeIndicator]

@[simp]
theorem definition53TruncatedMoleculeIndicator_eq_zero_iff
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N) :
    definition53TruncatedMoleculeIndicator truncated M z0 = 0 ↔
      ¬ Definition53TruncatedMoleculeEvent truncated M z0 := by
  classical
  simp [definition53TruncatedMoleculeIndicator]

/-! ## A disjoint pair of molecule particle sets -/

/-- The disjointness required by Definition 5.1(3)'s composition. -/
structure Definition53DisjointMoleculePair (N ell : ℕ) where
  first : Definition53OneLayerCMolecule N ell
  second : Definition53OneLayerCMolecule N ell
  particleSets_disjoint : Disjoint first.particleSet second.particleSet

namespace Definition53DisjointMoleculePair

/-- The union particle set `p(M) union p(M')`. -/
def unionParticleSet {N ell : ℕ} (molecules : Definition53DisjointMoleculePair N ell) :
    Definition51ParticleSubset N :=
  molecules.first.particleSet ∪ molecules.second.particleSet

/-- Include a label of the first molecule in the union carrier. -/
def firstLabelInUnion {N ell : ℕ}
    (molecules : Definition53DisjointMoleculePair N ell)
    (label : Definition51SubsetLabel molecules.first.particleSet) :
    Definition51SubsetLabel molecules.unionParticleSet :=
  ⟨label.1, Finset.mem_union_left _ label.2⟩

/-- Include a label of the second molecule in the union carrier. -/
def secondLabelInUnion {N ell : ℕ}
    (molecules : Definition53DisjointMoleculePair N ell)
    (label : Definition51SubsetLabel molecules.second.particleSet) :
    Definition51SubsetLabel molecules.unionParticleSet :=
  ⟨label.1, Finset.mem_union_right _ label.2⟩

/-- A first-molecule particle and a second-molecule particle are distinct in
the union carrier. -/
theorem firstLabelInUnion_ne_secondLabelInUnion {N ell : ℕ}
    (molecules : Definition53DisjointMoleculePair N ell)
    (first : Definition51SubsetLabel molecules.first.particleSet)
    (second : Definition51SubsetLabel molecules.second.particleSet) :
    molecules.firstLabelInUnion first ≠
      molecules.secondLabelInUnion second := by
  intro h
  have hlabel : first.1 = second.1 := congrArg Subtype.val h
  have hsecond : first.1 ∈ molecules.second.particleSet := by
    rw [hlabel]
    exact second.2
  exact (Finset.disjoint_left.mp molecules.particleSets_disjoint)
    first.2 hsecond

/-- The two-block family used by Definition 5.1(3). -/
def composedSubsets {N ell : ℕ}
    (molecules : Definition53DisjointMoleculePair N ell) :
    Definition51DisjointParticleSubsets N 2 where
  subset i := if i = 0 then molecules.first.particleSet
    else molecules.second.particleSet
  pairwise_disjoint := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simpa using molecules.particleSets_disjoint
    · simpa using molecules.particleSets_disjoint.symm
    · exact (hij rfl).elim

@[simp]
theorem composedSubsets_zero {N ell : ℕ}
    (molecules : Definition53DisjointMoleculePair N ell) :
    molecules.composedSubsets.subset 0 = molecules.first.particleSet := by
  simp [composedSubsets]

@[simp]
theorem composedSubsets_one {N ell : ℕ}
    (molecules : Definition53DisjointMoleculePair N ell) :
    molecules.composedSubsets.subset 1 = molecules.second.particleSet := by
  simp [composedSubsets]

/-- Canonical zero-based enumeration of the union particle carrier. -/
def unionLabelEquivFin {N ell : ℕ}
    (molecules : Definition53DisjointMoleculePair N ell) :
    Definition51SubsetLabel molecules.unionParticleSet ≃
      Fin (Fintype.card
        (Definition51SubsetLabel molecules.unionParticleSet)) :=
  Fintype.equivFin _

/-- The union coordinate of an edge in the first molecule. -/
def firstEdgeParticle {N ell : ℕ}
    (molecules : Definition53DisjointMoleculePair N ell)
    (edge : molecules.first.data.incidence.Edge) :
    Fin (Fintype.card
      (Definition51SubsetLabel molecules.unionParticleSet)) :=
  molecules.unionLabelEquivFin
    (molecules.firstLabelInUnion
      (molecules.first.lineLabelEquiv
        (molecules.first.data.incidence.lineOfEdge edge)))

/-- The union coordinate of an edge in the second molecule. -/
def secondEdgeParticle {N ell : ℕ}
    (molecules : Definition53DisjointMoleculePair N ell)
    (edge : molecules.second.data.incidence.Edge) :
    Fin (Fintype.card
      (Definition51SubsetLabel molecules.unionParticleSet)) :=
  molecules.unionLabelEquivFin
    (molecules.secondLabelInUnion
      (molecules.second.lineLabelEquiv
        (molecules.second.data.incidence.lineOfEdge edge)))

/-- The unordered pair of physical particles containing `e` and `e'`. -/
def edgeParticlePair {N ell : ℕ}
    (molecules : Definition53DisjointMoleculePair N ell)
    (firstEdge : molecules.first.data.incidence.Edge)
    (secondEdge : molecules.second.data.incidence.Edge) :
    DistinctParticlePair
      (Fintype.card (Definition51SubsetLabel molecules.unionParticleSet)) :=
  distinctParticlePair
    (molecules.firstEdgeParticle firstEdge)
    (molecules.secondEdgeParticle secondEdge) (by
      apply molecules.unionLabelEquivFin.injective.ne
      exact molecules.firstLabelInUnion_ne_secondLabelInUnion _ _)

end Definition53DisjointMoleculePair

/-! ## Union and composed partial trajectories -/

/-- The truncated partial trajectory on the union particle set, used in
Definition 5.3(2). -/
def definition53UnionPartialTrajectory
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (molecules : Definition53DisjointMoleculePair N ell)
    (z0 : Definition51FullConfiguration d N) :
    RawTrajectory d
      (Fintype.card (Definition51SubsetLabel molecules.unionParticleSet)) :=
  (definition51PartialDynamicsCertificate truncated.partialDynamics
    molecules.unionParticleSet
    (definition51RestrictConfiguration molecules.unionParticleSet z0)).trajectory

/-- The product `H_{p(M)}(t) H_{p(M')}(t)`, restricted to the union and
canonically enumerated.  Cross-block pre-collisions are ignored by this
trajectory because it is built from Definition 5.1(3)'s composed flow. -/
def definition53ComposedUnionTrajectory
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (molecules : Definition53DisjointMoleculePair N ell)
    (z0 : Definition51FullConfiguration d N) :
    RawTrajectory d
      (Fintype.card (Definition51SubsetLabel molecules.unionParticleSet)) :=
  fun t => definition51SubsetConfigurationEquiv d molecules.unionParticleSet
    (definition51RestrictConfiguration molecules.unionParticleSet
      (definition51AmbientComposedPartialFlowMap truncated.partialDynamics
        molecules.composedSubsets t z0))

/-! ## Definition 5.3(2) -/

/-- `M not~ M'`: throughout the one-layer interval, the truncated partial
dynamics on `p(M) union p(M')` has no collision between a particle of `M` and
a particle of `M'`.

The paper says “atom in `p(M)`”; since `p(M)` is explicitly a particle set,
the quantified objects here are its physical particle labels. -/
def Definition53NoCrossCollision
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (molecules : Definition53DisjointMoleculePair N ell)
    (z0 : Definition51FullConfiguration d N) : Prop :=
  ∀ (time : ℝ≥0), time ∈ Set.Icc 0 tau →
    ∀ (first : Definition51SubsetLabel molecules.first.particleSet)
      (second : Definition51SubsetLabel molecules.second.particleSet),
      ¬ ParticlePairCollisionAt epsilon
        (definition53UnionPartialTrajectory truncated molecules z0) time
        (distinctParticlePair
          (molecules.unionLabelEquivFin
            (molecules.firstLabelInUnion first))
          (molecules.unionLabelEquivFin
            (molecules.secondLabelInUnion second)) (by
              apply molecules.unionLabelEquivFin.injective.ne
              exact molecules.firstLabelInUnion_ne_secondLabelInUnion _ _))

/-- Definition 5.3(2)'s real-valued indicator. -/
noncomputable def definition53NoCrossCollisionIndicator
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (molecules : Definition53DisjointMoleculePair N ell)
    (z0 : Definition51FullConfiguration d N) : ℝ := by
  classical
  exact if Definition53NoCrossCollision truncated molecules z0 then 1 else 0

@[simp]
theorem definition53NoCrossCollisionIndicator_eq_one_iff
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (molecules : Definition53DisjointMoleculePair N ell)
    (z0 : Definition51FullConfiguration d N) :
    definition53NoCrossCollisionIndicator truncated molecules z0 = 1 ↔
      Definition53NoCrossCollision truncated molecules z0 := by
  classical
  simp [definition53NoCrossCollisionIndicator]

/-! ## The absolute composed history required by Definition 5.3(3) -/

/-- The complete context for the edge-level indicators.

The two reduction witnesses are exactly the well-definedness prerequisite in
the final sentence of Definition 5.3.  The absolute trajectory supplies the
history `gamma|_[0,t_*]` on which Definition 4.3's `Pro` is evaluated.  Its
agreement field is the explicit bridge to the elapsed-time composition from
Definition 5.1(3). -/
structure Definition53InteractionContext
    (d N ell : ℕ) (epsilon : ℝ) (tau : ℝ≥0) (Lambda Gamma : ℕ)
    (rule : Definition51ModifiedEvolutionRule d N epsilon) where
  truncated : Definition53TruncatedPartialDynamicsRealization
    d N epsilon tau Lambda Gamma rule
  molecules : Definition53DisjointMoleculePair N ell
  initialConfiguration : Definition51FullConfiguration d N
  firstReduction : Definition53MoleculeReductionWitness truncated
    molecules.first initialConfiguration
  secondReduction : Definition53MoleculeReductionWitness truncated
    molecules.second initialConfiguration
  absoluteComposedTrajectory : RawTrajectory d
    (Fintype.card
      (Definition51SubsetLabel molecules.unionParticleSet))
  absoluteComposedAdmissible :
    AdmissibleTrajectory epsilon absoluteComposedTrajectory
  agreesWithElapsedComposition : ∀ elapsed : ℝ≥0,
    elapsed ∈ Set.Icc 0 tau →
      absoluteComposedTrajectory
          (definition53AbsoluteTime ell tau elapsed) =
        definition53ComposedUnionTrajectory truncated molecules
          initialConfiguration elapsed

namespace Definition53InteractionContext

/-- The exact absolute prefix of the composed partial trajectory supplied to
the Definition-4.3 governing property at elapsed time `t`. -/
def composedHistory
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (context : Definition53InteractionContext
      d N ell epsilon tau Lambda Gamma rule)
    (elapsed : ℝ≥0) :
    AdmissibleHistory d
      (Fintype.card
        (Definition51SubsetLabel context.molecules.unionParticleSet))
      epsilon (definition53AbsoluteTime ell tau elapsed) :=
  admissibleHistoryOfTrajectory context.absoluteComposedTrajectory
    context.absoluteComposedAdmissible
    (definition53AbsoluteTime ell tau elapsed)

/-- The linear piece represented by an edge of the first molecule. -/
def firstEdgePiece
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (context : Definition53InteractionContext
      d N ell epsilon tau Lambda Gamma rule)
    (edge : context.molecules.first.data.incidence.Edge) :=
  (context.firstReduction.reduction.segmentPieceEquiv
    (context.molecules.first.data.incidence.maximalOvSegmentOf edge)).1

/-- The linear piece represented by an edge of the second molecule. -/
def secondEdgePiece
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (context : Definition53InteractionContext
      d N ell epsilon tau Lambda Gamma rule)
    (edge : context.molecules.second.data.incidence.Edge) :=
  (context.secondReduction.reduction.segmentPieceEquiv
    (context.molecules.second.data.incidence.maximalOvSegmentOf edge)).1

/-- The first edge piece follows the canonical particle line containing its
edge. -/
theorem firstEdgePiece_particle
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (context : Definition53InteractionContext
      d N ell epsilon tau Lambda Gamma rule)
    (edge : context.molecules.first.data.incidence.Edge) :
    (context.firstEdgePiece edge).particle =
      context.molecules.first.edgeParticle edge :=
  context.firstReduction.particleLines edge

/-- The second edge piece follows the canonical particle line containing its
edge. -/
theorem secondEdgePiece_particle
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (context : Definition53InteractionContext
      d N ell epsilon tau Lambda Gamma rule)
    (edge : context.molecules.second.data.incidence.Edge) :
    (context.secondEdgePiece edge).particle =
      context.molecules.second.edgeParticle edge :=
  context.secondReduction.particleLines edge

end Definition53InteractionContext

/-! ## Definition 5.3(3a): no overlap -/

/-- The two selected edge pieces enter a pre-collisional configuration at
elapsed time `time` under the composed partial dynamics.

Membership in both exact linear-piece carriers prevents a pre-collision of
the same two physical particles during unrelated edge segments from being
misattributed to `e` and `e'`. -/
def Definition53EdgePrecollisionAt
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (context : Definition53InteractionContext
      d N ell epsilon tau Lambda Gamma rule)
    (firstEdge : context.molecules.first.data.incidence.Edge)
    (secondEdge : context.molecules.second.data.incidence.Edge)
    (time : ℝ≥0) : Prop :=
  time ∈ Set.Icc 0 tau ∧
    time ∈ (context.firstEdgePiece firstEdge).times ∧
    time ∈ (context.secondEdgePiece secondEdge).times ∧
    ParticlePairPrecollisionalAt epsilon
      (definition53ComposedUnionTrajectory context.truncated
        context.molecules context.initialConfiguration)
      time (context.molecules.edgeParticlePair firstEdge secondEdge)

/-- A first pre-collisional time of the two selected edge pieces.

This is an auxiliary notion for the first-event arguments in the proof of
Lemma 5.5.  Definition 5.3(3b) itself only requires some pre-collisional time
and does not assume that the relevant time set has a minimum. -/
def Definition53FirstEdgePrecollisionAt
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (context : Definition53InteractionContext
      d N ell epsilon tau Lambda Gamma rule)
    (firstEdge : context.molecules.first.data.incidence.Edge)
    (secondEdge : context.molecules.second.data.incidence.Edge)
    (time : ℝ≥0) : Prop :=
  Definition53EdgePrecollisionAt context firstEdge secondEdge time ∧
    ∀ earlier : ℝ≥0,
      Definition53EdgePrecollisionAt context firstEdge secondEdge earlier →
      time ≤ earlier

/-- A first edge-precollision time is unique. -/
theorem definition53FirstEdgePrecollisionAt_unique
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {context : Definition53InteractionContext
      d N ell epsilon tau Lambda Gamma rule}
    {firstEdge : context.molecules.first.data.incidence.Edge}
    {secondEdge : context.molecules.second.data.incidence.Edge}
    {firstTime secondTime : ℝ≥0}
    (hfirst : Definition53FirstEdgePrecollisionAt context
      firstEdge secondEdge firstTime)
    (hsecond : Definition53FirstEdgePrecollisionAt context
      firstEdge secondEdge secondTime) :
    firstTime = secondTime :=
  le_antisymm (hfirst.2 secondTime hsecond.1)
    (hsecond.2 firstTime hfirst.1)

/-- Definition 5.3(3a): the two edge pieces never enter a pre-collisional
configuration under the composed partial dynamics. -/
def Definition53NoOverlap
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (context : Definition53InteractionContext
      d N ell epsilon tau Lambda Gamma rule)
    (firstEdge : context.molecules.first.data.incidence.Edge)
    (secondEdge : context.molecules.second.data.incidence.Edge) : Prop :=
  ∀ time : ℝ≥0,
    ¬ Definition53EdgePrecollisionAt context firstEdge secondEdge time

/-! ## Definition 5.3(3b): truncated overlap -/

/-- Definition 4.3's Boolean evaluated on the correct composed absolute
history and on the physical particles containing the two edges. -/
def definition53ComposedGoverningValue
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (context : Definition53InteractionContext
      d N ell epsilon tau Lambda Gamma rule)
    (firstEdge : context.molecules.first.data.incidence.Edge)
    (secondEdge : context.molecules.second.data.incidence.Edge)
    (elapsed : ℝ≥0) : Bool :=
  definition43GoverningProperty context.truncated.reading
    ((context.truncated.truncationContext
      context.molecules.unionParticleSet).toDefinition43TruncationContext)
    (definition53AbsoluteTime ell tau elapsed)
    (context.composedHistory elapsed)
    (context.molecules.edgeParticlePair firstEdge secondEdge)

/-- The governing value above is exactly the selected Definition-5.1 rule on
the union particle set, evaluated on the same composed history. -/
theorem definition53ComposedGoverningValue_eq_rule
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (context : Definition53InteractionContext
      d N ell epsilon tau Lambda Gamma rule)
    (firstEdge : context.molecules.first.data.incidence.Edge)
    (secondEdge : context.molecules.second.data.incidence.Edge)
    (elapsed : ℝ≥0) :
    definition53ComposedGoverningValue context firstEdge secondEdge elapsed =
      rule context.molecules.unionParticleSet
        (definition53AbsoluteTime ell tau elapsed)
        (context.composedHistory elapsed)
        (context.molecules.edgeParticlePair firstEdge secondEdge) := by
  rw [context.truncated.rule_eq_truncated]
  rfl

/-- Definition 5.3(3b): the edge pieces enter a pre-collisional configuration
at some `t_*`, but the union-particle truncated governing property is false on
the composed history through the corresponding absolute time.

No first-time or minimum condition is folded into this source predicate. -/
def Definition53TruncatedOverlap
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (context : Definition53InteractionContext
      d N ell epsilon tau Lambda Gamma rule)
    (firstEdge : context.molecules.first.data.incidence.Edge)
    (secondEdge : context.molecules.second.data.incidence.Edge) : Prop :=
  ∃ time : ℝ≥0,
    Definition53EdgePrecollisionAt context firstEdge secondEdge time ∧
      definition53ComposedGoverningValue context firstEdge secondEdge time = false

/-! ## Definition 5.3(3), its indicator, and the two exact subcases -/

/-- `(M,e) not~ (M',e')`: either no edge overlap occurs, or an overlap is
rejected by Definition 4.3's governing property. -/
def Definition53EdgeNoninteraction
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (context : Definition53InteractionContext
      d N ell epsilon tau Lambda Gamma rule)
    (firstEdge : context.molecules.first.data.incidence.Edge)
    (secondEdge : context.molecules.second.data.incidence.Edge) : Prop :=
  Definition53NoOverlap context firstEdge secondEdge ∨
    Definition53TruncatedOverlap context firstEdge secondEdge

/-- The no-overlap and truncated-overlap subcases are disjoint. -/
theorem definition53NoOverlap_not_truncatedOverlap
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {context : Definition53InteractionContext
      d N ell epsilon tau Lambda Gamma rule}
    {firstEdge : context.molecules.first.data.incidence.Edge}
    {secondEdge : context.molecules.second.data.incidence.Edge}
    (hno : Definition53NoOverlap context firstEdge secondEdge) :
    ¬ Definition53TruncatedOverlap context firstEdge secondEdge := by
  rintro ⟨time, hfirst, _⟩
  exact hno time hfirst

/-- Definition 5.3(3)'s real-valued indicator. -/
noncomputable def definition53EdgeNoninteractionIndicator
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (context : Definition53InteractionContext
      d N ell epsilon tau Lambda Gamma rule)
    (firstEdge : context.molecules.first.data.incidence.Edge)
    (secondEdge : context.molecules.second.data.incidence.Edge) : ℝ := by
  classical
  exact if Definition53EdgeNoninteraction context firstEdge secondEdge
    then 1 else 0

@[simp]
theorem definition53EdgeNoninteractionIndicator_eq_one_iff
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (context : Definition53InteractionContext
      d N ell epsilon tau Lambda Gamma rule)
    (firstEdge : context.molecules.first.data.incidence.Edge)
    (secondEdge : context.molecules.second.data.incidence.Edge) :
    definition53EdgeNoninteractionIndicator context firstEdge secondEdge = 1 ↔
      Definition53EdgeNoninteraction context firstEdge secondEdge := by
  classical
  simp [definition53EdgeNoninteractionIndicator]

@[simp]
theorem definition53EdgeNoninteractionIndicator_eq_zero_iff
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (context : Definition53InteractionContext
      d N ell epsilon tau Lambda Gamma rule)
    (firstEdge : context.molecules.first.data.incidence.Edge)
    (secondEdge : context.molecules.second.data.incidence.Edge) :
    definition53EdgeNoninteractionIndicator context firstEdge secondEdge = 0 ↔
      ¬ Definition53EdgeNoninteraction context firstEdge secondEdge := by
  classical
  simp [definition53EdgeNoninteractionIndicator]

/-- Remark 5.4's opposite interaction indicator, defined as the logical
complement of edge noninteraction. -/
noncomputable def definition53EdgeInteractionIndicator
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (context : Definition53InteractionContext
      d N ell epsilon tau Lambda Gamma rule)
    (firstEdge : context.molecules.first.data.incidence.Edge)
    (secondEdge : context.molecules.second.data.incidence.Edge) : ℝ := by
  classical
  exact if Definition53EdgeNoninteraction context firstEdge secondEdge
    then 0 else 1

/-- Exact complementarity of the two edge indicators. -/
theorem definition53EdgeInteractionIndicator_eq_one_sub
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (context : Definition53InteractionContext
      d N ell epsilon tau Lambda Gamma rule)
    (firstEdge : context.molecules.first.data.incidence.Edge)
    (secondEdge : context.molecules.second.data.incidence.Edge) :
    definition53EdgeInteractionIndicator context firstEdge secondEdge =
      1 - definition53EdgeNoninteractionIndicator context firstEdge secondEdge := by
  classical
  by_cases h : Definition53EdgeNoninteraction context firstEdge secondEdge <;>
    simp [definition53EdgeInteractionIndicator,
      definition53EdgeNoninteractionIndicator, h]

/-! ## Remark 5.4's comparison with natural overlap -/

/-- The natural edge-overlap event: the two selected linear pieces enter a
pre-collisional configuration at some time.  Unlike Definition 5.3(3), this
predicate does not test the truncated governing property. -/
def Definition53NaturalEdgeOverlap
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (context : Definition53InteractionContext
      d N ell epsilon tau Lambda Gamma rule)
    (firstEdge : context.molecules.first.data.incidence.Edge)
    (secondEdge : context.molecules.second.data.incidence.Edge) : Prop :=
  ∃ time : ℝ≥0,
    Definition53EdgePrecollisionAt context firstEdge secondEdge time

/-- The opposite relation `(M,e) ~ (M',e')` from Remark 5.4. -/
def Definition53EdgeInteraction
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (context : Definition53InteractionContext
      d N ell epsilon tau Lambda Gamma rule)
    (firstEdge : context.molecules.first.data.incidence.Edge)
    (secondEdge : context.molecules.second.data.incidence.Edge) : Prop :=
  ¬ Definition53EdgeNoninteraction context firstEdge secondEdge

/-- Remark 5.4: Definition-5.3 interaction is more restrictive than natural
overlap. -/
theorem Definition53EdgeInteraction.naturalOverlap
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {context : Definition53InteractionContext
      d N ell epsilon tau Lambda Gamma rule}
    {firstEdge : context.molecules.first.data.incidence.Edge}
    {secondEdge : context.molecules.second.data.incidence.Edge}
    (interaction : Definition53EdgeInteraction context firstEdge secondEdge) :
    Definition53NaturalEdgeOverlap context firstEdge secondEdge := by
  by_contra hnoNatural
  apply interaction
  left
  intro time hprecollision
  exact hnoNatural ⟨time, hprecollision⟩

/-- The real-valued indicator of the natural edge-overlap event. -/
noncomputable def definition53NaturalEdgeOverlapIndicator
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (context : Definition53InteractionContext
      d N ell epsilon tau Lambda Gamma rule)
    (firstEdge : context.molecules.first.data.incidence.Edge)
    (secondEdge : context.molecules.second.data.incidence.Edge) : ℝ := by
  classical
  exact if Definition53NaturalEdgeOverlap context firstEdge secondEdge
    then 1 else 0

@[simp]
theorem definition53NaturalEdgeOverlapIndicator_eq_one_iff
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (context : Definition53InteractionContext
      d N ell epsilon tau Lambda Gamma rule)
    (firstEdge : context.molecules.first.data.incidence.Edge)
    (secondEdge : context.molecules.second.data.incidence.Edge) :
    definition53NaturalEdgeOverlapIndicator context firstEdge secondEdge = 1 ↔
      Definition53NaturalEdgeOverlap context firstEdge secondEdge := by
  classical
  simp [definition53NaturalEdgeOverlapIndicator]

@[simp]
theorem definition53EdgeInteractionIndicator_eq_one_iff
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (context : Definition53InteractionContext
      d N ell epsilon tau Lambda Gamma rule)
    (firstEdge : context.molecules.first.data.incidence.Edge)
    (secondEdge : context.molecules.second.data.incidence.Edge) :
    definition53EdgeInteractionIndicator context firstEdge secondEdge = 1 ↔
      Definition53EdgeInteraction context firstEdge secondEdge := by
  classical
  simp [definition53EdgeInteractionIndicator, Definition53EdgeInteraction]

/-- Remark 5.4's pointwise indicator bound. -/
theorem definition53EdgeInteractionIndicator_le_naturalOverlapIndicator
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (context : Definition53InteractionContext
      d N ell epsilon tau Lambda Gamma rule)
    (firstEdge : context.molecules.first.data.incidence.Edge)
    (secondEdge : context.molecules.second.data.incidence.Edge) :
    definition53EdgeInteractionIndicator context firstEdge secondEdge ≤
      definition53NaturalEdgeOverlapIndicator context firstEdge secondEdge := by
  classical
  by_cases hnoninteraction :
      Definition53EdgeNoninteraction context firstEdge secondEdge
  · simp only [definition53EdgeInteractionIndicator,
      definition53NaturalEdgeOverlapIndicator, hnoninteraction, if_true]
    positivity
  · have hinteraction :
        Definition53EdgeInteraction context firstEdge secondEdge :=
      hnoninteraction
    have hoverlap := hinteraction.naturalOverlap
    simp [definition53EdgeInteractionIndicator,
      definition53NaturalEdgeOverlapIndicator, hnoninteraction, hoverlap]

end

end Boltzmann.HardSphere
