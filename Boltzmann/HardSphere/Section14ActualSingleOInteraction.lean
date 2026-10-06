module

public import Boltzmann.HardSphere.Section14ActualAtomFreeBody
public import Boltzmann.HardSphere.Section5TopologicalInteractions

/-!
# The actual truncation test between the two single-line O clusters

The two genuine selected one-particle partial trajectories are free on
one original physical-input conull set. Their literal composed union
therefore has a globally regular free extension with an empty strict-past
collision graph. The original particle-count gate costs exactly two
lines, as supplied by the original cap. No contact or fixed-fiber trace
of an ambient AE assertion is taken.

The resulting producer is consumed in the original Definition 5.3
interaction: its truncation alternative vanishes and the interaction is
exactly the existence of an original edge precollision. Both actual
piece carriers and the original closed contact window are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section14ActualSingleOInteraction

open Classical MeasureTheory Boltzmann.Molecule Section5ActualAE
open scoped NNReal

noncomputable section

private theorem ae_singleParticle_moleculeFree
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (M : Definition53OneLayerCMolecule N ell)
    [Subsingleton M.data.incidence.Line] :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (query : ℝ≥0) (line : M.data.incidence.Line),
        moleculePartialTrajectory hd positive Lambda Gamma M initial query
            (Identity.equivFin line) =
          Kinetic.freeTransport (query : ℝ) (initial (M.particleLabel line)) := by
  letI : Subsingleton (Fin M.data.incidence.lineCount) :=
    ⟨fun first second => (Identity.equivFin (kind := CarrierKind.line)).symm.injective
      (Subsingleton.elim _ _)⟩
  letI : Subsingleton (Fin (Fintype.card (Definition51SubsetLabel M.particleSet))) :=
    ⟨fun first second => M.lineToSubsetIndexEquiv.symm.injective (Subsingleton.elim _ _)⟩
  filter_upwards [ae_allSubset_certificates hd positive Lambda Gamma]
    with initial certificates
  obtain ⟨certificate, selected, _regular⟩ := certificates M.particleSet
  have subsetFree (query : ℝ≥0) : certificate.trajectory query =
      configurationFreeTransport (query : ℝ)
        (definition51SubsetConfigurationEquiv d M.particleSet
          (definition51RestrictConfiguration M.particleSet initial)) := by
    funext particle
    apply certificate.particle_eq_freeTransport_initial_of_no_prior_collision
    intro time _ collision
    obtain ⟨other, _, event⟩ := collision
    exact event.discontinuities.distinct (Subsingleton.elim _ _)
  have partialFree (query : ℝ≥0) :
      moleculePartialTrajectory hd positive Lambda Gamma M initial query =
        configurationFreeTransport (query : ℝ)
          (moleculePartialTrajectory hd positive Lambda Gamma M initial 0) := by
    rw [moleculePartialTrajectory_zero]
    unfold moleculePartialTrajectory
    rw [← selected, subsetFree]
    rfl
  intro query line
  rw [partialFree]
  exact congrArg (Kinetic.freeTransport (query : ℝ))
    (moleculePartialTrajectory_zero_line hd positive Lambda Gamma M initial line)

private theorem free_noCollision {d k : ℕ} (epsilon : ℝ)
    (initial : Configuration d k) (query : ℝ≥0) :
    ¬ CollisionAt epsilon
      (fun s particle => Kinetic.freeTransport (s : ℝ) (initial particle)) query := by
  rintro ⟨first, _second, _normal, collision⟩
  apply collision.discontinuities.first
  exact continuousAt_const

private theorem free_regular {d k : ℕ} (epsilon : ℝ)
    (initial : Configuration d k) (query : ℝ≥0) :
    RegularTrajectoryOn epsilon
      (fun s particle => Kinetic.freeTransport (s : ℝ) (initial particle)) query := by
  have velocityContinuous : ∀ particle : Fin k,
      Continuous (trajectoryVelocity
        (fun s particle => Kinetic.freeTransport (s : ℝ) (initial particle)) particle) :=
    fun _ => continuous_const
  have empty : velocityDiscontinuityTimes
      (fun s particle => Kinetic.freeTransport (s : ℝ) (initial particle)) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro time ⟨particle, discontinuous⟩
    exact discontinuous (velocityContinuous particle).continuousAt
  refine ⟨{
    piecewiseAffine := ?_
    positionContinuous := ?_
    velocityLeftContinuous := fun particle _ =>
      (velocityContinuous particle).continuousAt.continuousWithinAt
    discontinuityTimesDiscrete := ?_
    collisionLaw := ?_ }, ?_⟩
  · intro particle
    refine ⟨∅, Set.finite_empty.isDiscrete, ?_⟩
    intro firstTime secondTime _ _
    exact ⟨(initial particle).1, (initial particle).2,
      fun _ _ => rfl, fun _ _ => rfl⟩
  · intro particle
    change Continuous (fun s : ℝ≥0 => (initial particle).1 + (s : ℝ) • (initial particle).2)
    fun_prop
  · rw [empty]
    exact Set.finite_empty.isDiscrete
  · intro time member
    rw [empty] at member
    exact False.elim member
  · apply Set.finite_empty.subset
    rintro time ⟨collision, _⟩
    exact (free_noCollision epsilon initial time collision).elim

private theorem free_pairGate {d k : ℕ} (epsilon : ℝ)
    (initial : Configuration d k) (query : ℝ≥0) (Lambda Gamma : ℕ)
    (cap : 2 ≤ Lambda) (first second : Fin k) (different : first ≠ second) :
    (free_regular epsilon initial query).section4FiniteHistoryPairGate
      .particleLineCount Lambda Gamma (distinctParticlePair first second different) := by
  let regular := free_regular epsilon initial query
  have empty : regular.strictPastCollisionTimeFinset = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro time member
    exact free_noCollision epsilon initial time
      (regular.mem_strictPastCollisionTimeFinset.mp member).1
  have lengthZero : regular.strictPastCollisionOrderedPairs.length = 0 := by
    rw [regular.strictPastCollisionOrderedPairs_length]
    simp only [RegularTrajectoryOn.strictPastCollisionCount, empty, Finset.card_empty]
  letI : IsEmpty (Fin regular.strictPastCollisionOrderedPairs.length) :=
    ⟨fun index => by have bound := index.isLt; omega⟩
  exact (section4UnlayeredGraphGate_empty_iff
    (orderedPhysicalCollisionWordGraph regular.strictPastCollisionOrderedPairs)
    .particleLineCount Lambda Gamma first second different).mpr cap

/-- The actual composed-prefix particle-count gate is true at every
query between two single-line clusters, on the original input volume. -/
theorem ae_singleParticlePair_governingValue
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (cap : 2 ≤ Lambda)
    (molecules : Definition53DisjointMoleculePair N ell)
    [Subsingleton molecules.first.data.incidence.Line]
    [Subsingleton molecules.second.data.incidence.Line] :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (query : ℝ≥0) (firstEdge : molecules.first.data.incidence.Edge)
        (secondEdge : molecules.second.data.incidence.Edge),
        rawCausalGoverningValue (epsilon := epsilon) Lambda Gamma
          (composedUnionTrajectory hd positive Lambda Gamma molecules initial)
          query (molecules.edgeParticlePair firstEdge secondEdge) = true := by
  filter_upwards [ae_singleParticle_moleculeFree hd positive Lambda Gamma molecules.first,
    ae_singleParticle_moleculeFree hd positive Lambda Gamma molecules.second]
    with initial firstFree secondFree
  let start : Configuration d (Fintype.card (Definition51SubsetLabel molecules.unionParticleSet)) :=
    fun particle => initial (molecules.unionLabelEquivFin.symm particle).1
  have composedFree : composedUnionTrajectory hd positive Lambda Gamma molecules initial =
      fun (s : ℝ≥0) particle => Kinetic.freeTransport (s : ℝ) (start particle) := by
    funext time particle
    obtain ⟨label, rfl⟩ := molecules.unionLabelEquivFin.surjective particle
    rcases Finset.mem_union.mp label.2 with firstMember | secondMember
    · obtain ⟨line, lineEq⟩ := molecules.first.lineLabelEquiv.surjective ⟨label.1, firstMember⟩
      let edge := (molecules.first.wellFormed.lineEndWellFormed.bottomEndOf line).1
      have same : molecules.unionLabelEquivFin label = molecules.firstEdgeParticle edge := by
        change molecules.unionLabelEquivFin label = molecules.unionLabelEquivFin _
        apply congrArg molecules.unionLabelEquivFin
        apply Subtype.ext
        change label.1 = (molecules.first.lineLabelEquiv
          (molecules.first.data.incidence.lineOfEdge edge)).1
        dsimp only [edge]
        rw [molecules.first.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf, lineEq]
      rw [same, composedUnionTrajectory_firstEdgeParticle]
      simpa only [Definition53OneLayerCMolecule.edgeParticle, edge,
        molecules.first.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf,
        start, ← same, Equiv.symm_apply_apply, Definition53OneLayerCMolecule.particleLabel,
        lineEq] using firstFree time line
    · obtain ⟨line, lineEq⟩ := molecules.second.lineLabelEquiv.surjective ⟨label.1, secondMember⟩
      let edge := (molecules.second.wellFormed.lineEndWellFormed.bottomEndOf line).1
      have same : molecules.unionLabelEquivFin label = molecules.secondEdgeParticle edge := by
        change molecules.unionLabelEquivFin label = molecules.unionLabelEquivFin _
        apply congrArg molecules.unionLabelEquivFin
        apply Subtype.ext
        change label.1 = (molecules.second.lineLabelEquiv
          (molecules.second.data.incidence.lineOfEdge edge)).1
        dsimp only [edge]
        rw [molecules.second.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf, lineEq]
      rw [same, composedUnionTrajectory_secondEdgeParticle]
      simpa only [Definition53OneLayerCMolecule.edgeParticle, edge,
        molecules.second.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf,
        start, ← same, Equiv.symm_apply_apply, Definition53OneLayerCMolecule.particleLabel,
        lineEq] using secondFree time line
  intro query firstEdge secondEdge
  rw [composedFree]
  apply decide_eq_true_eq.mpr
  refine ⟨_, free_regular epsilon start query, rfl, ?_⟩
  exact free_pairGate epsilon start query Lambda Gamma cap _ _ _

/-- The preceding genuine gate producer removes the truncation
alternative in the SAME original edge-interaction event. -/
theorem ae_singleParticlePair_edgeInteraction_iff
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (cap : 2 ≤ Lambda) (tau : ℝ≥0)
    (molecules : Definition53DisjointMoleculePair N ell)
    [Subsingleton molecules.first.data.incidence.Line]
    [Subsingleton molecules.second.data.incidence.Line] :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (context : Topological.EdgeContext hd positive Lambda Gamma tau molecules initial)
        (firstEdge : molecules.first.data.incidence.Edge)
        (secondEdge : molecules.second.data.incidence.Edge),
        Topological.EdgeInteraction context firstEdge secondEdge ↔
          ∃ query, Topological.EdgePrecollisionAt context firstEdge secondEdge query := by
  filter_upwards [ae_singleParticlePair_governingValue hd positive Lambda Gamma cap molecules]
    with initial gates
  intro context firstEdge secondEdge
  constructor
  · exact Topological.EdgeInteraction.naturalOverlap
  · rintro ⟨query, contact⟩ (none | ⟨time, _contact, truncated⟩)
    · exact none query contact
    · rw [gates time firstEdge secondEdge] at truncated
      exact Bool.noConfusion truncated

end
end Boltzmann.HardSphere.Section14ActualSingleOInteraction
