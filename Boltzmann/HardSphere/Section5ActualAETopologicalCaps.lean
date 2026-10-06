module

public import Boltzmann.HardSphere.Section5ActualAETopologicalEvent
public import Boltzmann.HardSphere.AlexanderTruncatedUnconditionalBound
public import Boltzmann.HardSphere.AlexanderPhysicalReductionGate
public import Boltzmann.HardSphere.Section4ActualCapAgreement
public import Boltzmann.HardSphere.Section4ActualTruncationGateAgreement
public import Boltzmann.HardSphere.AssociatedReductionIsoAssembly
public import Boltzmann.HardSphere.AlexanderSourceComponentGate
public import Boltzmann.Molecule.CanonicalComponentRestrictionAllRecovery

/-!
# Original component caps on actual topological molecule events

A genuine C-reduction is compared to the SAME actual truncated trajectory
through its literal particle chart. Its closed collision carrier is matched
to an incoming observation of that trajectory, using the actual discrete
right gap when the endpoint collides. The physical word and its component
bounds are constructed from the truncated certificate. No terminal-free,
Footnote 7, initial nonoverlap, molecule uniqueness or total oracle is used.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Combinatorics
open scoped NNReal
noncomputable section

private def closedIncomingEquiv {d K L : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d K} {delta : RawTrajectory d L} {horizon observation : ℝ≥0}
    {labels : Fin K ≃ Fin L} (same : TrajectoryConjugate gamma delta labels)
    (exactTimes : ∀ time, CollisionAt epsilon delta time →
      (time < observation ↔ time ≤ horizon)) :
    CollisionOccurrenceOn epsilon gamma horizon ≃ AlexanderIncomingCollisionTime epsilon delta observation :=
  Equiv.subtypeEquivRight fun time => by
    constructor
    · rintro ⟨window, collision⟩
      have transported := (same.collisionAt_iff epsilon time).mp collision
      exact ⟨transported, (exactTimes time transported).mpr window.2⟩
    · rintro ⟨collision, before⟩
      exact ⟨⟨zero_le, (exactTimes time collision).mp before⟩,
        (same.collisionAt_iff epsilon time).mpr collision⟩

private def reductionIncomingGraphIso {d L : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d data.incidence.lineCount} {delta : RawTrajectory d L} {tau observation : ℝ≥0}
    (r : AssociatedTopologicalReduction data epsilon gamma tau)
    {labels : Fin data.incidence.lineCount ≃ Fin L} (same : TrajectoryConjugate gamma delta labels)
    (exactTimes : ∀ time, CollisionAt epsilon delta time →
      (time < observation ↔ time ≤ associatedTransportTime data tau))
    [Fintype (AlexanderIncomingCollisionTime epsilon delta observation)] :
    FiniteUndirectedMultigraphIso
      (data.incidence.cCollisionLineGraph r.moleculeWellFormed.atomsHaveTwoBottomPorts)
      (alexanderIncomingCollisionGraph epsilon delta observation) where
  vertexEquiv := r.lineParticleEquiv.trans labels
  edgeEquiv := r.events.collisionEquiv.trans (closedIncomingEquiv same exactTimes)
  endpoints_map := by
    intro atom
    let pair := data.incidence.bottomPortPair r.moleculeWellFormed.atomsHaveTwoBottomPorts atom.1
    let presentation := RawIncidence.Definition73AtomBranchPresentation.ofBottomPortPair
      r.moleculeWellFormed.linePathWellFormed pair
    obtain ⟨normal, collision⟩ := r.exists_collisionAtPair_incomingPieceParticles presentation atom.2
    have actual : CollisionAtPair epsilon gamma (r.events.eventTime atom.1)
        (r.lineParticleEquiv (data.incidence.lineOfEdge (data.incidence.portEdge pair.first)))
        (r.lineParticleEquiv (data.incidence.lineOfEdge (data.incidence.portEdge pair.second))) normal := by
      simpa only [r.segmentPiece_particle_eq_lineParticle, AssociatedTopologicalReduction.lineParticleEquiv_apply,
        presentation, RawIncidence.Definition73AtomBranchPresentation.ofBottomPortPair]
        using collision
    have moved := (same.collisionAtPair_iff epsilon (r.events.eventTime atom.1) _ _ normal).mp actual
    rw [r.events.collision_time] at moved
    rw [alexanderIncomingCollisionGraph_endpoints _ moved]
    simp only [RawIncidence.cCollisionLineGraph, RawIncidence.lineEndpoints, Sym2.map_mk,
      Equiv.trans_apply, pair]

/-- Any genuine C-reduction of the same physical truncated path has the
original component caps. The trajectory conjugacy retains exact particles
and is the concrete coordinate change, never a flow-equality assumption. -/
theorem topologicalReduction_componentCaps_of_truncated
    {d L : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {Lambda Gamma : ℕ} {initial : Configuration d L}
    (certificate : ModifiedDynamicsCertificate epsilon
      (alexanderTruncatedHistoryGoverningProperty Lambda Gamma) initial)
    (capPositive : 1 ≤ Lambda) {gamma : RawTrajectory d data.incidence.lineCount}
    (r : AssociatedTopologicalReduction data epsilon gamma tau) (onlyC : data.IsCMolecule)
    {labels : Fin data.incidence.lineCount ≃ Fin L} (same : TrajectoryConjugate gamma certificate.trajectory labels) :
    (data.incidence.lineCollisionGraph r.moleculeWellFormed.atomsHaveTwoBottomPorts).Section4ComponentCaps
      Lambda Gamma := by
  obtain ⟨observation, _after, exactTimes⟩ :=
    certificate.admissible.alexander_exists_incomingEventHorizon (associatedTransportTime data tau)
  obtain ⟨word, actual, bounded, _length⟩ :=
    certificate.exists_truncatedWord_with_cluster_bounds capPositive observation
  letI : Fintype (AlexanderIncomingCollisionTime epsilon certificate.trajectory observation) :=
    Fintype.ofEquiv (AlexanderCollisionWordEdge word) actual.exists_eventEquiv.choose
  let comparison := (onlyC.cCollisionLineGraphIsoLineCollisionGraph
    r.moleculeWellFormed.atomsHaveTwoBottomPorts).symm.trans
      ((reductionIncomingGraphIso r same exactTimes).trans actual.incomingCollisionGraphIso.symm)
  have source : AlexanderTruncatedGraphInvariant
      (data.incidence.lineCollisionGraph r.moleculeWellFormed.atomsHaveTwoBottomPorts) Lambda Gamma := by
    intro line
    obtain ⟨size, rank⟩ := bounded (comparison.vertexEquiv line)
    rw [← alexanderClusterParticles_card_eq_of_iso comparison line] at size
    rw [← alexanderClusterExcess_eq_of_iso comparison line] at rank
    exact ⟨size, rank⟩
  simpa only [FiniteUndirectedMultigraph.Section4ComponentCaps, AlexanderTruncatedGraphInvariant,
    alexanderClusterExcess_eq_circuitRank, alexanderClusterParticles, Fintype.card_subtype] using source

/-- The graph cap statement is exactly the original molecule component
particle number and integer recollision bound, including isolated lines. -/
theorem originalComponentBounds_of_componentCaps {data : MoleculeData}
    (wf : data.WellFormed) (onlyC : data.IsCMolecule) {Lambda Gamma : ℕ}
    (caps : (data.incidence.lineCollisionGraph wf.atomsHaveTwoBottomPorts).Section4ComponentCaps
      Lambda Gamma) (component : data.incidence.MoleculeComponent) :
    data.incidence.moleculeComponentParticleLineNumber wf.lineEndWellFormed component ≤ Lambda ∧
      data.incidence.moleculeComponentRecollisionNumber wf.bondOrientation component ≤ (Gamma : ℤ) := by
  obtain ⟨line, rfl⟩ := data.incidence.moleculeComponentOfLine_surjective wf.linePathWellFormed component
  obtain ⟨size, rank⟩ := caps line
  rw [wf.moleculeComponentRecollisionNumber_componentOfLine_eq_lineGraphRank]
  refine ⟨?_, rank⟩
  unfold RawIncidence.moleculeComponentParticleLineNumber
  rw [data.incidence.alexander_componentLines_eq_clusterParticles wf.linePathWellFormed
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts onlyC]
  simpa only [alexanderClusterParticles, Fintype.card_subtype] using size

/-- ONE full-input conull set gives caps for EVERY body event, molecule,
physical layer and duration. The actual finite subset certificate is chosen
internally, and its trajectory chart is read back by definition. -/
theorem ae_allTopologicalMolecules_componentCaps {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (Lambda Gamma : ℕ) (capPositive : 1 ≤ Lambda) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (ell : ℕ) (M : Definition53OneLayerCMolecule N ell) (tau : ℝ≥0),
        actualTopologicalMoleculeEvent hd positive Lambda Gamma tau M initial →
        (M.data.incidence.lineCollisionGraph M.wellFormed.atomsHaveTwoBottomPorts).Section4ComponentCaps
          Lambda Gamma := by
  filter_upwards [ae_allSubsetInitials_good (N := N) positive] with initial good
  intro ell M tau event
  obtain ⟨witness⟩ := event
  let input := definition51SubsetConfigurationEquiv d M.particleSet
    (definition51RestrictConfiguration M.particleSet initial)
  let realization := alexanderTruncatedHistoryRegularRealization
    (N := Fintype.card (Definition51SubsetLabel M.particleSet)) hd positive Lambda Gamma
  let certificate := realization.certificate input (good.2 M.particleSet)
  have chosen : certificate.trajectory = subsetRawTrajectory hd positive Lambda Gamma M.particleSet
      (definition51RestrictConfiguration M.particleSet initial) := by
    unfold subsetRawTrajectory subsetRealization
    rw [section4Causal_trajectory_eq_alexanderTruncated]
    exact (realization.extendTrajectory_eq_certificate (fun point _ => point) (good.2 M.particleSet)).symm
  have same : TrajectoryConjugate
      (moleculePartialTrajectory hd positive Lambda Gamma M initial)
      certificate.trajectory M.lineToSubsetIndexEquiv := by
    intro time particle
    change subsetRawTrajectory hd positive Lambda Gamma M.particleSet
      (definition51RestrictConfiguration M.particleSet initial) time
      (M.lineToSubsetIndexEquiv particle) = certificate.trajectory time (M.lineToSubsetIndexEquiv particle)
    rw [chosen]
  exact topologicalReduction_componentCaps_of_truncated certificate capPositive
    witness.reduction M.isCMolecule same

/-- The original paper's component particle counts and integer recollision
bounds on that SAME conull set, without a unique-reduction-class premise. -/
theorem ae_allTopologicalMolecules_originalComponentBounds {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (Lambda Gamma : ℕ) (capPositive : 1 ≤ Lambda) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (ell : ℕ) (M : Definition53OneLayerCMolecule N ell) (tau : ℝ≥0),
        actualTopologicalMoleculeEvent hd positive Lambda Gamma tau M initial →
        ∀ component : M.data.incidence.MoleculeComponent,
          M.data.incidence.moleculeComponentParticleLineNumber M.wellFormed.lineEndWellFormed component ≤ Lambda ∧
            M.data.incidence.moleculeComponentRecollisionNumber M.wellFormed.bondOrientation component ≤ (Gamma : ℤ) := by
  filter_upwards [ae_allTopologicalMolecules_componentCaps (N := N) hd positive Lambda Gamma capPositive]
    with initial caps
  intro ell M tau event component
  exact originalComponentBounds_of_componentCaps M.wellFormed M.isCMolecule
    (caps ell M tau event) component

end
end Boltzmann.HardSphere.Section5ActualAE
