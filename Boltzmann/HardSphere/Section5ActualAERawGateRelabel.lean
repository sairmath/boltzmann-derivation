module

public import Boltzmann.HardSphere.Section5ActualAEInteractions
public import Boltzmann.Molecule.AssociatedReductionIsoTransport

/-!
# Physical reindexing of the actual interaction truncation Boolean

The exact raw regular-extension formula used by Chapter 5 interactions
is invariant under bijective physical particle coordinates. Its extension
witnesses are transported in both directions, including the false fallback
when no regular extension exists. The existing physical collision-event
equivalence and component graph-gate isomorphism theorem are reused.
No rule-equivariance boundary, selected-flow identity or future estimate
is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE
open Classical Boltzmann.Molecule Boltzmann.Combinatorics
open scoped NNReal
noncomputable section

private theorem regular_conjugate
    {d K N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d K}
    {delta : RawTrajectory d N} {particles : Fin K ≃ Fin N}
    (same : TrajectoryConjugate gamma delta particles) {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query) :
    RegularTrajectoryOn epsilon delta query := by
  refine ⟨same.admissibleTrajectory_map regular.admissible, ?_⟩
  have times : collisionTimesUpTo epsilon gamma query =
      collisionTimesUpTo epsilon delta query := by
    ext time
    exact and_congr (same.collisionAt_iff epsilon time) Iff.rfl
  rw [← times]
  exact regular.collisionTimesFinite

private theorem finiteHistoryGate_conjugate
    {d K N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d K}
    {delta : RawTrajectory d N} {particles : Fin K ≃ Fin N}
    (same : TrajectoryConjugate gamma delta particles) {query : ℝ≥0}
    (firstRegular : RegularTrajectoryOn epsilon gamma query)
    (secondRegular : RegularTrajectoryOn epsilon delta query)
    (Lambda Gamma : ℕ) (first second : Fin K) :
    firstRegular.section4FiniteHistoryGate .particleLineCount Lambda Gamma first second ↔
      secondRegular.section4FiniteHistoryGate .particleLineCount Lambda Gamma
        (particles first) (particles second) := by
  letI := firstRegular.strictPastCollisionOccurrenceFintype
  letI := secondRegular.strictPastCollisionOccurrenceFintype
  let events :
      {event : CollisionOccurrenceOn epsilon gamma query // event.time < query} ≃
        {event : CollisionOccurrenceOn epsilon delta query // event.time < query} :=
    Equiv.subtypeEquiv (same.collisionOccurrenceEquiv epsilon) (fun _ => Iff.rfl)
  let physical : FiniteUndirectedMultigraphIso
      (@strictCollisionEventGraph d K epsilon gamma query inferInstance)
      (@strictCollisionEventGraph d N epsilon delta query inferInstance) := {
    vertexEquiv := particles
    edgeEquiv := events
    endpoints_map := by
      intro event
      obtain ⟨i, j, normal, collision⟩ := event.1.collisionAt
      have targetCollision := (same.collisionAtPair_iff epsilon event.1.time i j normal).mp collision
      change (events event).1.particlePair = Sym2.map particles event.1.particlePair
      rw [(events event).1.particlePair_eq_of_collisionAtPair targetCollision,
        event.1.particlePair_eq_of_collisionAtPair collision, Sym2.map_mk] }
  let comparison := firstRegular.strictPastCollisionEventGraphIso.symm.trans
    (physical.trans secondRegular.strictPastCollisionEventGraphIso)
  exact section4UnlayeredGraphGate_iso_iff comparison
    .particleLineCount Lambda Gamma first second

private theorem finiteHistoryPairGate_conjugate
    {d K N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d K}
    {delta : RawTrajectory d N} {particles : Fin K ≃ Fin N}
    (same : TrajectoryConjugate gamma delta particles) {query : ℝ≥0}
    (firstRegular : RegularTrajectoryOn epsilon gamma query)
    (secondRegular : RegularTrajectoryOn epsilon delta query)
    (Lambda Gamma : ℕ) (pair : DistinctParticlePair K) :
    firstRegular.section4FiniteHistoryPairGate .particleLineCount Lambda Gamma pair ↔
      secondRegular.section4FiniteHistoryPairGate .particleLineCount Lambda Gamma
        (distinctLabelPairCongr particles pair) := by
  rcases pair with ⟨pair, different⟩
  revert different
  refine Sym2.inductionOn pair ?_
  intro first second different
  exact finiteHistoryGate_conjugate same firstRegular secondRegular Lambda Gamma first second

private theorem rawGate_true_conjugate
    {d K N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d K}
    {delta : RawTrajectory d N} {particles : Fin K ≃ Fin N}
    (same : TrajectoryConjugate gamma delta particles)
    (Lambda Gamma : ℕ) (query : ℝ≥0) (pair : DistinctParticlePair K)
    (enabled : rawCausalGoverningValue (epsilon := epsilon) Lambda Gamma gamma query pair = true) :
    rawCausalGoverningValue (epsilon := epsilon) Lambda Gamma delta query
      (distinctLabelPairCongr particles pair) = true := by
  simp only [rawCausalGoverningValue, decide_eq_true_eq] at enabled ⊢
  obtain ⟨candidate, regular, history, gate⟩ := enabled
  let moved : RawTrajectory d N := fun time particle => candidate time (particles.symm particle)
  have conjugate : TrajectoryConjugate candidate moved particles := by
    intro time particle
    simp only [moved, Equiv.symm_apply_apply]
  let targetRegular := regular_conjugate conjugate regular
  refine ⟨moved, targetRegular, ?_,
    (finiteHistoryPairGate_conjugate conjugate regular targetRegular Lambda Gamma pair).mp gate⟩
  funext time particle
  have actual := congrFun (congrFun history time) (particles.symm particle)
  change candidate time.1 (particles.symm particle) = delta time.1 particle
  have physical := same time.1 (particles.symm particle)
  rw [Equiv.apply_symm_apply] at physical
  exact actual.trans physical

/-- The EXACT raw Boolean in the actual Definition 5.3 interaction is
preserved under physical particle conjugation, for every raw prefix and
query, including nonregular-extension fallback and time zero. -/
theorem rawCausalGoverningValue_conjugate
    {d K N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d K}
    {delta : RawTrajectory d N} {particles : Fin K ≃ Fin N}
    (same : TrajectoryConjugate gamma delta particles)
    (Lambda Gamma : ℕ) (query : ℝ≥0) (pair : DistinctParticlePair K) :
    rawCausalGoverningValue (epsilon := epsilon) Lambda Gamma gamma query pair =
      rawCausalGoverningValue (epsilon := epsilon) Lambda Gamma delta query
        (distinctLabelPairCongr particles pair) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · exact rawGate_true_conjugate same Lambda Gamma query pair
  · intro enabled
    have result := rawGate_true_conjugate same.symm Lambda Gamma query
      (distinctLabelPairCongr particles pair) enabled
    have inverse : distinctLabelPairCongr particles.symm
        (distinctLabelPairCongr particles pair) = pair := by
      apply Subtype.ext
      simp only [distinctLabelPairCongr_coe, Sym2.map_map, Equiv.symm_comp_self]
      exact congrFun Sym2.map_id pair.1
    rwa [inverse] at result

end
end Boltzmann.HardSphere.Section5ActualAE
