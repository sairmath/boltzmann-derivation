module

public import Boltzmann.Molecule.Definition317GeometricPrefixCollisionEmbedding
public import Boltzmann.HardSphere.Section4ComponentCapsEmbedding
public import Boltzmann.Molecule.Section5ActualReductionCollisionGate
public import Boltzmann.HardSphere.Section4ActualTruncationGateAgreement
public import Boltzmann.HardSphere.Section5CausalReplayGoverningNaturality

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition317GeometricPrefixTruncatedGate
open Classical Boltzmann.HardSphere Boltzmann.Combinatorics
open Definition317GeometricPrefixCollisionEmbedding
open scoped NNReal
noncomputable section

/-- An arbitrary genuine relative prefix and its next-atom gate obey the
original particle/rank truncation test whenever the ambient source has its
original component caps. The proof uses a spanning multigraph edge embedding,
not uniqueness or descendant closure of the completed subset. -/
theorem finiteHistoryGate_of_geometricPrefix
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau query : ℝ≥0}
    (wf : data.WellFormed) (labels : NormalizedLineLabeling data.incidence)
    {Lambda Gamma : ℕ}
    (caps : (data.incidence.lineCollisionGraph wf.atomsHaveTwoBottomPorts).Section4ComponentCaps Lambda Gamma)
    {gamma : RawTrajectory d data.incidence.lineCount}
    (regular : RegularTrajectoryOn epsilon gamma query)
    {completed : AtomSubmolecule data}
    (geometry : Definition317GeometricPrefix (epsilon := epsilon) tau labels
      (restrictTrajectory gamma query) completed)
    (pair : DistinctParticlePair data.incidence.lineCount)
    (gate : MoleculePrescribedGate data labels completed pair) :
    regular.section4FiniteHistoryPairGate .particleLineCount Lambda Gamma pair := by
  letI := regular.strictPastCollisionOccurrenceFintype
  obtain ⟨edges, endpoints⟩ := augmentedStrictCollisionEmbedding wf labels regular.admissible geometry pair gate
  rcases pair with ⟨rawPair, distinct⟩
  induction rawPair using Sym2.inductionOn with
  | _ first second =>
      let graph := @strictCollisionEventGraph d data.incidence.lineCount epsilon gamma query inferInstance
      let target := data.incidence.lineCollisionGraph wf.atomsHaveTwoBottomPorts
      have mapEndpoints (edge) : target.endpoints (edges edge) =
          Sym2.map labels.symm ((graph.insertEdge first second).endpoints edge) := by
        have read := (endpoints edge).2
        cases edge with
        | none =>
            change Sym2.map labels (target.endpoints (edges none)) = Sym2.mk first second at read
            change target.endpoints (edges none) = Sym2.map labels.symm (Sym2.mk first second)
            rw [← read]
            simp [Sym2.map_map]
        | some event =>
            change Sym2.map labels (target.endpoints (edges (some event))) = event.1.particlePair at read
            change target.endpoints (edges (some event)) = Sym2.map labels.symm event.1.particlePair
            rw [← read]
            simp [Sym2.map_map]
      have after := FiniteUndirectedMultigraph.section4ComponentCaps_of_embedding
        (graph.insertEdge first second) target labels.symm edges mapEndpoints caps
      have accepted := section4ComponentCaps_gate_of_insert graph Lambda Gamma first second after
      exact (section4UnlayeredGraphGate_iso_iff regular.strictPastCollisionEventGraphIso
        .particleLineCount Lambda Gamma first second).mp accepted

/-- On the SAME actual T certificate, geometric acceptance plus physical
precollision forces the actual collision. Ambient source caps are consumed
through the literal original finite-history gate; no ungated Footnote-7
condition or target collision/gate equivalence is supplied. -/
theorem collision_of_geometricPrefix
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau query : ℝ≥0}
    (wf : data.WellFormed) (labels : NormalizedLineLabeling data.incidence)
    {Lambda Gamma : ℕ}
    (caps : (data.incidence.lineCollisionGraph wf.atomsHaveTwoBottomPorts).Section4ComponentCaps Lambda Gamma)
    {initial : Configuration d data.incidence.lineCount}
    (source : ModifiedDynamicsCertificate epsilon
      (section4CausalHistoryGoverning .particleLineCount Lambda Gamma) initial)
    (regular : RegularTrajectoryOn epsilon source.trajectory query)
    {completed : AtomSubmolecule data}
    (geometry : Definition317GeometricPrefix (epsilon := epsilon) tau labels
      (restrictTrajectory source.trajectory query) completed)
    (pair : DistinctParticlePair data.incidence.lineCount)
    (gate : MoleculePrescribedGate data labels completed pair)
    (precollision : ParticlePairPrecollisionalAt epsilon source.trajectory query pair) :
    ParticlePairCollisionAt epsilon source.trajectory query pair := by
  apply (source.collision_iff_enabled query pair).mpr
  refine ⟨precollision, ?_⟩
  rw [section4CausalHistoryGoverning_eq_true_iff]
  apply (section4CausalHistoryGate_iff_regular regular .particleLineCount Lambda Gamma _ rfl pair).mpr
  exact finiteHistoryGate_of_geometricPrefix wf labels caps regular geometry pair gate

/-- The arbitrary geometric gate is read back to the genuine reduction's
actual strict-completed gate on a precollisional pair of the same T source.
This does not equate the two completed atom subsets. -/
theorem completedBeforeGate_of_geometricPrefix
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau query : ℝ≥0}
    {Lambda Gamma : ℕ} {initial : Configuration d data.incidence.lineCount}
    (source : ModifiedDynamicsCertificate epsilon
      (section4CausalHistoryGoverning .particleLineCount Lambda Gamma) initial)
    (r : AssociatedTopologicalReduction data epsilon source.trajectory tau)
    (caps : (data.incidence.lineCollisionGraph r.moleculeWellFormed.atomsHaveTwoBottomPorts).Section4ComponentCaps Lambda Gamma)
    (regular : RegularTrajectoryOn epsilon source.trajectory query)
    (bounded : query ≤ associatedTransportTime data tau)
    {completed : AtomSubmolecule data}
    (geometry : Definition317GeometricPrefix (epsilon := epsilon) tau r.lineParticleEquiv
      (restrictTrajectory source.trajectory query) completed)
    (pair : DistinctParticlePair data.incidence.lineCount)
    (gate : MoleculePrescribedGate data r.lineParticleEquiv completed pair)
    (precollision : ParticlePairPrecollisionalAt epsilon source.trajectory query pair) :
    MoleculePrescribedGate data r.lineParticleEquiv (r.completedBefore query) pair :=
  ((r.section5_particlePairCollision_iff_completedBeforeGate query bounded pair).mp
    (collision_of_geometricPrefix r.moleculeWellFormed r.lineParticleEquiv caps source regular geometry pair gate precollision)).2


private def strictGraphIso_of_conjugate
    {d N N' : ℕ} {epsilon : ℝ} {query : ℝ≥0}
    {gamma : RawTrajectory d N} {delta : RawTrajectory d N'}
    {particles : Fin N ≃ Fin N'}
    (same : TrajectoryConjugate gamma delta particles)
    (regular : RegularTrajectoryOn epsilon gamma query)
    (regular' : RegularTrajectoryOn epsilon delta query) :
    @FiniteUndirectedMultigraphIso _ _ _ _ inferInstance
      regular.strictPastCollisionOccurrenceFintype inferInstance
      regular'.strictPastCollisionOccurrenceFintype
      (@strictCollisionEventGraph d N epsilon gamma query regular.strictPastCollisionOccurrenceFintype)
      (@strictCollisionEventGraph d N' epsilon delta query regular'.strictPastCollisionOccurrenceFintype) := by
  letI := regular.strictPastCollisionOccurrenceFintype
  letI := regular'.strictPastCollisionOccurrenceFintype
  refine { vertexEquiv := particles
           edgeEquiv := Equiv.subtypeEquiv (same.collisionOccurrenceEquiv epsilon) (fun _ => Iff.rfl)
           endpoints_map := ?_ }
  intro event
  obtain ⟨first, second, normal, collision⟩ := event.1.collisionAt
  have transported := (same.collisionAtPair_iff epsilon event.1.time first second normal).mp collision
  change ((same.collisionOccurrenceEquiv epsilon) event.1).particlePair =
    Sym2.map particles event.1.particlePair
  rw [((same.collisionOccurrenceEquiv epsilon) event.1).particlePair_eq_of_collisionAtPair transported,
    event.1.particlePair_eq_of_collisionAtPair collision, Sym2.map_mk]

private theorem finiteHistoryPairGate_conjugate
    {d N N' : ℕ} {epsilon : ℝ} {query : ℝ≥0}
    {gamma : RawTrajectory d N} {delta : RawTrajectory d N'}
    {particles : Fin N ≃ Fin N'}
    (same : TrajectoryConjugate gamma delta particles)
    (regular : RegularTrajectoryOn epsilon gamma query)
    (regular' : RegularTrajectoryOn epsilon delta query)
    (Lambda Gamma : ℕ) (pair : DistinctParticlePair N)
    (accepted : regular.section4FiniteHistoryPairGate .particleLineCount Lambda Gamma pair) :
    regular'.section4FiniteHistoryPairGate .particleLineCount Lambda Gamma
      (distinctLabelPairCongr particles pair) := by
  letI := regular.strictPastCollisionOccurrenceFintype
  letI := regular'.strictPastCollisionOccurrenceFintype
  rcases pair with ⟨raw, distinct⟩
  induction raw using Sym2.inductionOn with
  | _ first second =>
      have original := (section4UnlayeredGraphGate_iso_iff regular.strictPastCollisionEventGraphIso
        .particleLineCount Lambda Gamma first second).mpr accepted
      have moved := (section4UnlayeredGraphGate_iso_iff
        (strictGraphIso_of_conjugate same regular regular')
        .particleLineCount Lambda Gamma first second).mp original
      exact (section4UnlayeredGraphGate_iso_iff regular'.strictPastCollisionEventGraphIso
        .particleLineCount Lambda Gamma (particles first) (particles second)).mp moved

/-- The same reverse gate for the ACTUAL Alexander T certificate in its
native subset-particle chart. The only trajectory relation is the literal
all-particle coordinate equivalence; both the finite-history gate and the
collision are transported through it. -/
theorem collision_of_geometricPrefix_of_conjugate
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau query : ℝ≥0}
    (wf : data.WellFormed) (labels : NormalizedLineLabeling data.incidence)
    {Lambda Gamma : ℕ}
    (caps : (data.incidence.lineCollisionGraph wf.atomsHaveTwoBottomPorts).Section4ComponentCaps Lambda Gamma)
    {gamma : RawTrajectory d data.incidence.lineCount} {initial : Configuration d N}
    (source : ModifiedDynamicsCertificate epsilon
      (alexanderTruncatedHistoryGoverningProperty Lambda Gamma) initial)
    {particles : Fin data.incidence.lineCount ≃ Fin N}
    (same : TrajectoryConjugate gamma source.trajectory particles)
    (regular : RegularTrajectoryOn epsilon gamma query)
    {completed : AtomSubmolecule data}
    (geometry : Definition317GeometricPrefix (epsilon := epsilon) tau labels
      (restrictTrajectory gamma query) completed)
    (pair : DistinctParticlePair data.incidence.lineCount)
    (gate : MoleculePrescribedGate data labels completed pair)
    (precollision : ParticlePairPrecollisionalAt epsilon gamma query pair) :
    ParticlePairCollisionAt epsilon gamma query pair := by
  let regular' := same.section5_regularTrajectoryOn_map regular
  have finiteGate := finiteHistoryPairGate_conjugate same regular regular' Lambda Gamma pair
    (finiteHistoryGate_of_geometricPrefix wf labels caps regular geometry pair gate)
  have nativeGate : alexanderTruncatedHistoryGoverningProperty Lambda Gamma query
      (admissibleHistoryOfTrajectory source.trajectory source.admissible query)
      (distinctLabelPairCongr particles pair) = true := by
    rw [← section4CausalHistoryGoverning_eq_alexander_of_regular regular' Lambda Gamma]
    exact (section4CausalHistoryGoverning_actual_iff regular' .particleLineCount Lambda Gamma _).mpr finiteGate
  have actual := (source.collision_iff_enabled query (distinctLabelPairCongr particles pair)).mpr
    ⟨(same.particlePairPrecollisionalAt_iff epsilon query pair).mp precollision, nativeGate⟩
  obtain ⟨first, second, normal, pairEq, collision⟩ := actual
  refine ⟨particles.symm first, particles.symm second, normal, ?_, ?_⟩
  · have pulled := congrArg (Sym2.map particles.symm) pairEq
    simpa [Sym2.map_map] using pulled
  · have back := (same.collisionAtPair_iff epsilon query
      (particles.symm first) (particles.symm second) normal).mpr
    rw [particles.apply_symm_apply, particles.apply_symm_apply] at back
    exact back collision

/-- Native subset-chart consumption of the reverse geometric gate, read
back to the SAME genuine source reduction's strict-completed atom set. -/
theorem completedBeforeGate_of_geometricPrefix_of_conjugate
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau query : ℝ≥0}
    {Lambda Gamma : ℕ} {gamma : RawTrajectory d data.incidence.lineCount}
    {initial : Configuration d N}
    (source : ModifiedDynamicsCertificate epsilon
      (alexanderTruncatedHistoryGoverningProperty Lambda Gamma) initial)
    {particles : Fin data.incidence.lineCount ≃ Fin N}
    (same : TrajectoryConjugate gamma source.trajectory particles)
    (r : AssociatedTopologicalReduction data epsilon gamma tau)
    (caps : (data.incidence.lineCollisionGraph r.moleculeWellFormed.atomsHaveTwoBottomPorts).Section4ComponentCaps Lambda Gamma)
    (regular : RegularTrajectoryOn epsilon gamma query)
    (bounded : query ≤ associatedTransportTime data tau)
    {completed : AtomSubmolecule data}
    (geometry : Definition317GeometricPrefix (epsilon := epsilon) tau r.lineParticleEquiv
      (restrictTrajectory gamma query) completed)
    (pair : DistinctParticlePair data.incidence.lineCount)
    (gate : MoleculePrescribedGate data r.lineParticleEquiv completed pair)
    (precollision : ParticlePairPrecollisionalAt epsilon gamma query pair) :
    MoleculePrescribedGate data r.lineParticleEquiv (r.completedBefore query) pair :=
  ((r.section5_particlePairCollision_iff_completedBeforeGate query bounded pair).mp
    (collision_of_geometricPrefix_of_conjugate r.moleculeWellFormed r.lineParticleEquiv
      caps source same regular geometry pair gate precollision)).2

end
end Boltzmann.Molecule.Definition317GeometricPrefixTruncatedGate
