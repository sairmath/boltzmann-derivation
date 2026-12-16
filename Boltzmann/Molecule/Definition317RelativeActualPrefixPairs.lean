module

public import Boltzmann.Molecule.Definition317RelativeActualPrefixEvents
public import Boltzmann.Molecule.Definition317RelativePrefixPairs
public import Boltzmann.Molecule.AssociatedReductionLineParticleEquiv

/-!
# The arbitrary-prefix event map preserves original physical endpoints

The matched actual original atom and the retained ambient candidate atom
have the same physical unordered particle pair, through each reduction's
actual labeling. This follows from exact event times, collision rigidity,
and the proved incidence readers. It is not an assumed matching square
and does not imply that repeated-pair ambient atoms are identical.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition317RelativeActualPrefixPairs
open Classical Boltzmann.HardSphere Definition317RelativePrefixEvents
open Definition317RelativeActualPrefixEvents Definition317RelativePrefixPairs
open scoped NNReal
noncomputable section

private theorem actual_event_pair
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {gamma : RawTrajectory d data.incidence.lineCount}
    (whole : AssociatedTopologicalReduction data epsilon gamma tau)
    (atom : data.incidence.CollisionAtom) :
    (whole.events.collisionEquiv atom).particlePair =
      Sym2.map whole.lineParticleEquiv
        (data.incidence.lineEndpoints whole.moleculeWellFormed.atomsHaveTwoBottomPorts atom.1) := by
  let pair := data.incidence.bottomPortPair whole.moleculeWellFormed.atomsHaveTwoBottomPorts atom.1
  have participates (port : data.incidence.Port) (member : port ∈ data.incidence.bottomPortsAt atom.1) :
      ParticleParticipatesInCollisionAt epsilon gamma (whole.events.collisionEquiv atom).time
        (whole.lineParticleEquiv (data.incidence.lineOfEdge (data.incidence.portEdge port))) := by
    have touch := whole.collision_incidence atom
      (data.incidence.maximalOvSegmentOf (data.incidence.portEdge port)) .bottom
      ⟨data.incidence.portEdge port, data.incidence.mem_maximalOvSegmentOf _,
        RawIncidence.edgeAtAtomOnBottom_portEdge member⟩
    have participant := touch.2
    rw [whole.segmentPiece_particle_eq_lineParticle] at participant
    exact participant
  obtain ⟨firstPartner, firstNormal, firstCollision⟩ := participates pair.first pair.first_mem
  obtain ⟨secondPartner, secondNormal, secondCollision⟩ := participates pair.second pair.second_mem
  have different : whole.lineParticleEquiv (data.incidence.lineOfEdge (data.incidence.portEdge pair.first)) ≠
      whole.lineParticleEquiv (data.incidence.lineOfEdge (data.incidence.portEdge pair.second)) :=
    fun equal => pair.lineOfPortEdge_ne whole.moleculeWellFormed.linePathWellFormed
      (whole.lineParticleEquiv.injective equal)
  rcases firstCollision.eq_or_swap secondCollision with same | swapped
  · exact (different same.1).elim
  · have collision : CollisionAtPair epsilon gamma (whole.events.collisionEquiv atom).time
        (whole.lineParticleEquiv (data.incidence.lineOfEdge (data.incidence.portEdge pair.first)))
        (whole.lineParticleEquiv (data.incidence.lineOfEdge (data.incidence.portEdge pair.second))) firstNormal := by
      simpa only [swapped.2] using firstCollision
    rw [CollisionOccurrenceOn.particlePair_eq_of_collisionAtPair _ collision]
    simp only [RawIncidence.lineEndpoints, Sym2.map_mk, pair]

/-- The exact arbitrary-candidate-to-actual-atom event bijection preserves
original physical endpoints through the respective actual labels. The
labels need not be assumed equal, and repeated pairs are not collapsed
into an assertion that their ambient atoms agree. -/
theorem atomEquivActualCompleted_physicalEndpoints
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau query : ℝ≥0}
    {labels : NormalizedLineLabeling ambient.incidence}
    {gamma : RawTrajectory d ambient.incidence.lineCount}
    (admissible : AdmissibleTrajectory epsilon gamma)
    {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
      (historyFreeContinuation (restrictTrajectory gamma query)) tau query}
    {completed : AtomSubmolecule ambient}
    (relative : CompletedPrescribedCandidateSubmoleculeRealization labels candidate completed)
    (whole : AssociatedTopologicalReduction ambient epsilon gamma tau)
    (onlyC : ambient.IsCMolecule) (bounded : query ≤ associatedTransportTime ambient tau)
    (atom : RetainedSubmoleculeAtom ambient completed) :
    Sym2.map whole.lineParticleEquiv
        (ambient.incidence.lineEndpoints whole.moleculeWellFormed.atomsHaveTwoBottomPorts
          (atomEquivActualCompleted admissible relative whole onlyC bounded atom).1) =
      Sym2.map labels (ambient.incidence.lineEndpoints
        relative.submoleculeRealization.ambientWellFormed.atomsHaveTwoBottomPorts atom.1) := by
  let mapped := atomEquivActualCompleted admissible relative whole onlyC bounded atom
  let fullEvent := whole.events.collisionEquiv ⟨mapped.1, onlyC mapped.1⟩
  let strictEvent := atomEquivStrictPast admissible relative atom
  have fullClock : fullEvent.time = whole.events.eventTime mapped.1 :=
    (whole.events.collision_time ⟨mapped.1, onlyC mapped.1⟩).symm
  have sameTime : fullEvent.time = strictEvent.1.time :=
    fullClock.trans ((atomEquivActualCompleted_time admissible relative whole onlyC bounded atom).trans
      (atomEquivStrictPast_time admissible relative atom).symm)
  have samePair : fullEvent.particlePair = strictEvent.1.particlePair := by
    obtain ⟨first, second, normal, collision⟩ := strictEvent.1.collisionAt
    have fullCollision : CollisionAtPair epsilon gamma fullEvent.time first second normal := by
      rw [sameTime]
      exact collision
    rw [fullEvent.particlePair_eq_of_collisionAtPair fullCollision,
      strictEvent.1.particlePair_eq_of_collisionAtPair collision]
  exact (actual_event_pair whole ⟨mapped.1, onlyC mapped.1⟩).symm.trans
    (samePair.trans (atomEquivStrictPast_particlePair_eq_ambient relative admissible atom))

end
end Boltzmann.Molecule.Definition317RelativeActualPrefixPairs
