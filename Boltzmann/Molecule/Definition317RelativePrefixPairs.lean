module

public import Boltzmann.Molecule.Definition317RelativePrefixEvents

/-!
# Original ambient particle pairs of arbitrary geometric prefix events

The relative line realization agrees with the induced port/edge maps.
Consequently each retained ORIGINAL ambient atom's two bottom particles
are exactly those of its actual strict-past collision. This derives the
physical pair from incidence, retaining repeated pairs and original atom
identities. It does not assert uniqueness of the relative embedding.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition317RelativePrefixPairs
open Classical Boltzmann.HardSphere Definition317RelativePrefixEvents
open scoped NNReal
noncomputable section

variable {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau query : ℝ≥0}
variable {labels : NormalizedLineLabeling ambient.incidence}
variable {gamma : RawTrajectory d ambient.incidence.lineCount}
variable {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
  (historyFreeContinuation (restrictTrajectory gamma query)) tau query}
variable {completed : AtomSubmolecule ambient}
variable (relative : CompletedPrescribedCandidateSubmoleculeRealization labels candidate completed)

private theorem pieceParticle_eq_label (edge : candidate.data.incidence.Edge) :
    (candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf edge)).1.particle =
      labels (relative.lineRealization.lineEquiv (candidate.data.incidence.lineOfEdge edge)) := by
  have first := candidate.isCMolecule.orientedCSkeletonEdge_firstEdge
    candidate.reduction.moleculeWellFormed.linePathWellFormed
    (candidate.data.incidence.maximalOvSegmentOf edge)
  have representative : candidate.isCMolecule.cSkeletonEdgeRepresentative
      (candidate.data.incidence.maximalOvSegmentOf edge) = edge :=
    candidate.isCMolecule.cSkeletonEdgeEquivEdge.apply_symm_apply edge
  have agreement := relative.lineRealization.particleLabel_map
    (candidate.data.incidence.maximalOvSegmentOf edge)
  rw [first, representative] at agreement
  exact agreement

private theorem mapped_port_particle (port : RetainedSubmoleculePort ambient completed) :
    (candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf
      (candidate.data.incidence.portEdge (relative.submoleculeRealization.portEquiv port)))).1.particle =
      labels (ambient.incidence.lineOfEdge (ambient.incidence.portEdge port.1)) := by
  rw [pieceParticle_eq_label relative, relative.submoleculeRealization.portEdge_map]
  change labels (relative.lineRealization.lineEquiv
    (relative.submoleculeRealization.edgeEquiv port.edge).line.1) = _
  rw [relative.atomIncidentLine_map, relative.submoleculeRealization.lineOfEdge_map]
  rfl

private theorem participates
    (atom : RetainedSubmoleculeAtom ambient completed)
    (port : ambient.incidence.Port) (member : port ∈ ambient.incidence.bottomPortsAt atom.1) :
    ParticleParticipatesInCollisionAt epsilon
      (historyFreeContinuation (restrictTrajectory gamma query))
      (candidate.reduction.events.collisionEquiv
        ⟨relative.submoleculeRealization.atomEquiv atom, candidate.isCMolecule _⟩).time
      (labels (ambient.incidence.lineOfEdge (ambient.incidence.portEdge port))) := by
  have atAtom := (ambient.incidence.mem_bottomPortsAt atom.1 port).mp member
  let retained : RetainedSubmoleculePort ambient completed := ⟨port, by rw [atAtom.1]; exact atom.2⟩
  let mappedPort := relative.submoleculeRealization.portEquiv retained
  have atomName : candidate.data.incidence.portAtom mappedPort = relative.submoleculeRealization.atomEquiv atom := by
    rw [relative.submoleculeRealization.portAtom_map]
    apply congrArg relative.submoleculeRealization.atomEquiv
    exact Subtype.ext atAtom.1
  have sideName : candidate.data.incidence.portSide mappedPort = .bottom :=
    (relative.submoleculeRealization.portSide_map retained).trans atAtom.2
  have incidence : candidate.data.incidence.EdgeAtAtomOnSide
      (relative.submoleculeRealization.atomEquiv atom) .bottom (candidate.data.incidence.portEdge mappedPort) := by
    rw [candidate.data.incidence.edgeAtAtomOnSide_iff]
    exact ⟨mappedPort, atomName, sideName, rfl⟩
  have touch := candidate.reduction.collision_incidence
    ⟨relative.submoleculeRealization.atomEquiv atom, candidate.isCMolecule _⟩
    (candidate.data.incidence.maximalOvSegmentOf (candidate.data.incidence.portEdge mappedPort)) .bottom
    ⟨candidate.data.incidence.portEdge mappedPort,
      candidate.data.incidence.mem_maximalOvSegmentOf (candidate.data.incidence.portEdge mappedPort), incidence⟩
  have participant := touch.2
  rw [mapped_port_particle relative retained] at participant
  exact participant

/-- The exact strict-past occurrence of ANY relative geometric embedding
has the original retained AMBIENT atom's physical bottom-particle pair.
The equality is derived through actual port/edge/line maps, not stipulated
by a physical-pair compatibility hypothesis. -/
theorem atomEquivStrictPast_particlePair_eq_ambient
    (admissible : AdmissibleTrajectory epsilon gamma)
    (atom : RetainedSubmoleculeAtom ambient completed) :
    (atomEquivStrictPast admissible relative atom).1.particlePair =
      Sym2.map labels (ambient.incidence.lineEndpoints
        relative.submoleculeRealization.ambientWellFormed.atomsHaveTwoBottomPorts atom.1) := by
  rw [atomEquivStrictPast_particlePair]
  let pair := ambient.incidence.bottomPortPair
    relative.submoleculeRealization.ambientWellFormed.atomsHaveTwoBottomPorts atom.1
  obtain ⟨firstPartner, firstNormal, firstCollision⟩ := participates relative atom pair.first pair.first_mem
  obtain ⟨secondPartner, secondNormal, secondCollision⟩ := participates relative atom pair.second pair.second_mem
  have different : labels (ambient.incidence.lineOfEdge (ambient.incidence.portEdge pair.first)) ≠
      labels (ambient.incidence.lineOfEdge (ambient.incidence.portEdge pair.second)) :=
    fun equal => pair.lineOfPortEdge_ne relative.submoleculeRealization.ambientWellFormed.linePathWellFormed
      (labels.injective equal)
  rcases firstCollision.eq_or_swap secondCollision with same | swapped
  · exact (different same.1).elim
  · have collision : CollisionAtPair epsilon (historyFreeContinuation (restrictTrajectory gamma query))
        (candidate.reduction.events.collisionEquiv
          ⟨relative.submoleculeRealization.atomEquiv atom, candidate.isCMolecule _⟩).time
        (labels (ambient.incidence.lineOfEdge (ambient.incidence.portEdge pair.first)))
        (labels (ambient.incidence.lineOfEdge (ambient.incidence.portEdge pair.second))) firstNormal := by
      simpa only [swapped.2] using firstCollision
    rw [CollisionOccurrenceOn.particlePair_eq_of_collisionAtPair _ collision]
    simp only [RawIncidence.lineEndpoints, Sym2.map_mk, pair]

end
end Boltzmann.Molecule.Definition317RelativePrefixPairs
