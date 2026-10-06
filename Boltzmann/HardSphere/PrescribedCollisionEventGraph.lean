module

public import Boltzmann.HardSphere.TruncatedDynamics
public import Boltzmann.Molecule.CMoleculeCSkeleton
public import Boltzmann.Molecule.LineCollisionGraph
public import Boltzmann.Combinatorics.FiniteMultigraphIso

/-!
# The closed physical collision-event graph of a prescribed reduction

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and Remark 3.9,
printed pages 27--28; Definition 3.17 and Footnote 6, page 30; and
Definition 4.3, page 35. The complete corresponding source passages were
read with the incoming-value and closed-terminal conventions retained.

The vertices below are the original physical `Fin N` labels. The edge
identities are the actual collision occurrences in the CLOSED interval
`[0,terminal]`, including a terminal collision when present. An unordered
pair is extracted from an actual collision witness; exactly-two-particle
rigidity makes that pair independent of the chosen ordered witness.

For an actual positive C-prefix view, its existing particle-label agreement
and the two literal bottom incidences derive the endpoint identity. The
resulting graph isomorphism uses the stored line-label equivalence and the
stored collision-event equivalence, not arbitrary equal-cardinality maps.
Finiteness of the event graph is derived from that same stored equivalence.

This does not replace closed occurrences by a strict-past collision word,
construct a history reduction, prove oracle soundness or measurability,
identify event-graph circuit rank with the bond recollision number, or
assert uniqueness of molecule data or a T-flow partition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere Boltzmann.Combinatorics
open scoped NNReal

noncomputable section

namespace CollisionOccurrenceOn

variable {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
  {terminal : ℝ≥0}

/-- The intrinsic unordered physical pair of one actual closed occurrence.
The next theorem removes dependence on the existential witness choice. -/
def particlePair (event : CollisionOccurrenceOn epsilon gamma terminal) :
    Sym2 (Fin N) :=
  Sym2.mk (Classical.choose event.collisionAt)
    (Classical.choose (Classical.choose_spec event.collisionAt))

/-- Every genuine ordered collision witness gives the same unordered
endpoint pair, with no extra admissibility or normal-alignment premise. -/
theorem particlePair_eq_of_collisionAtPair
    (event : CollisionOccurrenceOn epsilon gamma terminal)
    {first second : Fin N} {normal : Velocity d}
    (collision : CollisionAtPair epsilon gamma event.time
      first second normal) :
    event.particlePair = Sym2.mk first second := by
  apply Sym2.eq_iff.mpr
  exact (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec event.collisionAt))).eq_or_swap
      collision

/-- An actual collision-event edge is not a loop. Parallel events remain
distinct because their actual occurrence identities have not been removed. -/
theorem particlePair_not_isDiag
    (event : CollisionOccurrenceOn epsilon gamma terminal) :
    ¬ event.particlePair.IsDiag := by
  obtain ⟨first, second, normal, collision⟩ := event.collisionAt
  rw [event.particlePair_eq_of_collisionAtPair collision, Sym2.mk_isDiag_iff]
  exact collision.discontinuities.distinct

end CollisionOccurrenceOn

/-- The collision multigraph with literal physical vertices and actual
CLOSED-window occurrence identities. Finiteness is only a carrier instance;
an actual prescribed reduction supplies it below without a new hypothesis. -/
def closedCollisionEventGraph {d N : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {terminal : ℝ≥0}
    [Fintype (CollisionOccurrenceOn epsilon gamma terminal)] :
    FiniteUndirectedMultigraph (Fin N)
      (CollisionOccurrenceOn epsilon gamma terminal) where
  endpoints := CollisionOccurrenceOn.particlePair

/-- The actual collision-event bijection makes the closed occurrence
carrier finite, including all terminal events represented by the reduction. -/
@[reducible] def PrescribedTopologicalReduction.collisionEventFintype
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau terminal : ℝ≥0}
    (reduction : PrescribedTopologicalReduction data epsilon gamma tau terminal) :
    Fintype (CollisionOccurrenceOn epsilon gamma terminal) :=
  Fintype.ofEquiv data.incidence.CollisionAtom reduction.events.collisionEquiv

end

end Boltzmann.Molecule

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics
open scoped NNReal

noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
  {tau terminal : ℝ≥0}

private theorem prescribed_pieceParticle_eq_label
    (view : Definition43PositiveCMoleculePrefixView N)
    (reduction : PrescribedTopologicalReduction view.data epsilon gamma tau terminal)
    (labels : Definition43PositiveParticleLabelAgreement view reduction)
    (edge : view.data.incidence.Edge) :
    (reduction.segmentPieceEquiv
        (view.data.incidence.maximalOvSegmentOf edge)).1.particle =
      view.particleLabelEquiv (view.data.incidence.lineOfEdge edge) := by
  have first := view.isCMolecule.orientedCSkeletonEdge_firstEdge
    view.wellFormed.linePathWellFormed
    (view.data.incidence.maximalOvSegmentOf edge)
  have representative : view.isCMolecule.cSkeletonEdgeRepresentative
      (view.data.incidence.maximalOvSegmentOf edge) = edge :=
    view.isCMolecule.cSkeletonEdgeEquivEdge.apply_symm_apply edge
  have agreement := labels (view.data.incidence.maximalOvSegmentOf edge)
  rw [first, representative] at agreement
  exact agreement.symm

/-- Actual bottom-port incidence derives the physical endpoint square for
the SAME stored collision-event equivalence and the SAME physical labels. -/
theorem prescribedCollisionEvent_particlePair_eq_lineEndpoints
    (view : Definition43PositiveCMoleculePrefixView N)
    (reduction : PrescribedTopologicalReduction view.data epsilon gamma tau terminal)
    (labels : Definition43PositiveParticleLabelAgreement view reduction)
    (atom : view.data.incidence.CollisionAtom) :
    (reduction.events.collisionEquiv atom).particlePair =
      Sym2.map view.particleLabelEquiv
        (view.data.incidence.lineEndpoints
          view.wellFormed.atomsHaveTwoBottomPorts atom.1) := by
  let pair := view.data.incidence.bottomPortPair
    view.wellFormed.atomsHaveTwoBottomPorts atom.1
  have participates (port : view.data.incidence.Port)
      (member : port ∈ view.data.incidence.bottomPortsAt atom.1) :
      ParticleParticipatesInCollisionAt epsilon gamma
        (reduction.events.collisionEquiv atom).time
        (view.particleLabelEquiv
          (view.data.incidence.lineOfEdge (view.data.incidence.portEdge port))) := by
    have touch := reduction.collision_incidence atom
      (view.data.incidence.maximalOvSegmentOf
        (view.data.incidence.portEdge port)) .bottom
      ⟨view.data.incidence.portEdge port,
        view.data.incidence.mem_maximalOvSegmentOf
          (view.data.incidence.portEdge port),
        RawIncidence.edgeAtAtomOnBottom_portEdge member⟩
    have participant := touch.2
    rw [prescribed_pieceParticle_eq_label view reduction labels] at participant
    exact participant
  obtain ⟨firstPartner, firstNormal, firstCollision⟩ :=
    participates pair.first pair.first_mem
  obtain ⟨secondPartner, secondNormal, secondCollision⟩ :=
    participates pair.second pair.second_mem
  have different : view.particleLabelEquiv
        (view.data.incidence.lineOfEdge (view.data.incidence.portEdge pair.first)) ≠
      view.particleLabelEquiv
        (view.data.incidence.lineOfEdge (view.data.incidence.portEdge pair.second)) :=
    fun equal => pair.lineOfPortEdge_ne view.wellFormed.linePathWellFormed
      (view.particleLabelEquiv.injective equal)
  rcases firstCollision.eq_or_swap secondCollision with same | swapped
  · exact (different same.1).elim
  · have collision : CollisionAtPair epsilon gamma
        (reduction.events.collisionEquiv atom).time
        (view.particleLabelEquiv
          (view.data.incidence.lineOfEdge (view.data.incidence.portEdge pair.first)))
        (view.particleLabelEquiv
          (view.data.incidence.lineOfEdge (view.data.incidence.portEdge pair.second)))
        firstNormal := by
      simpa only [swapped.2] using firstCollision
    rw [(reduction.events.collisionEquiv atom).particlePair_eq_of_collisionAtPair
      collision]
    simp only [RawIncidence.lineEndpoints, Sym2.map_mk, pair]

/-- Carrier-exact isomorphism from the C-view's collision line graph to
the intrinsic CLOSED physical event graph. No molecule-data isomorphism,
initial-link reconstruction or strict-past/closed-endpoint bridge is assumed. -/
def prescribedCollisionEventGraphIso
    (view : Definition43PositiveCMoleculePrefixView N)
    (reduction : PrescribedTopologicalReduction view.data epsilon gamma tau terminal)
    (labels : Definition43PositiveParticleLabelAgreement view reduction) :
    @FiniteUndirectedMultigraphIso
      view.data.incidence.Line view.data.incidence.CollisionAtom
      (Fin N) (CollisionOccurrenceOn epsilon gamma terminal)
      (inferInstance) (inferInstance) (inferInstance)
      reduction.collisionEventFintype
      (view.data.incidence.cCollisionLineGraph
        view.wellFormed.atomsHaveTwoBottomPorts)
      (@closedCollisionEventGraph d N epsilon gamma terminal
        reduction.collisionEventFintype) := by
  letI := reduction.collisionEventFintype
  exact {
    vertexEquiv := view.particleLabelEquiv
    edgeEquiv := reduction.events.collisionEquiv
    endpoints_map := prescribedCollisionEvent_particlePair_eq_lineEndpoints
      view reduction labels }

/-- The graph isomorphism retains the original physical line labeling. -/
theorem prescribedCollisionEventGraphIso_vertexEquiv
    (view : Definition43PositiveCMoleculePrefixView N)
    (reduction : PrescribedTopologicalReduction view.data epsilon gamma tau terminal)
    (labels : Definition43PositiveParticleLabelAgreement view reduction) :
    letI := reduction.collisionEventFintype
    (prescribedCollisionEventGraphIso view reduction labels).vertexEquiv =
      view.particleLabelEquiv := by
  letI := reduction.collisionEventFintype
  rfl

/-- The graph isomorphism retains the actual stored event bijection. -/
theorem prescribedCollisionEventGraphIso_edgeEquiv
    (view : Definition43PositiveCMoleculePrefixView N)
    (reduction : PrescribedTopologicalReduction view.data epsilon gamma tau terminal)
    (labels : Definition43PositiveParticleLabelAgreement view reduction) :
    letI := reduction.collisionEventFintype
    (prescribedCollisionEventGraphIso view reduction labels).edgeEquiv =
      reduction.events.collisionEquiv := by
  letI := reduction.collisionEventFintype
  rfl

/-- The literal event edge still has the reduction's own event time,
including a possible collision at the closed terminal endpoint. -/
theorem prescribedCollisionEventGraphIso_edge_time
    (view : Definition43PositiveCMoleculePrefixView N)
    (reduction : PrescribedTopologicalReduction view.data epsilon gamma tau terminal)
    (labels : Definition43PositiveParticleLabelAgreement view reduction)
    (atom : view.data.incidence.CollisionAtom) :
    letI := reduction.collisionEventFintype
    ((prescribedCollisionEventGraphIso view reduction labels).edgeEquiv atom).time =
      reduction.events.eventTime atom.1 := by
  letI := reduction.collisionEventFintype
  exact (reduction.events.collision_time atom).symm

end

end Boltzmann.HardSphere
