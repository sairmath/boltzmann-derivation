module

public import Boltzmann.Molecule.AssociatedReductionCompletedBefore
public import Boltzmann.Molecule.AssociatedReductionCollisionContact
public import Boltzmann.Molecule.AssociatedReductionTrajectoryRecovery
public import Boltzmann.Molecule.Definition715LocalContactIdentity

/-!
# The original next-atom collision gate on any actual associated reduction

Source: Definitions 3.7--3.8 and 3.17, arXiv:2408.07818v3, pp.27--30.
On the ORIGINAL closed associated window, a genuine associated reduction
collides exactly at the non-strict pre-collisional pairs whose actual
strictly-completed set enables the same ambient C-atom.

The collision equivalence, physical incoming-piece identities and local
strict-contact theorem supply the actual event. Readiness puts both actual
bottom edges in their original query-time cells; the actual local-window
trajectory recovery reads their phases there. Strict incoming-contact
uniqueness then forces the query to equal the original atom time.

No input regularity, atom-time injectivity, strict time-domain membership,
global future identity, selected reduction oracle or additional alignment
is assumed. The normalized chart is the genuine reduction-induced chart.
The finite gate comparison itself even permits O-atoms in the given
reduction: it does NOT identify such a gate with the all-O-deleted general
Definition-3.17 prescription. It also does not prove arbitrary trajectory
reduction existence or any shortened Footnote-6 completion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Boltzmann.HardSphere
open scoped NNReal InnerProductSpace
noncomputable section

private theorem section5_atomOnLine_owner_cases
    {M : RawIncidence} (hpath : M.LinePathWellFormed) {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom)
    {line : M.Line} (incident : M.AtomOnLine atom line) :
    line = M.lineOfEdge (M.portEdge presentation.bottomFirst) ∨
      line = M.lineOfEdge (M.portEdge presentation.bottomSecond) := by
  obtain ⟨port, hatom, owner⟩ := incident
  have bottom : ∃ lower : M.Port,
      lower ∈ M.bottomPortsAt atom ∧ M.lineOfEdge (M.portEdge lower) = line := by
    cases side : M.portSide port with
    | bottom => exact ⟨port, (M.mem_bottomPortsAt atom port).mpr ⟨hatom, side⟩, owner⟩
    | top =>
        have top : M.EdgeAtAtomOnSide atom .top (M.portEdge port) :=
          (M.edgeAtAtomOnSide_iff atom .top _).mpr ⟨port, hatom, side, rfl⟩
        obtain ⟨edge, serial⟩ := hpath.exists_serialAt_of_top_incidence top
        obtain ⟨lower, hbase, hside, hedge⟩ :=
          (M.edgeAtAtomOnSide_iff atom .bottom edge).mp serial.1
        refine ⟨lower, (M.mem_bottomPortsAt atom lower).mpr ⟨hbase, hside⟩, ?_⟩
        exact (congrArg M.lineOfEdge hedge).trans (serial.2.2.trans owner)
  obtain ⟨lower, member, owner⟩ := bottom
  rcases presentation.bottom_exhaustive lower member with first | second
  · exact Or.inl (by simpa only [first] using owner.symm)
  · exact Or.inr (by simpa only [second] using owner.symm)

private theorem section5_pair_eq_presentation_of_intersects
    {data : MoleculeData} (hpath : data.incidence.LinePathWellFormed)
    (labels : NormalizedLineLabeling data.incidence) {atom : data.incidence.Atom}
    (presentation : data.incidence.Definition73AtomBranchPresentation atom)
    (pair : DistinctParticlePair data.incidence.lineCount)
    (intersects : NormalizedParticlePairIntersectsAtAtom data labels pair atom) :
    pair.1 = Sym2.mk
      (labels (data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomFirst)))
      (labels (data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomSecond))) := by
  obtain ⟨firstLine, secondLine, equal, firstIncident, secondIncident⟩ := intersects
  rcases section5_atomOnLine_owner_cases hpath presentation firstIncident with first | first <;>
    rcases section5_atomOnLine_owner_cases hpath presentation secondIncident with second | second
  · apply False.elim
    apply pair.2
    rw [equal, first, second]
    exact Sym2.mk_isDiag_iff.mpr rfl
  · simpa only [first, second] using equal
  · rw [equal, first, second]
    exact Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)
  · apply False.elim
    apply pair.2
    rw [equal, first, second]
    exact Sym2.mk_isDiag_iff.mpr rfl

namespace AssociatedTopologicalReduction

/-- The literal finite next-C-atom gate is exactly the actual collision
condition on the original associated window, using the reduction's own
physical chart and its own strictly completed ambient atoms. -/
theorem section5_particlePairCollision_iff_completedBeforeGate
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {gamma : RawTrajectory d data.incidence.lineCount}
    (r : AssociatedTopologicalReduction data epsilon gamma tau)
    (query : ℝ≥0) (queryBound : query ≤ associatedTransportTime data tau)
    (pair : DistinctParticlePair data.incidence.lineCount) :
    ParticlePairCollisionAt epsilon gamma query pair ↔
      ParticlePairPrecollisionalAt epsilon gamma query pair ∧
        MoleculePrescribedGate data r.lineParticleEquiv (r.completedBefore query) pair := by
  classical
  let hpath := r.moleculeWellFormed.linePathWellFormed
  let labels := r.lineParticleEquiv
  let presentations : data.incidence.Definition73AtomBranchPresentationFamily := fun atom =>
    RawIncidence.Definition73AtomBranchPresentation.ofBottomPortPair hpath
      (data.incidence.bottomPortPair r.moleculeWellFormed.atomsHaveTwoBottomPorts atom)
  let times : data.incidence.Atom → ℝ := fun atom => r.events.eventTime atom
  have completed_iff (atom : data.incidence.Atom) :
      atom ∈ r.completedBefore query ↔ times atom < (query : ℝ) := by
    simp only [completedBefore, Finset.mem_filter, Finset.mem_univ, true_and]
    exact NNReal.coe_lt_coe.symm
  have order : ∀ parent child, data.incidence.Parent parent child → times child < times parent := by
    intro parent child relation
    exact NNReal.coe_lt_coe.mpr (r.parent_time_order relation)
  have actualCollision (atom : data.incidence.CollisionAtom) :
      ∃ normal : Velocity d, CollisionAtPair epsilon gamma (r.events.eventTime atom.1)
        (labels (data.incidence.lineOfEdge (data.incidence.portEdge (presentations atom.1).bottomFirst)))
        (labels (data.incidence.lineOfEdge (data.incidence.portEdge (presentations atom.1).bottomSecond)))
        normal := by
    obtain ⟨normal, collision⟩ :=
      r.exists_collisionAtPair_incomingPieceParticles (presentations atom.1) atom.2
    refine ⟨normal, ?_⟩
    simpa only [r.segmentPiece_particle_eq_lineParticle, labels, lineParticleEquiv_apply] using
      collision
  constructor
  · intro collision
    refine ⟨collision.precollisional, ?_⟩
    obtain ⟨first, second, normal, pairEq, collision⟩ := collision
    let event : CollisionOccurrenceOn epsilon gamma (associatedTransportTime data tau) :=
      ⟨query, ⟨⟨zero_le, queryBound⟩, ⟨first, second, normal, collision⟩⟩⟩
    let atom := r.events.collisionEquiv.symm event
    have eventEq : r.events.eventTime atom.1 = query := by
      rw [r.events.collision_time]
      exact congrArg (fun event : CollisionOccurrenceOn epsilon gamma
        (associatedTransportTime data tau) => event.time)
          (r.events.collisionEquiv.apply_symm_apply event)
    obtain ⟨canonicalNormal, canonical⟩ := actualCollision atom
    rw [eventEq] at canonical
    have pairCanonical := pairEq.trans (Sym2.eq_iff.mpr (collision.eq_or_swap canonical))
    refine ⟨atom.1, ?_, ?_⟩
    · simpa only [eventEq] using r.isEnabledNextCollisionAtom_completedBefore atom
    · refine ⟨_, _, pairCanonical, ?_, ?_⟩
      · exact ⟨(presentations atom.1).bottomFirst,
          ((data.incidence.mem_bottomPortsAt atom.1 _).mp
            (presentations atom.1).bottomFirst_mem).1, rfl⟩
      · exact ⟨(presentations atom.1).bottomSecond,
          ((data.incidence.mem_bottomPortsAt atom.1 _).mp
            (presentations atom.1).bottomSecond_mem).1, rfl⟩
  · rintro ⟨precollisional, atom, ready, intersects⟩
    let presentation := presentations atom
    have query_le : (query : ℝ) ≤ times atom :=
      le_of_not_gt (fun before => ready.2.1 ((completed_iff atom).mpr before))
    have bottomCell {edge : data.incidence.Edge}
        (bottom : data.incidence.EdgeAtAtomOnSide atom .bottom edge) :
        query ∈ definition73EdgeTimeCell times edge := by
      constructor
      · intro child top
        have parentRelation : data.incidence.Parent atom child :=
          ⟨edge, hpath.definition73EdgeForm_eq_bond_of_bottom_top bottom top, bottom, top⟩
        have different : child ≠ atom := by
          intro equal
          have before := order atom child parentRelation
          rw [equal] at before
          exact lt_irrefl _ before
        exact (completed_iff child).mp (ready.2.2
          ((mem_properDescendantsOf data atom child).mpr
            ⟨different, data.incidence.isDescendant_of_parent parentRelation⟩))
      · intro other otherBottom
        have same := hpath.eq_atom_of_edgeAtAtomOnSide otherBottom bottom
        simpa only [same] using query_le
    have pairCanonical :=
      section5_pair_eq_presentation_of_intersects hpath labels presentation pair intersects
    have distinct : labels (data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomFirst)) ≠
        labels (data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomSecond)) := by
      intro equal
      apply pair.2
      rw [pairCanonical, equal]
      exact Sym2.mk_isDiag_iff.mpr rfl
    have displayedPair : pair = distinctParticlePair
        (labels (data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomFirst)))
        (labels (data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomSecond)))
        distinct := Subtype.ext pairCanonical
    rw [displayedPair] at precollisional
    obtain ⟨normal, pre⟩ :=
      (particlePairPrecollisionalAt_distinctParticlePair_iff distinct).mp precollisional
    let incoming := presentation.incomingPhasePair r.localClockEdgePhase
    have reader (edge : data.incidence.Edge)
        (bottom : data.incidence.EdgeAtAtomOnSide atom .bottom edge) :
        gamma query (labels (data.incidence.lineOfEdge edge)) =
          Kinetic.freeTransport (query : ℝ) (r.localClockEdgePhase edge) := by
      have physical := congrFun
        (r.eqOn_definition73AssembledTrajectory_localClock ⟨zero_le, queryBound⟩)
        (labels (data.incidence.lineOfEdge edge))
      exact physical.trans
        (hpath.definition73AssembledTrajectory_of_mem_edgeTimeCell labels
          r.localClockEdgePhase times order edge query (bottomCell bottom))
    have firstRead : gamma query
        (labels (data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomFirst))) =
        Kinetic.freeTransport (query : ℝ) incoming.1 :=
      reader _ (RawIncidence.edgeAtAtomOnBottom_portEdge presentation.bottomFirst_mem)
    have secondRead : gamma query
        (labels (data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomSecond))) =
        Kinetic.freeTransport (query : ℝ) incoming.2 :=
      reader _ (RawIncidence.edgeAtAtomOnBottom_portEdge presentation.bottomSecond_mem)
    have contact := pre.2.1
    have radius : ‖incoming.1.1 - incoming.2.1 +
        (query : ℝ) • (incoming.1.2 - incoming.2.2)‖ = epsilon := by
      have normContact := congrArg norm contact.1
      rw [norm_smul, Real.norm_of_nonneg r.epsilon_pos.le, contact.2, mul_one] at normContact
      change ‖(gamma query (labels (data.incidence.lineOfEdge
          (data.incidence.portEdge presentation.bottomFirst)))).1 -
        (gamma query (labels (data.incidence.lineOfEdge
          (data.incidence.portEdge presentation.bottomSecond)))).1‖ = epsilon at normContact
      rw [firstRead, secondRead] at normContact
      change ‖(incoming.1.1 + (query : ℝ) • incoming.1.2) -
        (incoming.2.1 + (query : ℝ) • incoming.2.2)‖ = epsilon at normContact
      convert normContact using 1
      congr 1
      module
    obtain ⟨eventNormal, _eventCollision, bridge⟩ :=
      r.exists_collisionContactBridge_localClock presentation ready.1
    have eventIncoming : times atom ∈ definition73IncomingTimes
        (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) :=
      bridge.time_mem_definition73IncomingTimes
    have eventRadius : ‖incoming.1.1 - incoming.2.1 +
        times atom • (incoming.1.2 - incoming.2.2)‖ = epsilon :=
      bridge.separationNorm_eq_diameter
    have queryIncoming : (query : ℝ) ∈ definition73IncomingTimes
        (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) := by
      have monotone :
          ⟪incoming.1.2 - incoming.2.2,
            incoming.1.1 - incoming.2.1 + (query : ℝ) • (incoming.1.2 - incoming.2.2)⟫_ℝ ≤
          ⟪incoming.1.2 - incoming.2.2,
            incoming.1.1 - incoming.2.1 + times atom • (incoming.1.2 - incoming.2.2)⟫_ℝ := by
        simp only [inner_add_right, real_inner_smul_right]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right query_le real_inner_self_nonneg)
      exact monotone.trans_lt eventIncoming
    have timeEqual : times atom = (query : ℝ) :=
      definition715_strictIncomingContact_time_unique incoming
        eventIncoming eventRadius queryIncoming radius
    obtain ⟨actualNormal, actual⟩ := actualCollision ⟨atom, ready.1⟩
    have eventEqual : r.events.eventTime atom = query := Subtype.ext timeEqual
    rw [eventEqual] at actual
    exact ⟨_, _, actualNormal, pairCanonical, actual⟩

end AssociatedTopologicalReduction
end
end Boltzmann.Molecule
