module

public import Boltzmann.Molecule.Cutting.ToyTrajectoryLineTraversalPieces
public import Boltzmann.Molecule.Cutting.ToyTrajectoryPieceFibers
public import Boltzmann.Molecule.CMoleculeCSkeleton
public import Boltzmann.Molecule.AssociatedTopologicalReduction

/-!
# An original associated reduction assembled from actual line events

Every original particle line has an actual atom, hence an original complete
nonempty traversal. Its exact physical jump classification constructs an
actual line-fiber/global-piece equivalence using the original trajectory
laws. The native fiber assembly and the existing all-C segment/edge
equivalence then give the full original reduction. Actual incident ports
supply the oriented collision field; the original O-atom subtype is empty.

All physical trajectory inputs and all actual event-clock laws are explicit.
No output piece equivalence, piece count, or incidence certificate is assumed.
This generic construction does not assert existence of those physical inputs
for any particular molecule or resolve a Section 11 counting claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

/-- Actual original per-line event and trajectory laws construct the
original associated topological reduction of a C-molecule. The given event
map is retained, and every represented edge keeps its original owner's
physical label. The complete global maximal-piece carriers are unchanged. -/
theorem toy_associatedReduction_of_cMolecule_events
    (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.incidence.IsCMolecule)
    (hlineAtoms : ∀ line : data.incidence.Line, ∃ atom, data.incidence.AtomOnLine atom line)
    {d N : ℕ} (labels : data.incidence.Line ≃ Fin N)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (tau : ℝ≥0) (htau : 0 < tau)
    (hdimension : 2 ≤ d) (hlowest : 1 ≤ data.layers.bounds.ellLo)
    (gamma : RawTrajectory d N)
    (hadmissible : AdmissibleTrajectoryOn epsilon gamma (associatedReductionTimeWindow data tau))
    (events : AssociatedAtomEventCorrespondence data epsilon gamma tau)
    (hinterior : ∀ atom, 0 < events.eventTime atom ∧
      events.eventTime atom < associatedTransportTime data tau)
    (hparent : ∀ parent child, data.incidence.Parent parent child →
      events.eventTime child < events.eventTime parent)
    (hlayer : ∀ atom, events.eventTime atom ∈
      associatedLayerTimeWindow data tau (data.layers.atomLayer atom))
    (hEvents : ∀ (line : data.incidence.Line) (time : ℝ≥0),
      time ∈ associatedReductionTimeWindow data tau →
      (VelocityDiscontinuousAt gamma (labels line) time ↔
        ∃ atom, data.incidence.AtomOnLine atom line ∧ time = events.eventTime atom))
    (hownFlight : ∀ (particle : Fin N) (times : Set ℝ≥0), IsPreconnected times →
      (∀ time ∈ times, VelocityContinuousAt gamma particle time) →
      ParticleFreeFlightOn gamma particle times)
    (hposition : ∀ particle, Continuous (trajectoryPosition gamma particle))
    (hleft : ∀ particle time, VelocityLeftContinuousAt gamma particle time)
    (hzeroVelocity : ∀ particle, VelocityContinuousAt gamma particle 0)
    (hpieceWindow : ∀ piece : MaximalTrajectoryLinearPiece gamma (associatedTransportTime data tau),
      (piece.1.times ∩ associatedReductionTimeWindow data tau).Nonempty) :
    ∃ reduction : AssociatedTopologicalReduction data epsilon gamma tau,
      reduction.events = events ∧
      ∀ (segment : data.incidence.MaximalOvSegment) (edge : data.incidence.Edge),
        edge ∈ segment.val →
        (reduction.segmentPieceEquiv segment).val.particle = labels (data.incidence.lineOfEdge edge) := by
  classical
  let M := data.incidence
  let horizon := associatedTransportTime data tau
  have hpath : M.LinePathWellFormed := hdata.linePathWellFormed
  have hlineFibers (line : M.Line) :
      ∃ correspondence : {edge : M.Edge // M.lineOfEdge edge = line} ≃
          {piece : MaximalTrajectoryLinearPiece gamma horizon // piece.1.particle = labels line},
        ∀ (port : M.Port) (howner : M.lineOfEdge (M.portEdge port) = line)
          (event : CollisionOccurrenceOn epsilon gamma horizon),
          event.time = events.eventTime (M.portAtom port) →
          (correspondence ⟨M.portEdge port, howner⟩).1.1.TouchesCollisionOnSide
            (M.portSide port) event := by
    have hnonempty : M.edgeForm (hpath.lineEnds.bottomEndOf line).val ≠ .emptyEnd := by
      intro hempty
      obtain ⟨atom, hatom⟩ := hlineAtoms line
      have hmem : atom ∈ M.atomsOnLine line := (M.mem_atomsOnLine _ _).mpr hatom
      rw [M.atomsOnLine_eq_empty_of_bottom_emptyEnd hpath line hempty] at hmem
      exact Finset.notMem_empty atom hmem
    obtain ⟨_, start, walk, hnodup, _, hcoverage⟩ :=
      hpath.exists_traversal_of_bottom_not_emptyEnd line hnonempty
    have hmem (atom : M.Atom) : atom ∈ walk.atoms ↔ M.AtomOnLine atom line := by
      rw [← List.mem_toFinset, ← M.mem_atomsOnLine]
      exact ⟨fun h => M.traversal_atoms_subset_atomsOnLine line walk hcoverage h,
        fun h => M.atomsOnLine_subset_traversal_atoms hpath line walk hcoverage h⟩
    have hwalkEvents (time : ℝ≥0) (htime : time ∈ Set.Icc 0 horizon) :
        VelocityDiscontinuousAt gamma (labels line) time ↔
          ∃ atom ∈ walk.atoms, time = events.eventTime atom := by
      rw [hEvents line time htime]
      simp only [hmem]
      rfl
    obtain ⟨correspondence, _, _, _, hincidence⟩ :=
      walk.toy_exists_edgePieceEquiv_of_trajectory hpath line hnodup hcoverage gamma epsilon
        horizon (labels line) events.eventTime hparent (fun atom _ => hinterior atom)
        hadmissible hwalkEvents (hownFlight (labels line)) (hposition (labels line))
        (hleft (labels line)) (hzeroVelocity (labels line)) (fun piece _ => hpieceWindow piece)
    exact ⟨correspondence, hincidence⟩
  choose fibers hfibers using hlineFibers
  let edgePieces := toy_edgePieceEquiv_of_line_fibers gamma horizon labels fibers
  let segmentPieces := hC.cSkeletonEdgeEquivEdge.trans edgePieces
  have hrepresentative (segment : M.MaximalOvSegment) (edge : M.Edge)
      (hmem : edge ∈ segment.val) : hC.cSkeletonEdgeEquivEdge segment = edge :=
    (hC.sameMaximalOvSegment_iff_eq _ _).mp
      (M.sameMaximalOvSegment_of_mem_maximalOvSegment segment
        (hC.cSkeletonEdgeRepresentative_mem segment) hmem)
  have hparticle (segment : M.MaximalOvSegment) (edge : M.Edge) (hmem : edge ∈ segment.val) :
      (segmentPieces segment).val.particle = labels (M.lineOfEdge edge) := by
    change (edgePieces (hC.cSkeletonEdgeEquivEdge segment)).val.particle = _
    rw [hrepresentative segment edge hmem]
    exact toy_edgePieceEquiv_of_line_fibers_particle gamma horizon labels fibers edge
  let reduction : AssociatedTopologicalReduction data epsilon gamma tau := {
    dimension_at_least_two := hdimension
    lowestLayerPositive := hlowest
    epsilon_pos := hepsilon
    tau_pos := htau
    moleculeWellFormed := hdata
    trajectoryAdmissible := hadmissible
    segmentPieceEquiv := segmentPieces
    events := events
    collision_incidence := by
      intro atom segment side hincident
      obtain ⟨edge, hmem, hside⟩ := hincident
      obtain ⟨port, hportAtom, hportSide, hportEdge⟩ :=
        (M.edgeAtAtomOnSide_iff atom.val side edge).mp hside
      have htime : (events.collisionEquiv atom).time = events.eventTime (M.portAtom port) := by
        rw [hportAtom]
        exact (events.collision_time atom).symm
      have htouch := hfibers (M.lineOfEdge (M.portEdge port)) port rfl
        (events.collisionEquiv atom) htime
      change (edgePieces (hC.cSkeletonEdgeEquivEdge segment)).val.TouchesCollisionOnSide side _
      rw [hrepresentative segment edge hmem, ← hportEdge, ← hportSide]
      exact htouch
    overlap_incidence := by
      intro atom _ _ _
      have hkind := atom.property
      rw [hC atom.val] at hkind
      cases hkind
    parent_time_order := fun h => hparent _ _ h
    sameLine_sameParticle := by
      intro first second hsame
      obtain ⟨firstEdge, hfirst, secondEdge, hsecond, howner⟩ := hsame
      rw [hparticle first firstEdge hfirst, hparticle second secondEdge hsecond, howner]
    layer_time := hlayer }
  exact ⟨reduction, rfl, hparticle⟩

end Boltzmann.Molecule
