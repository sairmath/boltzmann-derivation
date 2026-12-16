module

public import Boltzmann.Molecule.FiniteCollisionReachabilityNullImage
public import Boltzmann.Molecule.AssociatedReductionResidualContact
public import Boltzmann.Molecule.Definition73TerminalGrowingLiveTopPhase
public import Boltzmann.Molecule.Definition73AllODeletionStateTransport

/-!
# Every actual C/O reduction has finite genuine collision reachability

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8, Remark 3.24(1),
and the fixed collision-order reasoning of Appendix A, printed pages
27--28, 33 and 187. The original all-line absolute virtual bottom and top
tuples of an ACTUAL associated reduction are connected by finitely many
genuine strict C-contact updates. All original line owners and edge readers
are retained. Actual O serial updates are identities and are skipped, even
when their overlaps are grazing.

Each C step's strict incoming sign, radius and serial output come from the
actual reduction. Neither full regularity nor a finite collision-word
representation is supplied as a premise. The final theorem constructs its
schedule and branch presentations from the actual molecule well-formedness.
The outer-null image corollary simultaneously covers every actual reduction
with an exceptional bottom; no measurable reduction selector is required.

These are ABSOLUTE VIRTUAL top phases. A physical terminal query coinciding
with a collision retains the incoming phase under the source's left-continuous
convention, so the outgoing top tuple is not asserted to equal that query.
There is no unrestricted prescribed-flow or integral-law conclusion here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set
open scoped NNReal

noncomputable section

namespace AssociatedTopologicalReduction

variable {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : HardSphere.RawTrajectory d N} {tau : ℝ≥0}
    (r : AssociatedTopologicalReduction data epsilon gamma tau)

/-- Every actual scheduled frontier is reached from the original absolute
bottom tuple by genuine C updates. O-atoms require no strictness and add no
step. The schedule and presentations are arbitrary genuine representations. -/
theorem absoluteClock_frontier_finiteCollisionReachability
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (count : ℕ) (hcount : count ≤ data.incidence.atomCount) :
    Relation.ReflTransGen (Definition73ActualCollisionStep epsilon)
      (fun line => r.absoluteClockEdgePhase
        (r.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1)
      (fun line => r.absoluteClockEdgePhase
        (schedule.definition73ScheduledFrontierEdges
          r.moleculeWellFormed.linePathWellFormed presentations count hcount line)) := by
  let hpath := r.moleculeWellFormed.linePathWellFormed
  revert hcount
  induction count with
  | zero =>
      intro hcount
      exact Relation.ReflTransGen.refl
  | succ count ih =>
      intro hcount
      let previousBound : count ≤ data.incidence.atomCount :=
        Nat.le_trans (Nat.le_succ count) hcount
      let index : Fin data.incidence.atomCount := ⟨count, Nat.lt_of_succ_le hcount⟩
      let presentation := presentations (schedule.atomAt index)
      let first := data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomFirst)
      let second := data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomSecond)
      let previous : Definition73LinePhaseConfiguration d data.incidence := fun line =>
        r.absoluteClockEdgePhase
          (schedule.definition73ScheduledFrontierEdges hpath presentations count previousBound line)
      let next : Definition73LinePhaseConfiguration d data.incidence := fun line =>
        r.absoluteClockEdgePhase
          (schedule.definition73ScheduledFrontierEdges hpath presentations (count + 1) hcount line)
      have previousPath : Relation.ReflTransGen (Definition73ActualCollisionStep epsilon)
          (fun line => r.absoluteClockEdgePhase
            (r.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1) previous :=
        ih previousBound
      have different : first ≠ second := by
        let pair : data.incidence.BottomPortPair (schedule.atomAt index) :=
          ⟨presentation.bottomFirst, presentation.bottomSecond,
            presentation.bottomFirst_ne_second, presentation.bottomPortsAt_eq_pair⟩
        exact pair.lineOfPortEdge_ne hpath
      have incoming : (previous first, previous second) =
          presentation.incomingPhasePair r.absoluteClockEdgePhase := by
        apply Prod.ext
        · exact congrArg r.absoluteClockEdgePhase
            (schedule.definition73ScheduledFrontierEdges_bottomPort hpath presentations index
              presentation.bottomFirst presentation.bottomFirst_mem)
        · exact congrArg r.absoluteClockEdgePhase
            (schedule.definition73ScheduledFrontierEdges_bottomPort hpath presentations index
              presentation.bottomSecond presentation.bottomSecond_mem)
      have update : next = Function.update
          (Function.update previous first
            (presentation.outgoingPhasePair r.absoluteClockEdgePhase).1)
          second (presentation.outgoingPhasePair r.absoluteClockEdgePhase).2 := by
        change r.absoluteClockEdgePhase ∘
          (schedule.definition73ScheduledFrontierEdges hpath presentations (count + 1) hcount) =
            Function.update
              (Function.update
                (r.absoluteClockEdgePhase ∘
                  schedule.definition73ScheduledFrontierEdges hpath presentations count previousBound)
                first (r.absoluteClockEdgePhase (data.incidence.portEdge presentation.topFirst)))
              second (r.absoluteClockEdgePhase (data.incidence.portEdge presentation.topSecond))
        rw [schedule.definition73ScheduledFrontierEdges_succ,
          Function.comp_update, Function.comp_update]
      change Relation.ReflTransGen (Definition73ActualCollisionStep epsilon) _ next
      cases kind : data.incidence.atomKind (schedule.atomAt index) with
      | C =>
          have strict := r.absoluteClock_incomingTime_of_C presentation kind
          have contact := (r.absoluteClock_separationNorm_and_incomingCoefficient presentation).1
          have serial : presentation.outgoingPhasePair r.absoluteClockEdgePhase =
              definition73SerialOutput .C epsilon
                (r.absoluteClockAtomTimes (schedule.atomAt index),
                  (previous first, previous second)) := by
            rw [incoming]
            simpa only [kind,
              RawIncidence.Definition73AtomBranchPresentation.outgoingPhasePair,
              RawIncidence.Definition73AtomBranchPresentation.incomingPhasePair] using
                r.absoluteClockEdgePhase_topPair_eq_serialOutput presentation
          rw [← incoming] at strict contact
          refine previousPath.tail ⟨first, second, different,
            r.absoluteClockAtomTimes (schedule.atomAt index), strict, contact, ?_⟩
          rw [update, serial]
      | O =>
          have unchanged : presentation.outgoingPhasePair r.absoluteClockEdgePhase =
              presentation.incomingPhasePair r.absoluteClockEdgePhase := by
            simpa only [kind, definition73SerialOutput,
              RawIncidence.Definition73AtomBranchPresentation.outgoingPhasePair,
              RawIncidence.Definition73AtomBranchPresentation.incomingPhasePair] using
              r.absoluteClockEdgePhase_topPair_eq_serialOutput presentation
          have same : next = previous := by
            rw [update, unchanged, ← incoming, Function.update_eq_self,
              Function.update_eq_self]
          rw [same]
          exact previousPath

/-- Every actual C/O reduction connects its exact original all-line
absolute bottom and top tuples by finite genuine C-contact reachability.
The required schedule and presentations are constructed, not assumed. -/
theorem absoluteClock_bottom_to_top_finiteCollisionReachability :
    Relation.ReflTransGen (Definition73ActualCollisionStep epsilon)
      (fun line => r.absoluteClockEdgePhase
        (r.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1)
      (fun line => r.absoluteClockEdgePhase
        (r.moleculeWellFormed.lineEndWellFormed.topEndOf line).1) := by
  let schedule := r.moleculeWellFormed.parentAcyclic.definition73AtomLinearization
  let presentations := r.moleculeWellFormed.definition73AtomBranchPresentationFamily
  have reached := r.absoluteClock_frontier_finiteCollisionReachability
    schedule presentations data.incidence.atomCount le_rfl
  simpa only [schedule.definition73ScheduledFrontierEdges_terminal] using reached

end AssociatedTopologicalReduction

/-- Arbitrary outer-null absolute-bottom tuples have an outer-null image
of absolute-top tuples over EVERY actual C/O associated reduction of the
fixed source. One genuine reachability null set controls all realizations. -/
theorem volume_associatedReduction_absoluteTop_image_eq_zero
    {data : MoleculeData} {d N : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (tau : ℝ≥0) (exceptional : Set (Definition73LinePhaseConfiguration d data.incidence))
    (hexceptional : volume exceptional = 0) :
    volume {top : Definition73LinePhaseConfiguration d data.incidence |
      ∃ (gamma : HardSphere.RawTrajectory d N)
        (r : AssociatedTopologicalReduction data epsilon gamma tau),
        (fun line => r.absoluteClockEdgePhase
          (r.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1) ∈ exceptional ∧
        top = (fun line => r.absoluteClockEdgePhase
          (r.moleculeWellFormed.lineEndWellFormed.topEndOf line).1)} = 0 := by
  apply measure_mono_null (t :=
    {top : Definition73LinePhaseConfiguration d data.incidence |
      ∃ bottom ∈ exceptional,
        Relation.ReflTransGen (Definition73ActualCollisionStep epsilon) bottom top}) ?_
    (volume_definition73ActualCollision_reflTransGen_image_eq_zero hd he exceptional hexceptional)
  rintro top ⟨gamma, r, exceptionalBottom, rfl⟩
  exact ⟨_, exceptionalBottom, r.absoluteClock_bottom_to_top_finiteCollisionReachability⟩

end

end Boltzmann.Molecule
