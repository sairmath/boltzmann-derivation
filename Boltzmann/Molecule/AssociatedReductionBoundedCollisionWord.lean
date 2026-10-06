module

public import Boltzmann.Molecule.ActualCollisionWordBranch
public import Boltzmann.Molecule.AssociatedReductionFiniteCollisionReachability

/-!
# Actual reduction frontiers have atom-count bounded collision words

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8, Remark 3.24(1),
Definition 7.3 and Appendix A, printed pages 27--28, 33, 64 and 187.
For ANY actual associated reduction, original atom schedule, branch
presentations, and bounded prefix, the actual all-line absolute frontier
is represented by a source-admissible word of at most that many collisions.

The proof follows the actual prefix: a C-atom appends exactly its original
ordered pair of line owners, using the certificate's strict contact and
serial-output equation; an O-atom keeps the same word because its serial
output is the identity. No O-regularity or finite-word premise is assumed.
The original bottom, every complementary line, and the actual frontier
readers are retained. This is a bounded certificate construction, not a
length bound inferred from unbounded reflexive-transitive reachability.

The terminal corollary concerns ABSOLUTE VIRTUAL top phases. A physical
query at an event time has the incoming convention and needs its separate
strict-past frontier reader. No selected-flow coverage, physical fiber
finiteness, chronological word partition, or integral law is claimed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical Set
open scoped NNReal

noncomputable section

private theorem actualCollisionWordBranch_append
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (first second : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    definition73ActualCollisionWordBranch (d := d) he (first ++ second) =
      (definition73ActualCollisionWordBranch he first).trans
        (definition73ActualCollisionWordBranch he second) := by
  induction first with
  | nil =>
      simp only [List.nil_append, definition73ActualCollisionWordBranch,
        PartialEquiv.refl_trans]
  | cons pair word ih =>
      change (definition73ActualCollisionBranch he pair.1.1 pair.1.2 pair.2).trans
          (definition73ActualCollisionWordBranch he (word ++ second)) =
        ((definition73ActualCollisionBranch he pair.1.1 pair.1.2 pair.2).trans
          (definition73ActualCollisionWordBranch he word)).trans
            (definition73ActualCollisionWordBranch he second)
      rw [ih, PartialEquiv.trans_assoc]

namespace AssociatedTopologicalReduction

variable {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : HardSphere.RawTrajectory d N} {tau : ℝ≥0}
    (r : AssociatedTopologicalReduction data epsilon gamma tau)

/-- The exact scheduled absolute frontier is the actual word image of the
original absolute bottom, with word length at most the number of visited
atoms. The actual C/O certificate supplies every contact and identity. -/
theorem absoluteClock_frontier_boundedCollisionWord (he : 0 < epsilon)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (count : ℕ) (hcount : count ≤ data.incidence.atomCount) :
    ∃ word : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2},
      word.length ≤ count ∧
      (fun line => r.absoluteClockEdgePhase
        (r.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1) ∈
          (definition73ActualCollisionWordBranch he word).source ∧
      (fun line => r.absoluteClockEdgePhase
        (schedule.definition73ScheduledFrontierEdges
          r.moleculeWellFormed.linePathWellFormed presentations count hcount line)) =
        definition73ActualCollisionWordBranch he word
          (fun line => r.absoluteClockEdgePhase
            (r.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1) := by
  let hpath := r.moleculeWellFormed.linePathWellFormed
  revert hcount
  induction count with
  | zero =>
      intro hcount
      exact ⟨[], Nat.le_refl 0, Set.mem_univ _, rfl⟩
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
      obtain ⟨word, lengthBound, member, reader⟩ := ih previousBound
      change previous = definition73ActualCollisionWordBranch he word
        (fun line => r.absoluteClockEdgePhase
          (r.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1) at reader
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
          have current : next = definition73ActualCollisionBranch he first second different
              previous := by
            change next = definition73ActualTwoLineCollisionMap epsilon first second previous
            unfold definition73ActualTwoLineCollisionMap
            rw [definition73ActualCollisionMap_eq_serialOutput epsilon
              (previous first, previous second) strict contact]
            rw [update, serial]
          let pair : {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2} :=
            ⟨(first, second), different⟩
          refine ⟨word ++ [pair], ?_, ?_, ?_⟩
          · simpa only [List.length_append, List.length_cons, List.length_nil] using
              Nat.add_le_add_right lengthBound 1
          · rw [actualCollisionWordBranch_append]
            change _ ∈ (definition73ActualCollisionWordBranch he word).source ∧
              definition73ActualCollisionWordBranch he word _ ∈
                (definition73ActualCollisionWordBranch he [pair]).source
            refine ⟨member, ?_⟩
            rw [← reader]
            exact ⟨⟨r.absoluteClockAtomTimes (schedule.atomAt index), strict, contact⟩,
              Set.mem_univ _⟩
          · rw [actualCollisionWordBranch_append]
            change next = definition73ActualCollisionBranch he first second different
              (definition73ActualCollisionWordBranch he word _)
            rw [← reader]
            exact current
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
          exact ⟨word, Nat.le_trans lengthBound (Nat.le_succ count), member, same.trans reader⟩

/-- The actual virtual top tuple has an admissible original-line collision
word of length at most the ORIGINAL atom count. Both required incidence
representations are constructed from the actual molecule well-formedness. -/
theorem absoluteClock_bottom_to_top_boundedCollisionWord (he : 0 < epsilon) :
    ∃ word : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2},
      word.length ≤ data.incidence.atomCount ∧
      (fun line => r.absoluteClockEdgePhase
        (r.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1) ∈
          (definition73ActualCollisionWordBranch he word).source ∧
      (fun line => r.absoluteClockEdgePhase
        (r.moleculeWellFormed.lineEndWellFormed.topEndOf line).1) =
        definition73ActualCollisionWordBranch he word
          (fun line => r.absoluteClockEdgePhase
            (r.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1) := by
  let schedule := r.moleculeWellFormed.parentAcyclic.definition73AtomLinearization
  let presentations := r.moleculeWellFormed.definition73AtomBranchPresentationFamily
  have reached := r.absoluteClock_frontier_boundedCollisionWord he
    schedule presentations data.incidence.atomCount le_rfl
  simpa only [schedule.definition73ScheduledFrontierEdges_terminal] using reached

end AssociatedTopologicalReduction

end

end Boltzmann.Molecule
