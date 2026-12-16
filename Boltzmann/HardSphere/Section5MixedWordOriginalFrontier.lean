module

public import Boltzmann.HardSphere.Section5MixedChronologicalPrefix
public import Boltzmann.Molecule.AssociatedReductionStrictPastFrontierReader
public import Boltzmann.Molecule.Definition73ScheduledFrontierInput

/-!
# The original C frontier supplies every mixed-prefix state

The merged chronology counts the original C-prefix exactly. Its phase
tuple therefore uses the existing scheduled frontier of the original
actual reduction, including its original absolute clock. C events use
the original serial update; O events leave this tuple unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ChronologicalMixedWord
open Classical Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d total : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
  {gamma : RawTrajectory d data.incidence.lineCount} {O : Type*}
  (reduction : AssociatedTopologicalReduction data epsilon gamma tau)
  (schedule : data.incidence.Definition73AtomLinearization)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (events : Fin total ≃ (Fin data.incidence.atomCount ⊕ O))

/-- Actual original absolute-clock phases at each merged chronological cut. -/
def originalFrontierState (count : ℕ) : Configuration d data.incidence.lineCount :=
  fun particle => reduction.absoluteClockEdgePhase
    (schedule.definition73ScheduledFrontierEdges reduction.moleculeWellFormed.linePathWellFormed
      presentations (cPrefixCount events count) (cPrefixCount_le events count)
        (Identity.equivFin.symm particle))

/-- An inserted O atom does not change the actual original C-frontier. -/
theorem originalFrontierState_after_O (overlap : O) :
    originalFrontierState reduction schedule presentations events ((events.symm (Sum.inr overlap)).val + 1) =
      originalFrontierState reduction schedule presentations events (events.symm (Sum.inr overlap)).val := by
  unfold originalFrontierState
  simp only [cPrefixCount_after_O]

variable (ordered : StrictMono (fun atom : Fin data.incidence.atomCount => events.symm (Sum.inl atom)))
include ordered

/-- An original C step changes exactly its two original lines, using their
actual top-edge phases. The physical slots are retained by Identity.equivFin. -/
theorem originalFrontierState_after_C (atom : Fin data.incidence.atomCount)
    (line : data.incidence.Line) :
    originalFrontierState reduction schedule presentations events
        ((events.symm (Sum.inl atom)).val + 1) (Identity.equivFin line) =
      reduction.absoluteClockEdgePhase
        ((Function.update
          (Function.update
            (schedule.definition73ScheduledFrontierEdges reduction.moleculeWellFormed.linePathWellFormed
              presentations atom.val atom.isLt.le)
            (data.incidence.lineOfEdge (data.incidence.portEdge (presentations (schedule.atomAt atom)).bottomFirst))
            (data.incidence.portEdge (presentations (schedule.atomAt atom)).topFirst))
          (data.incidence.lineOfEdge (data.incidence.portEdge (presentations (schedule.atomAt atom)).bottomSecond))
          (data.incidence.portEdge (presentations (schedule.atomAt atom)).topSecond)) line) := by
  unfold originalFrontierState
  simp only [cPrefixCount_after_C, cPrefixCount_at_C events ordered]
  rw [Equiv.symm_apply_apply, schedule.definition73ScheduledFrontierEdges_succ]

/-- Every nonparticipating particle keeps its phase at an original C step. -/
theorem originalFrontierState_C_locality (atom : Fin data.incidence.atomCount)
    (line : data.incidence.Line)
    (notFirst : line ≠ data.incidence.lineOfEdge
      (data.incidence.portEdge (presentations (schedule.atomAt atom)).bottomFirst))
    (notSecond : line ≠ data.incidence.lineOfEdge
      (data.incidence.portEdge (presentations (schedule.atomAt atom)).bottomSecond)) :
    originalFrontierState reduction schedule presentations events
        ((events.symm (Sum.inl atom)).val + 1) (Identity.equivFin line) =
      originalFrontierState reduction schedule presentations events
        (events.symm (Sum.inl atom)).val (Identity.equivFin line) := by
  rw [originalFrontierState_after_C reduction schedule presentations events ordered,
    Function.update_of_ne notSecond, Function.update_of_ne notFirst]
  unfold originalFrontierState
  simp only [cPrefixCount_at_C events ordered, Equiv.symm_apply_apply]

/-- The original incoming port phases are read at the SAME original C step. -/
theorem originalFrontierState_C_incoming (atom : Fin data.incidence.atomCount)
    (port : data.incidence.Port)
    (member : port ∈ data.incidence.bottomPortsAt (schedule.atomAt atom)) :
    originalFrontierState reduction schedule presentations events
        (events.symm (Sum.inl atom)).val
        (Identity.equivFin (data.incidence.lineOfEdge (data.incidence.portEdge port))) =
      reduction.absoluteClockEdgePhase (data.incidence.portEdge port) := by
  unfold originalFrontierState
  simp only [cPrefixCount_at_C events ordered, Equiv.symm_apply_apply]
  rw [
    schedule.definition73ScheduledFrontierEdges_bottomPort
      reduction.moleculeWellFormed.linePathWellFormed presentations atom port member]

/-- The two outgoing phases are exactly the two original serial top phases,
in the original presentation order. -/
theorem originalFrontierState_C_outgoing (atom : Fin data.incidence.atomCount) :
    let presentation := presentations (schedule.atomAt atom)
    (originalFrontierState reduction schedule presentations events
        ((events.symm (Sum.inl atom)).val + 1)
        (Identity.equivFin (data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomFirst))),
      originalFrontierState reduction schedule presentations events
        ((events.symm (Sum.inl atom)).val + 1)
        (Identity.equivFin (data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomSecond)))) =
      presentation.outgoingPhasePair reduction.absoluteClockEdgePhase := by
  let presentation := presentations (schedule.atomAt atom)
  let pair : data.incidence.BottomPortPair (schedule.atomAt atom) :=
    ⟨presentation.bottomFirst, presentation.bottomSecond,
      presentation.bottomFirst_ne_second, presentation.bottomPortsAt_eq_pair⟩
  have different := pair.lineOfPortEdge_ne reduction.moleculeWellFormed.linePathWellFormed
  apply Prod.ext <;> dsimp only [Prod.fst, Prod.snd]
  · rw [originalFrontierState_after_C reduction schedule presentations events ordered,
      Function.update_of_ne different, Function.update_self]
    rfl
  · rw [originalFrontierState_after_C reduction schedule presentations events ordered, Function.update_self]
    rfl

/-- At any original closed-window query, an exact merged C cut reads the
actual ambient trajectory with its ORIGINAL absolute clock origin. -/
theorem originalFrontierState_query
    (named : reduction.lineParticleEquiv = Identity.equivFin)
    (count : ℕ) (query : ℝ≥0) (inWindow : query ∈ associatedReductionTimeWindow data tau)
    (cut : ∀ atom : data.incidence.Atom,
      (events.symm (Sum.inl (schedule.indexOf atom))).val < count ↔
        (reduction.events.eventTime atom : ℝ) < (query : ℝ))
    (particle : Fin data.incidence.lineCount) :
    gamma query particle = Kinetic.freeTransport ((query : ℝ) + reduction.realClockOrigin)
      (originalFrontierState reduction schedule presentations events count particle) := by
  have originalCut : ∀ atom : data.incidence.Atom,
      (schedule.indexOf atom).val < cPrefixCount events count ↔
        (reduction.events.eventTime atom : ℝ) < (query : ℝ) := by
    intro atom
    exact (cPrefixCount_cut events ordered count (schedule.indexOf atom)).trans (cut atom)
  have read := reduction.physicalQuery_eq_freeTransport_scheduledFrontier schedule presentations
    (cPrefixCount events count) (cPrefixCount_le events count) query inWindow originalCut
      (Identity.equivFin.symm particle)
  rwa [named, Equiv.apply_symm_apply] at read

end
end Boltzmann.HardSphere.Section5ChronologicalMixedWord
