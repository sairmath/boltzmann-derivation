module

public import Boltzmann.Molecule.AssociatedReductionInitialBottomPhases
public import Boltzmann.Molecule.AssociatedReductionTrajectoryRecovery

/-!
# Original initial line flight through a closed observation time

An actual normalized associated reduction reads its original bottom edge
until the first atom of that line. The original edge time cell includes
the incoming endpoint. Actual trajectory recovery and the derived bottom
phase identify this flight with transport of the physical initial phase.
Other lines may have arbitrary events; empty lines keep their full carrier.
No free-flight, bottom-phase alignment or global admissibility is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AssociatedTopologicalReduction
open Classical Set Boltzmann.HardSphere
open scoped NNReal
noncomputable section

/-- If every original atom on a line is at or after the observation, the
actual particle reads free transport of its initial phase, including the
incoming first-event value. This uses the existing actual reduction. -/
theorem eq_freeTransport_initial_of_no_prior_line_atom
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {gamma : RawTrajectory d data.incidence.lineCount}
    (r : AssociatedTopologicalReduction data epsilon gamma tau)
    (line : data.incidence.Line) (time : ℝ≥0)
    (bounded : time ≤ associatedTransportTime data tau)
    (noPrior : ∀ atom : data.incidence.Atom,
      data.incidence.AtomOnLine atom line → time ≤ r.events.eventTime atom) :
    gamma time (r.lineParticleEquiv line) =
      Kinetic.freeTransport (time : ℝ) (gamma 0 (r.lineParticleEquiv line)) := by
  let path := r.moleculeWellFormed.linePathWellFormed
  let bottom := (path.lineEnds.bottomEndOf line).1
  let times : Definition73RealAtomTimes data.incidence := fun atom => r.events.eventTime atom
  have cell : time ∈ definition73EdgeTimeCell times bottom := by
    constructor
    · intro atom incidence
      by_cases empty : data.incidence.edgeForm bottom = .emptyEnd
      · exact False.elim (path.not_edgeAtAtomOnSide_of_emptyEnd empty atom .top incidence)
      · exact False.elim (path.not_edgeAtAtomOnSide_top_of_bottomEnd
          (path.lineEnds.bottomEndOf line).2 empty atom incidence)
    · intro atom incidence
      obtain ⟨port, atAtom, _, edge⟩ := (data.incidence.edgeAtAtomOnSide_iff _ _ _).mp incidence
      have onLine : data.incidence.AtomOnLine atom line := by
        refine ⟨port, atAtom, ?_⟩
        rw [edge]
        exact path.lineEnds.lineOfEdge_bottomEndOf line
      exact NNReal.coe_le_coe.mpr (noPrior atom onLine)
  have order : ∀ parent child, data.incidence.Parent parent child → times child < times parent := by
    intro parent child relation
    exact NNReal.coe_lt_coe.mpr (r.parent_time_order relation)
  have actual := congrFun (r.eqOn_definition73AssembledTrajectory_localClock ⟨zero_le, bounded⟩)
    (r.lineParticleEquiv line)
  have assembled := path.definition73AssembledTrajectory_of_mem_edgeTimeCell
    r.lineParticleEquiv r.localClockEdgePhase times order bottom time cell
  have owner : data.incidence.lineOfEdge bottom = line := path.lineEnds.lineOfEdge_bottomEndOf line
  rw [owner] at assembled
  have initial : r.localClockEdgePhase bottom = gamma 0 (r.lineParticleEquiv line) :=
    r.localClockEdgePhase_bottomEndOf_eq_initial line
  exact actual.trans (assembled.trans (congrArg (Kinetic.freeTransport (time : ℝ)) initial))

end
end Boltzmann.Molecule.AssociatedTopologicalReduction
