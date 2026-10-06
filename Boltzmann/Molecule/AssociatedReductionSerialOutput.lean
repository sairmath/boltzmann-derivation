module

public import Boltzmann.Molecule.AssociatedReductionCollisionContact
public import Boltzmann.Molecule.Definition73SerialClockOrigin
public import Boltzmann.Molecule.AssociatedReductionClockOrigin

/-!
# Actual associated-reduction serial outputs on both clocks

The actual trajectory-piece phases satisfy the original atom's C/O serial
output equation in its literal first/second port order. C-events use the
derived actual collision pair, local admissibility, and genuine outgoing
phase limits. O-events use equality of the canonical maximal ov-segment
phases across each original serial passage; no grazing exclusion is
required for this unchanged-output identity.

The explicit clock-origin covariance then transports the same equation to
the absolute phases and actual absolute atom times constructed from this
reduction. No phase alignment, particle matching, global admissibility,
unit normal, strict time-window membership or extra choice of physical data
is supplied. These pointwise output equations do not establish that an
arbitrary coordinate state is physically realizable or that the complete
physical indicator equals the singular kernel product.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

namespace AssociatedTopologicalReduction

variable {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
  {gamma : RawTrajectory d N} {tau : ℝ≥0}
  (r : AssociatedTopologicalReduction data epsilon gamma tau)

private theorem serialAt_of_serialPair
    {M : RawIncidence} {atom : M.Atom} {bottom top : M.Port}
    (hserial : M.Definition73SerialPairAt atom bottom top) :
    M.SerialAt atom (M.portEdge bottom) (M.portEdge top) := by
  refine ⟨RawIncidence.edgeAtAtomOnBottom_portEdge hserial.1, ?_, hserial.2.2⟩
  rw [M.edgeAtAtomOnSide_iff]
  exact ⟨top, ((M.mem_topPortsAt atom top).mp hserial.2.1).1,
    ((M.mem_topPortsAt atom top).mp hserial.2.1).2, rfl⟩

/-- Every actual atom satisfies its own unchanged original C/O serial law
on the associated local clock, with both port orders retained exactly. -/
theorem localClockEdgePhase_topPair_eq_serialOutput
    {atom : data.incidence.Atom}
    (presentation : data.incidence.Definition73AtomBranchPresentation atom) :
    (r.localClockEdgePhase (data.incidence.portEdge presentation.topFirst),
      r.localClockEdgePhase (data.incidence.portEdge presentation.topSecond)) =
      definition73SerialOutput (data.incidence.atomKind atom) epsilon
        ((r.events.eventTime atom : ℝ),
          (r.localClockEdgePhase (data.incidence.portEdge presentation.bottomFirst),
            r.localClockEdgePhase (data.incidence.portEdge presentation.bottomSecond))) := by
  cases hkind : data.incidence.atomKind atom with
  | C => exact r.localClockEdgePhase_topPair_eq_collisionSerialOutput presentation hkind
  | O =>
      change (r.localClockEdgePhase (data.incidence.portEdge presentation.topFirst),
        r.localClockEdgePhase (data.incidence.portEdge presentation.topSecond)) =
        (r.localClockEdgePhase (data.incidence.portEdge presentation.bottomFirst),
          r.localClockEdgePhase (data.incidence.portEdge presentation.bottomSecond))
      exact Prod.ext
        (r.localClockEdgePhase_eq_of_oSerial hkind
          (serialAt_of_serialPair presentation.first_serial)).symm
        (r.localClockEdgePhase_eq_of_oSerial hkind
          (serialAt_of_serialPair presentation.second_serial)).symm

/-- The explicit simultaneous time/phase origin change preserves each
actual atom's exact serial law on the absolute paper clock. -/
theorem absoluteClockEdgePhase_topPair_eq_serialOutput
    {atom : data.incidence.Atom}
    (presentation : data.incidence.Definition73AtomBranchPresentation atom) :
    (r.absoluteClockEdgePhase (data.incidence.portEdge presentation.topFirst),
      r.absoluteClockEdgePhase (data.incidence.portEdge presentation.topSecond)) =
      definition73SerialOutput (data.incidence.atomKind atom) epsilon
        (r.absoluteClockAtomTimes atom,
          (r.absoluteClockEdgePhase (data.incidence.portEdge presentation.bottomFirst),
            r.absoluteClockEdgePhase (data.incidence.portEdge presentation.bottomSecond))) := by
  unfold absoluteClockEdgePhase absoluteClockAtomTimes
  rw [definition73SerialOutput_clockOrigin (data.incidence.atomKind atom)
    epsilon (r.events.eventTime atom : ℝ) r.realClockOrigin
    (r.localClockEdgePhase (data.incidence.portEdge presentation.bottomFirst),
      r.localClockEdgePhase (data.incidence.portEdge presentation.bottomSecond))]
  have h := congrArg
    (fun pair : PhasePoint d × PhasePoint d ↦
      (Kinetic.freeTransport (-r.realClockOrigin) pair.1,
        Kinetic.freeTransport (-r.realClockOrigin) pair.2))
    (r.localClockEdgePhase_topPair_eq_serialOutput presentation)
  exact h

end AssociatedTopologicalReduction

end

end Boltzmann.Molecule
