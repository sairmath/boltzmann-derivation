module

public import Boltzmann.Molecule.Definition73AtomOutputHistoryCoordinates

/-!
# Exact raw-state recovery on one-atom molecules, with empty spectators

The free output of a terminal cut has one actual atom but may also have
empty lines. Equality of the local collision pair and time alone is not
equality of the full output: every empty-bottom phase must also be retained.
The existing bottom/output history equivalence gives exact recovery from
the ordered incoming and outgoing pairs, the real clock, and the literal
empty-bottom phases. No measure, support or mass premise is introduced.

This is a coordinate tool for Proposition 8.14's independently constructed
free source. Its one-atom premise must be instantiated with the proved
actual output count, never assumed for a general cut.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.SingleAtomRawStateExt

open Classical

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- Every literal bottom is either empty or belongs to the ordered input
pair of the sole atom. The given phase identities therefore cover ALL
bottom coordinates, including empty spectators. -/
theorem bottomPhase_eq_of_singleAtom
    (atom : M.Atom) (onlyAtom : ∀ other : M.Atom, other = atom)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (first second : Definition73AllEdgePhaseConfiguration d M)
    (incoming : presentation.incomingPhasePair first = presentation.incomingPhasePair second)
    (empty : ∀ bottom : M.BottomEnd, M.edgeForm bottom.val = .emptyEnd →
      first bottom.val = second bottom.val) :
    definition73BottomEndPhaseRestriction first = definition73BottomEndPhaseRestriction second := by
  funext bottom
  rcases ((M.isBottomEnd_iff bottom.val).mp bottom.property).2 with form | ⟨port, member, side⟩
  · exact empty bottom form
  · have atAtom : port ∈ M.bottomPortsAt atom :=
      (M.mem_bottomPortsAt atom port).mpr ⟨onlyAtom (M.portAtom port), side⟩
    have edge : M.portEdge port = bottom.val := (M.mem_portsOfEdge bottom.val port).mp member
    rcases presentation.bottom_exhaustive port atAtom with firstPort | secondPort
    · have phase := congrArg Prod.fst incoming
      change first (M.portEdge presentation.bottomFirst) =
        second (M.portEdge presentation.bottomFirst) at phase
      rw [firstPort] at edge
      simpa only [definition73BottomEndPhaseRestriction, edge] using phase
    · have phase := congrArg Prod.snd incoming
      change first (M.portEdge presentation.bottomSecond) =
        second (M.portEdge presentation.bottomSecond) at phase
      rw [secondPort] at edge
      simpa only [definition73BottomEndPhaseRestriction, edge] using phase

/-- Full original edge/time identity, not merely agreement of the local
collision output. Empty spectator bottom phases are explicitly preserved. -/
theorem rawState_eq_of_singleAtom
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (atom : M.Atom) (onlyAtom : ∀ other : M.Atom, other = atom)
    (first second : Definition73AllEdgeRealAssociatedVariables d M)
    (incoming : (presentations atom).incomingPhasePair first.1 =
      (presentations atom).incomingPhasePair second.1)
    (outgoing : (presentations atom).outgoingPhasePair first.1 =
      (presentations atom).outgoingPhasePair second.1)
    (clock : first.2 atom = second.2 atom)
    (empty : ∀ bottom : M.BottomEnd, M.edgeForm bottom.val = .emptyEnd →
      first.1 bottom.val = second.1 bottom.val) : first = second := by
  apply (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).injective
  rw [definition73AtomOutputHistoryMeasurableEquiv_apply,
    definition73AtomOutputHistoryMeasurableEquiv_apply]
  apply Prod.ext
  · exact bottomPhase_eq_of_singleAtom atom onlyAtom (presentations atom)
      first.1 second.1 incoming empty
  · funext other
    rw [onlyAtom other]
    exact Prod.ext outgoing clock

end

end Boltzmann.Molecule.SingleAtomRawStateExt
