module

public import Boltzmann.Molecule.Definition75RetainedAtomPresentation
public import Boltzmann.Molecule.Definition73AllEdgePhaseAttachment
public import Boltzmann.Molecule.ODeletionOverlapPhaseDescent

/-!
# Actual O-deletion preserves all ordered overlap phase copies


For any certified one-step O-deletion, the exact upper-representative phase
transport carries original O-copy equalities to every retained O atom. The
target branch presentations are arbitrary genuine presentations, not assumed
aligned with the source choices. Their actual four-port pullbacks differ
from those choices only by a simultaneous serial-branch swap, which preserves
ordered pair equality. The exact original edge-map descent supplies every
transported phase reader, including the deleted atom's lower representatives.

Only the original O-copy equations are assumed. There is no epsilon, contact,
radial, C-normal, time, source measure or fixed-top conditioning hypothesis.
This is the pointwise invariant for an actual deletion, not an existence
claim for every proposed deletion or a full paper Q/Delta source identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ODeletion

open Classical RawIncidence.Definition73AtomBranchPresentation

noncomputable section

/-- An ordered pair-copy equation is independent of the genuine serial
branch presentation, including its only alternative simultaneous swap. -/
theorem overlapCopies_of_presentation {M : RawIncidence} {d : ℕ} {atom : M.Atom}
    (hpath : M.LinePathWellFormed)
    (first second : M.Definition73AtomBranchPresentation atom)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (copies : first.outgoingPhasePair phases = first.incomingPhasePair phases) :
    second.outgoingPhasePair phases = second.incomingPhasePair phases := by
  rcases direct_or_simultaneouslySwapped hpath second first with direct | swapped
  · rw [outgoingPhasePair_eq_of_direct direct phases,
      incomingPhasePair_eq_of_direct direct phases]
    exact copies
  · rw [outgoingPhasePair_eq_swap_of_simultaneouslySwapped swapped phases,
      incomingPhasePair_eq_swap_of_simultaneouslySwapped swapped phases]
    exact congrArg Prod.swap copies

/-- All original ordered O-copy equalities descend through the actual edge
surgery, for any genuine family of target branch presentations. -/
theorem all_overlapCopies_upperRepresentativePhaseTransport
    {source target : MoleculeData} {d : ℕ}
    (deletion : ODeletion source target)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (phases : Definition73AllEdgePhaseConfiguration d source.incidence)
    (copies : ∀ atom, source.incidence.atomKind atom = .O →
      (sourcePresentations atom).outgoingPhasePair phases =
        (sourcePresentations atom).incomingPhasePair phases) :
    ∀ atom, target.incidence.atomKind atom = .O →
      (targetPresentations atom).outgoingPhasePair
          (deletion.upperRepresentativePhaseTransport phases) =
        (targetPresentations atom).incomingPhasePair
          (deletion.upperRepresentativePhaseTransport phases) := by
  have portReader (port : target.incidence.Port) :
      deletion.upperRepresentativePhaseTransport phases (target.incidence.portEdge port) =
        phases (source.incidence.portEdge (deletion.portEquiv.symm port).1) := by
    have edgeMap := deletion.portEdge_map (deletion.portEquiv.symm port)
    simp only [Equiv.apply_symm_apply] at edgeMap
    rw [edgeMap]
    exact deletion.upperRepresentativePhaseTransport_apply_edgeMap_of_overlapCopies
      sourcePresentations phases copies _
  intro atom isO
  let presentation := targetPresentations atom
  let pullback := deletion.pullbackDefinition73AtomBranchPresentation presentation
  have kind : target.incidence.atomKind atom =
      source.incidence.atomKind (deletion.atomEquiv.symm atom).1 := by
    simpa only [Equiv.apply_symm_apply] using
      deletion.atomKind_map (deletion.atomEquiv.symm atom)
  have pulledCopies : pullback.outgoingPhasePair phases = pullback.incomingPhasePair phases :=
    overlapCopies_of_presentation deletion.sourceWellFormed.linePathWellFormed
      (sourcePresentations (deletion.atomEquiv.symm atom).1) pullback phases
      (copies _ (kind.symm.trans isO))
  have incoming :
      presentation.incomingPhasePair (deletion.upperRepresentativePhaseTransport phases) =
        pullback.incomingPhasePair phases :=
    Prod.ext (portReader presentation.bottomFirst) (portReader presentation.bottomSecond)
  have outgoing :
      presentation.outgoingPhasePair (deletion.upperRepresentativePhaseTransport phases) =
        pullback.outgoingPhasePair phases :=
    Prod.ext (portReader presentation.topFirst) (portReader presentation.topSecond)
  exact outgoing.trans (pulledCopies.trans incoming.symm)

end

end Boltzmann.Molecule.ODeletion
