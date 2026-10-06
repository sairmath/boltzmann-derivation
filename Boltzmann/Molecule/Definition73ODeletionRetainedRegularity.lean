module

public import Boltzmann.Molecule.Definition73RegularPresentationInvariance
public import Boltzmann.Molecule.Definition73ODeletionPhaseDescent
public import Boltzmann.Molecule.Definition75RetainedAtomPresentation

/-!
# Actual O-deletion transports every retained regular-contact condition

Locked source: arXiv:2408.07818v3, Definition 3.10 and Definition 7.3(2),
equations (7.3)--(7.4), printed pages 28 and 64. Deleting one O-atom
retains every other atom's actual kind, four ports and serial partners.
The target state below uses the existing upper-representative phase
transport and reads time at the literal inverse retained-atom name.

An arbitrary genuine target presentation is pulled back by the existing
port equivalence. Its source regular-contact condition follows from the
proved presentation invariance, not from a supplied choice of matching
ports. The actual port-edge commuting law and the all-edge phase-descent
reader then identify the two incoming and two outgoing coordinates.

The source complete regularity also supplies the deleted O-atom's genuine
serial phase equalities, including lower edges used by retained atoms.
There is no assumed target regularity, target phase assignment, alignment,
time order, time injectivity, fullness or positive diameter. All original
real times and C/O kinds are retained at their actual surviving atoms.
No trajectory, prescribed dynamics, singular-measure or Proposition 7.5
identity is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ODeletion

open Classical Set RawIncidence.Definition73AtomBranchPresentation

noncomputable section

variable {source target : MoleculeData} {d : ℕ}

/-- The literal deleted state is regular at every retained atom for any
genuine target family, with all four phase readers derived from actual ports. -/
theorem all_mem_regularContactStateSet_upperRepresentativePhaseTransport
    (deletion : ODeletion source target)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (hregular : ∀ atom,
      state ∈ (sourcePresentations atom).definition73RegularContactStateSet epsilon) :
    ∀ atom, (deletion.upperRepresentativePhaseTransport state.1,
        fun current ↦ state.2 (deletion.atomEquiv.symm current).1) ∈
      (targetPresentations atom).definition73RegularContactStateSet epsilon := by
  have portReader (port : target.incidence.Port) :
      deletion.upperRepresentativePhaseTransport state.1 (target.incidence.portEdge port) =
        state.1 (source.incidence.portEdge (deletion.portEquiv.symm port).1) := by
    have edgeMap := deletion.portEdge_map (deletion.portEquiv.symm port)
    simp only [Equiv.apply_symm_apply] at edgeMap
    rw [edgeMap]
    exact deletion.upperRepresentativePhaseTransport_apply_edgeMap_of_regular
      sourcePresentations epsilon state hregular _
  intro atom
  let presentation := targetPresentations atom
  let pullback := deletion.pullbackDefinition73AtomBranchPresentation presentation
  have sourceRegular : state ∈ pullback.definition73RegularContactStateSet epsilon := by
    rw [← definition73RegularContactStateSet_eq_of_presentation
      deletion.sourceWellFormed.linePathWellFormed
      (sourcePresentations (deletion.atomEquiv.symm atom).1) pullback epsilon]
    exact hregular _
  have incoming :
      presentation.incomingPhasePair (deletion.upperRepresentativePhaseTransport state.1) =
        pullback.incomingPhasePair state.1 :=
    Prod.ext (portReader presentation.bottomFirst) (portReader presentation.bottomSecond)
  have outgoing :
      presentation.outgoingPhasePair (deletion.upperRepresentativePhaseTransport state.1) =
        pullback.outgoingPhasePair state.1 :=
    Prod.ext (portReader presentation.topFirst) (portReader presentation.topSecond)
  have kind : target.incidence.atomKind atom =
      source.incidence.atomKind (deletion.atomEquiv.symm atom).1 := by
    simpa only [Equiv.apply_symm_apply] using
      deletion.atomKind_map (deletion.atomEquiv.symm atom)
  change (deletion.upperRepresentativePhaseTransport state.1,
      fun current : target.incidence.Atom ↦ state.2 (deletion.atomEquiv.symm current).1) ∈
    presentation.definition73RegularContactStateSet epsilon
  simpa only [definition73RegularContactStateSet, Set.mem_ofPred_eq,
    incoming, outgoing, kind] using sourceRegular

end

end Boltzmann.Molecule.ODeletion
