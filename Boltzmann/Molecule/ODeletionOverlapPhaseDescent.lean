module

public import Boltzmann.Molecule.Definition75UpperRepresentativePhaseTransport
public import Boltzmann.Molecule.Definition73RegularOvSegmentPhases

/-!
# Original O-copy phases descend through actual deletion

Locked Definition 8.12(1) and Proposition 8.13, printed pages 71--72,
identify the two original edges on each deleted serial strand with its
literal replacement. The existing upper-representative transport already
reads every retained representative. Here the ordered O-copy equations
alone identify the two excluded lower representatives with their uppers.


The conclusion covers EVERY original edge under the certified edgeMap,
including replacement fibers and empty ends. Only the deleted atom's copy
equation is used from the stated original O-copy family. No regular-contact,
radial, diameter, clock, normal, source-measure or fixed-fiber assumption is
introduced. This is a pointwise phase identity, not a measure comparison or
a realization of a general legal operation sequence.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ODeletion

open Classical

noncomputable section

private theorem serialAt_of_overlap_presentation_pair
    {M : RawIncidence} {atom : M.Atom} {lower upper : M.Port}
    (serial : M.Definition73SerialPairAt atom lower upper) :
    M.SerialAt atom (M.portEdge lower) (M.portEdge upper) := by
  refine ⟨RawIncidence.edgeAtAtomOnBottom_portEdge serial.1, ?_, serial.2.2⟩
  rw [M.edgeAtAtomOnSide_iff]
  exact ⟨upper, ((M.mem_topPortsAt atom upper).mp serial.2.1).1,
    ((M.mem_topPortsAt atom upper).mp serial.2.1).2, rfl⟩

private theorem edgePhase_eq_of_overlapCopies_serialAt
    {M : RawIncidence} {d : ℕ} {atom : M.Atom}
    (hpath : M.LinePathWellFormed)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (copies : presentation.outgoingPhasePair phases =
      presentation.incomingPhasePair phases)
    {lower upper : M.Edge} (serial : M.SerialAt atom lower upper) :
    phases lower = phases upper := by
  rcases (M.edgeAtAtomOnSide_iff atom .bottom lower).mp serial.1 with
    ⟨port, atom_eq, side_eq, edge_eq⟩
  have member := (M.mem_bottomPortsAt atom port).mpr ⟨atom_eq, side_eq⟩
  rcases presentation.bottom_exhaustive port member with first | second
  · have lower_eq : lower = M.portEdge presentation.bottomFirst := by
      rw [← edge_eq, first]
    have edges_eq := M.serialAt_edges_eq_of_same_atom_line hpath
      (line := M.lineOfEdge lower) rfl (by rw [lower_eq]) serial
      (serialAt_of_overlap_presentation_pair presentation.first_serial)
    rw [edges_eq.1, edges_eq.2]
    exact congrArg Prod.fst copies.symm
  · have lower_eq : lower = M.portEdge presentation.bottomSecond := by
      rw [← edge_eq, second]
    have edges_eq := M.serialAt_edges_eq_of_same_atom_line hpath
      (line := M.lineOfEdge lower) rfl (by rw [lower_eq]) serial
      (serialAt_of_overlap_presentation_pair presentation.second_serial)
    rw [edges_eq.1, edges_eq.2]
    exact congrArg Prod.snd copies.symm

/-- Original ordered O copies suffice for the actual deletion transport to
read every source edge at its literal image, without regular contact. -/
theorem upperRepresentativePhaseTransport_apply_edgeMap_of_overlapCopies
    {source target : MoleculeData} {d : ℕ}
    (deletion : ODeletion source target)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (phases : Definition73AllEdgePhaseConfiguration d source.incidence)
    (copies : ∀ atom : source.incidence.Atom,
      source.incidence.atomKind atom = .O →
      (presentations atom).outgoingPhasePair phases =
        (presentations atom).incomingPhasePair phases)
    (edge : source.incidence.Edge) :
    deletion.upperRepresentativePhaseTransport phases (deletion.edgeMap edge) =
      phases edge := by
  have hpath := deletion.sourceWellFormed.linePathWellFormed
  have localCopy := copies deletion.site.atom deletion.site.isO
  by_cases first : edge = deletion.site.first.lower
  · rw [first, deletion.edgeMap_first_lower,
      deletion.upperRepresentativePhaseTransport_firstReplacement]
    exact (edgePhase_eq_of_overlapCopies_serialAt hpath
      (presentations deletion.site.atom) phases localCopy deletion.site.first.serial).symm
  · by_cases second : edge = deletion.site.second.lower
    · rw [second, deletion.edgeMap_second_lower,
        deletion.upperRepresentativePhaseTransport_secondReplacement]
      exact (edgePhase_eq_of_overlapCopies_serialAt hpath
        (presentations deletion.site.atom) phases localCopy deletion.site.second.serial).symm
    · exact deletion.upperRepresentativePhaseTransport_apply_edgeMap phases
        ⟨edge, first, second⟩

end

end Boltzmann.Molecule.ODeletion
