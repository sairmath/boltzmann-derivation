module

public import Boltzmann.Molecule.ODeletionCSkeleton
public import Boltzmann.Molecule.ActualTerminalAtomPartition

/-!
# Retained mixed-atom allocation across actual original O deletion

The remaining native-word source needs the actual deletion/cut square.
The existing maximal-class equivalence already preserves every original
ov-class, including an isolated empty line. Its published side-incidence
consumer, however, only covers C atoms. Here the SAME exact edge/atom/class
maps transport side incidence at EVERY retained atom, including O atoms.

The second theorem applies that square to a literal original atom fiber of
an existing CutTree terminal. It gives both selected and nonselected class
incidence after deleting the site, with no target-tree or owner oracle.
This is the finite mixed-class allocation prerequisite for (8.5)--(8.6),
not a new definition of a contact-source marginal.

The removed site is explicitly excluded from both surviving atom carriers.
Its replacement edges and empty classes are not discarded by the class map.
No equality of first owners, native correlated boundary measures, or the
complete joint source/remaining-word law is asserted. In particular, one
cannot delete a fixed-end normal terminal using a certificate for a full
original molecule, or replace all surviving classes by independent volume.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNormalOJointStep

open Classical
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition

noncomputable section

private theorem edge_mem_mapped_class_iff
    {source target : MoleculeData} (deletion : ODeletion source target)
    (segment : source.incidence.CSkeletonEdge) (edge : source.incidence.Edge) :
    deletion.edgeMap edge ∈ (deletion.cSkeletonEdgeEquiv segment).val ↔
      edge ∈ segment.val := by
  constructor
  · intro member
    have mapped : deletion.cSkeletonEdgeEquiv segment =
        deletion.cSkeletonEdgeEquiv (source.incidence.maximalOvSegmentOf edge) := by
      rw [deletion.cSkeletonEdgeEquiv_maximalOvSegmentOf]
      exact target.incidence.eq_maximalOvSegmentOf_of_mem _ member
    have original := deletion.cSkeletonEdgeEquiv.injective mapped
    rw [original]
    exact source.incidence.mem_maximalOvSegmentOf edge
  · intro member
    have original := source.incidence.eq_maximalOvSegmentOf_of_mem segment member
    rw [original, deletion.cSkeletonEdgeEquiv_maximalOvSegmentOf]
    exact target.incidence.mem_maximalOvSegmentOf (deletion.edgeMap edge)

/-- The exact class/atom incidence square at ALL retained C/O atoms.
Only the actual certified deletion is supplied; the target incidence is
lifted through its literal port map, not postulated or inferred from counts. -/
theorem retained_class_incidence_onSide_iff
    {source target : MoleculeData} (deletion : ODeletion source target)
    (segment : source.incidence.CSkeletonEdge)
    (atom : RetainedODeletionAtom deletion.site) (side : Side) :
    target.incidence.CSkeletonEdgeIncidentAtOnSide
        (deletion.cSkeletonEdgeEquiv segment) (deletion.atomEquiv atom) side ↔
      source.incidence.CSkeletonEdgeIncidentAtOnSide segment atom.val side := by
  constructor
  · rintro ⟨targetEdge, member, incident⟩
    obtain ⟨edge, lifted, sameEdge⟩ := deletion.exists_edgeAtAtomOnSide_of_target
      (deletion.atomEquiv atom) side targetEdge incident
    have sourceMember : edge ∈ segment.val :=
      (edge_mem_mapped_class_iff deletion segment edge).mp (sameEdge.symm ▸ member)
    refine ⟨edge, sourceMember, ?_⟩
    simpa only [Equiv.symm_apply_apply] using lifted
  · rintro ⟨edge, member, incident⟩
    exact ⟨deletion.edgeMap edge,
      (edge_mem_mapped_class_iff deletion segment edge).mpr member,
      deletion.edgeAtAtomOnSide_map atom.val atom.property incident⟩

/-- Actual terminal-fiber allocation after original deletion, for BOTH
sides of the cut selection. All retained O atoms participate. A target
CutTree, preserved owner or unchanged affected-class premise is not supplied. -/
theorem actual_terminal_retained_allocation_iff
    {source target : MoleculeData} {wf : source.WellFormed}
    (tree : CutTree source wf) (terminal : TerminalComponent tree)
    (deletion : ODeletion source target)
    (segment : source.incidence.CSkeletonEdge) (side : Side) :
    let selection : Finset target.incidence.Atom := Finset.univ.filter
      (fun atom => (deletion.atomEquiv.symm atom).val ∈ terminalAtomFiber tree terminal)
    ((∃ atom ∈ selection, target.incidence.CSkeletonEdgeIncidentAtOnSide
        (deletion.cSkeletonEdgeEquiv segment) atom side) ↔
      ∃ atom : RetainedODeletionAtom deletion.site,
        atom.val ∈ terminalAtomFiber tree terminal ∧
          source.incidence.CSkeletonEdgeIncidentAtOnSide segment atom.val side) ∧
    ((∃ atom, atom ∉ selection ∧ target.incidence.CSkeletonEdgeIncidentAtOnSide
        (deletion.cSkeletonEdgeEquiv segment) atom side) ↔
      ∃ atom : RetainedODeletionAtom deletion.site,
        atom.val ∉ terminalAtomFiber tree terminal ∧
          source.incidence.CSkeletonEdgeIncidentAtOnSide segment atom.val side) := by
  classical
  intro selection
  have member (atom : target.incidence.Atom) :
      atom ∈ selection ↔
        (deletion.atomEquiv.symm atom).val ∈ terminalAtomFiber tree terminal := by
    simp only [selection, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · constructor
    · rintro ⟨atom, selected, incident⟩
      refine ⟨deletion.atomEquiv.symm atom, (member atom).mp selected, ?_⟩
      apply (retained_class_incidence_onSide_iff deletion segment
        (deletion.atomEquiv.symm atom) side).mp
      simpa only [Equiv.apply_symm_apply] using incident
    · rintro ⟨atom, selected, incident⟩
      refine ⟨deletion.atomEquiv atom, (member _).mpr ?_,
        (retained_class_incidence_onSide_iff deletion segment atom side).mpr incident⟩
      simpa only [Equiv.symm_apply_apply] using selected
  · constructor
    · rintro ⟨atom, unselected, incident⟩
      refine ⟨deletion.atomEquiv.symm atom,
        fun selected => unselected ((member atom).mpr selected), ?_⟩
      apply (retained_class_incidence_onSide_iff deletion segment
        (deletion.atomEquiv.symm atom) side).mp
      simpa only [Equiv.apply_symm_apply] using incident
    · rintro ⟨atom, unselected, incident⟩
      refine ⟨deletion.atomEquiv atom, ?_,
        (retained_class_incidence_onSide_iff deletion segment atom side).mpr incident⟩
      intro selected
      apply unselected
      simpa only [Equiv.symm_apply_apply] using (member _).mp selected

end

end Boltzmann.Molecule.ActualNormalOJointStep
