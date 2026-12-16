module

public import Boltzmann.Molecule.ODeletionAdmissibleNormalization

/-!
# Isomorphism invariance of the O-deletion domain

The exact local domain of Definition-3.10 O-deletion depends only on atom
kinds, edge forms, and side-resolved incidence.  All three are preserved and
reflected by a complete molecule-data isomorphism.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

private theorem noFixedEndIncidentToOAtom_target_of_iso
    {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    (sourceNoFixed : NoFixedEndIncidentToOAtom source) :
    NoFixedEndIncidentToOAtom target := by
  intro targetAtom side targetEdge targetIncidence targetFixed
  let sourceAtomRaw := iso.incidenceIso.atomEquiv.symm targetAtom.1
  have sourceAtomKind : source.incidence.atomKind sourceAtomRaw = .O := by
    have mapped := iso.incidenceIso.atomKind_map sourceAtomRaw
    rw [iso.incidenceIso.atomEquiv.apply_symm_apply targetAtom.1] at mapped
    exact mapped.symm.trans targetAtom.2
  let sourceAtom : source.incidence.OAtom :=
    ⟨sourceAtomRaw, sourceAtomKind⟩
  let sourceEdge := iso.incidenceIso.edgeEquiv.symm targetEdge
  have sourceIncidence : source.incidence.EdgeAtAtomOnSide
      sourceAtom.1 side sourceEdge := by
    exact iso.incidenceIso.symm.edgeAtAtomOnSide targetIncidence
  have sourceFixed : source.incidence.edgeForm sourceEdge =
      .nonemptyEnd .fixed := by
    have mapped := iso.incidenceIso.edgeForm_map sourceEdge
    rw [iso.incidenceIso.edgeEquiv.apply_symm_apply targetEdge] at mapped
    exact mapped.symm.trans targetFixed
  exact sourceNoFixed sourceAtom side sourceEdge sourceIncidence sourceFixed

/-- The exact local domain of complete O-deletion is invariant and reflected
by every complete molecule-data isomorphism. -/
theorem MoleculeDataIso.noFixedEndIncidentToOAtom_iff
    {source target : MoleculeData}
    (iso : MoleculeDataIso source target) :
    NoFixedEndIncidentToOAtom target ↔
      NoFixedEndIncidentToOAtom source := by
  exact ⟨
    noFixedEndIncidentToOAtom_target_of_iso iso.symm,
    noFixedEndIncidentToOAtom_target_of_iso iso⟩

end

end Boltzmann.Molecule
