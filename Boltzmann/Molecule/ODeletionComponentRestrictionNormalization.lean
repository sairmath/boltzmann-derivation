module

public import Boltzmann.Molecule.ComponentRestriction
public import Boltzmann.Molecule.ODeletionAdmissibleNormalization

/-!
# O-deletion normalization under component restriction

Restriction to a union of complete molecule components preserves the exact
local domain of Definition-3.10 O-deletion.  This is a carrier-level fact:
the restriction realization preserves atom kinds, edge forms, and
side-resolved incidence.  It does not require the source to be full.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

namespace ComponentRestrictionRealization

variable {source target : MoleculeData}
  {components : Finset source.incidence.MoleculeComponent}

/-- Restriction to complete components preserves the absence of fixed ends at
O-atoms, the exact local domain of complete O-deletion. -/
theorem target_noFixedEndIncidentToOAtom
    (realization : ComponentRestrictionRealization source target components)
    (sourceNoFixed : NoFixedEndIncidentToOAtom source) :
    NoFixedEndIncidentToOAtom target := by
  intro targetAtom side targetEdge targetIncidence targetFixed
  let sourceAtom := realization.atomEquiv.symm targetAtom.1
  let sourceEdge := realization.edgeEquiv.symm targetEdge
  have sourceAtomKind :
      source.incidence.atomKind sourceAtom.1 = .O := by
    have kindMap := realization.atomKind_map sourceAtom
    rw [realization.atomEquiv.apply_symm_apply targetAtom.1] at kindMap
    exact kindMap.symm.trans targetAtom.2
  have sourceIncidence : source.incidence.EdgeAtAtomOnSide
      sourceAtom.1 side sourceEdge.1 := by
    apply (realization.edgeAtAtomOnSide_iff
      sourceAtom side sourceEdge).mp
    simpa [sourceAtom, sourceEdge] using targetIncidence
  have sourceFixed : source.incidence.edgeForm sourceEdge.1 =
      .nonemptyEnd .fixed := by
    have formMap := realization.edgeForm_map sourceEdge
    rw [realization.edgeEquiv.apply_symm_apply targetEdge] at formMap
    exact formMap.symm.trans targetFixed
  exact sourceNoFixed ⟨sourceAtom.1, sourceAtomKind⟩ side sourceEdge.1
    sourceIncidence sourceFixed

end ComponentRestrictionRealization

end

end Boltzmann.Molecule
