module

public import Boltzmann.Molecule.ODeletionAdmissibleNormalization

/-!
# Complete O-deletion on full molecules

Locked source: arXiv:2408.07818v3, Definition 3.2, printed page 26.

A full molecule has no fixed end.  In particular no fixed end is incident to
an O-atom, so the local admissibility condition of
`ODeletionAdmissibleNormalization.lean` holds outright and every well-formed
full molecule admits a complete O-deletion chain.

This matters for Section 5.  Fixed ends are introduced in Definition 3.1 and
then do not occur again until Section 7, printed page 64 onward, where they
are created by cutting; every molecule of Sections 3.2 to 5, from the
topological reductions of Definition 3.8 to the families of Definitions 3.20
and 5.7, is full.  The Lean one-layer and exact-`F` carriers of Section 5 do
not record this, which is why the complete-O-deletion premise of the
equation-(5.15) endpoints could not be discharged on them.  On the paper's
domain it is a theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

/-- Definition 3.2: a full molecule has no fixed end at all, hence none at an
O-atom. -/
theorem noFixedEndIncidentToOAtom_of_isFull (data : MoleculeData)
    (hfull : data.IsFull) : NoFixedEndIncidentToOAtom data := by
  intro atom side edge _ hform
  have hmem : edge ∈ data.incidence.fixedEndEdges :=
    (data.incidence.mem_fixedEndEdges edge).2 hform
  have hempty : data.incidence.fixedEndEdges = ∅ := hfull
  rw [hempty] at hmem
  exact absurd hmem (Finset.notMem_empty edge)

/-- Every well-formed full molecule admits a complete O-deletion chain. -/
theorem allODeletedCMolecule_nonempty_of_isFull (data : MoleculeData)
    (wellFormed : data.WellFormed) (hfull : data.IsFull) :
    Nonempty (AllODeletedCMolecule data) :=
  allODeletedCMolecule_nonempty_of_noFixedEndIncidentToOAtom data wellFormed
    (noFixedEndIncidentToOAtom_of_isFull data hfull)

end Boltzmann.Molecule
