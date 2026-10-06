module

public import Boltzmann.HardSphere.ExactPenroseEquation510BoundedDomain
public import Boltzmann.Molecule.ODeletionFullNormalization

/-!
# The full bounded one-layer domain of Section 5

Locked source: arXiv:2408.07818v3, Definition 3.1(1b) and Definition 3.2,
printed pages 25-26; Definition 5.7(3), printed page 41; the first later use
of fixed ends, Section 7, printed page 64.

The equation-(5.15) endpoints on the fixed-`N` bounded domain carry the
premise that every bounded one-layer molecule admits a complete O-deletion.
That premise is not merely unproved: it is refuted as soon as one bounded
molecule has a fixed end incident to an O-atom, and
`ExactPenroseEquation529CanonicalBoundedAdmissibleDeletionSectors.lean`
records that exact-`F` membership permits such a molecule.

The paper's Section 5 molecules have no fixed ends.  Fixed ends are
introduced with Definition 3.1 and appear next in Section 7, where they are
produced by cutting.  So the domain the paper uses in Definition 5.7 and
Proposition 5.10 is the domain of *full* bounded one-layer molecules, and on
that domain the complete-O-deletion premise is a theorem.

This file introduces that domain and proves both halves of the statement:
the premise is impossible on the bounded domain whenever a fixed end sits at
an O-atom, and it is discharged on the full bounded domain.  It does not
restate the equation-(5.15) endpoints on the full domain.  Their definitions
quantify over the bounded domain in about twenty modules, and the Section-5
exact-`F` carrier itself omits fullness, so that correction is a coordinated
change to the shared carriers rather than an addition here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {N ell : ℕ}

/-- Definition 3.2 on the bounded one-layer domain: bounded molecules with no
fixed end. -/
def Definition57FullBoundedOneLayerMolecule (N ell : ℕ) :=
  {M : Definition57BoundedOneLayerMolecule N ell // M.1.molecule.data.IsFull}

/-- The impossible half: one bounded molecule with a fixed end at an O-atom
refutes the universal complete-O-deletion premise of the bounded endpoints. -/
theorem not_forall_allODeletedCMolecule_of_fixedEndAtOAtom
    (M : Definition57BoundedOneLayerMolecule N ell)
    (hbad : ¬ NoFixedEndIncidentToOAtom M.1.molecule.data) :
    IsEmpty (∀ X : Definition57BoundedOneLayerMolecule N ell,
      AllODeletedCMolecule X.1.molecule.data) :=
  ⟨fun globalDeletion =>
    hbad ((allODeletedCMolecule_nonempty_iff_noFixedEndIncidentToOAtom
      M.1.molecule.data M.1.molecule.wellFormed).1 ⟨globalDeletion M⟩)⟩

/-- The discharged half: on the full bounded domain every molecule admits a
complete O-deletion chain. -/
theorem definition57FullBounded_allODeletedCMolecule_nonempty
    (M : Definition57FullBoundedOneLayerMolecule N ell) :
    Nonempty (AllODeletedCMolecule M.1.1.molecule.data) :=
  allODeletedCMolecule_nonempty_of_isFull _ M.1.1.molecule.wellFormed M.2

/-- A complete O-deletion for every full bounded molecule, chosen once.  This
is the object the bounded endpoints call `globalDeletion`, on the domain where
it exists. -/
noncomputable def definition57FullBoundedGlobalDeletion (N ell : ℕ) :
    ∀ M : Definition57FullBoundedOneLayerMolecule N ell,
      AllODeletedCMolecule M.1.1.molecule.data :=
  fun M => Classical.choice (definition57FullBounded_allODeletedCMolecule_nonempty M)

/-- Fullness is what separates the two halves: on the full domain the local
admissibility condition holds for every member. -/
theorem definition57FullBounded_noFixedEndIncidentToOAtom
    (M : Definition57FullBoundedOneLayerMolecule N ell) :
    NoFixedEndIncidentToOAtom M.1.1.molecule.data :=
  noFixedEndIncidentToOAtom_of_isFull _ M.2

end

end Boltzmann.HardSphere
