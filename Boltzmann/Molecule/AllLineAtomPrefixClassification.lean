module

public import Boltzmann.Molecule.AllLineAtomPrefixOriginalBoundsMolecule
public import Boltzmann.Molecule.Classification

/-!
# Fullness and C-kind classification of the actual all-line prefix

Locked source: arXiv:2408.07818v3, Definition 3.2, printed page
26, Definition 3.12, page 29, and Definition 8.1(3), page 68.
The COMPLETE original-bounds prefix has no fixed ends when the original
molecule has no fixed ends. This follows from the actual induced forms:
internal bonds stay bonds, crossing bonds become free nonempty ends,
and inherited non-bond ends keep their ORIGINAL form and status.
Each synthetic empty edge is empty, hence not fixed. No status is retagged.

The target is a C-molecule exactly when every selected original atom is C.
In particular an original C-molecule has a C-molecule prefix. Both
directions use the actual retained-atom naming and literal kind reader,
not a target classification premise or an atom-count argument.

All original lines and the actual original-bounds layer/link completion
remain present, including empty selections and synthetic-empty lines.
Fullness does not mean that bottom ends disappear. These classifications
do not supply a shortened prefix layer convention, a governing oracle,
a prescribed trajectory or a physical-indicator identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- No actual prefix edge is fixed if no original edge is fixed; inherited
statuses are preserved, while actual crossing and synthetic edges are free. -/
theorem allLineAtomPrefixOriginalBoundsMolecule_isFull
    (data : MoleculeData) (hWF : data.WellFormed) (selected : AtomSubmolecule data)
    (hclosed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ selected →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ selected)
    (hfull : data.IsFull) :
    (data.allLineAtomPrefixOriginalBoundsMolecule hWF selected hclosed).IsFull := by
  have original := (data.incidence.isFull_iff_no_fixedEnd).mp hfull
  apply ((data.allLineAtomPrefixRawIncidence selected).isFull_iff_no_fixedEnd).mpr
  intro namedEdge
  obtain ⟨edge, rfl⟩ :=
    (data.allLineAtomPrefixEdgeEquivIdentity selected).surjective namedEdge
  rw [data.allLineAtomPrefixRawIncidence_edgeForm_naming]
  cases edge with
  | inl retained =>
      have noFixed : ∀ form,
          AtomSubmoleculeInducedEdgeForm data selected retained.1 form →
            form ≠ .nonemptyEnd .fixed := by
        intro form induced
        cases induced with
        | internalBond _ => intro impossible; cases impossible
        | crossingBond _ => intro impossible; cases impossible
        | inheritedEnd _ _ => exact original retained.1
      exact noFixed _ (data.allLineAtomPrefixEdgeForm_retained selected retained)
  | inr _ =>
      change EdgeForm.emptyEnd ≠ .nonemptyEnd .fixed
      intro impossible
      cases impossible

/-- Exact selected-only criterion for the actual target C-classification;
unselected original atoms need not be C. -/
theorem allLineAtomPrefixOriginalBoundsMolecule_isCMolecule_iff
    (data : MoleculeData) (hWF : data.WellFormed) (selected : AtomSubmolecule data)
    (hclosed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ selected →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ selected) :
    (data.allLineAtomPrefixOriginalBoundsMolecule hWF selected hclosed).IsCMolecule ↔
      ∀ atom ∈ selected, data.incidence.atomKind atom = .C := by
  constructor
  · intro hC atom member
    exact (data.allLineAtomPrefixRawIncidence_atomKind_naming selected ⟨atom, member⟩).symm.trans
      (hC (data.allLineAtomPrefixAtomEquivIdentity selected ⟨atom, member⟩))
  · intro selectedC atom
    change data.incidence.atomKind
      ((data.allLineAtomPrefixAtomEquivIdentity selected).symm atom).1 = .C
    exact selectedC _ ((data.allLineAtomPrefixAtomEquivIdentity selected).symm atom).2

/-- Every actual descendant-closed prefix of a C-molecule is a C-molecule,
with no assumption about the target atom kinds. -/
theorem allLineAtomPrefixOriginalBoundsMolecule_isCMolecule
    (data : MoleculeData) (hWF : data.WellFormed) (selected : AtomSubmolecule data)
    (hclosed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ selected →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ selected)
    (hC : data.IsCMolecule) :
    (data.allLineAtomPrefixOriginalBoundsMolecule hWF selected hclosed).IsCMolecule :=
  (data.allLineAtomPrefixOriginalBoundsMolecule_isCMolecule_iff hWF selected hclosed).mpr
    (fun atom _ ↦ hC atom)

end

end Boltzmann.Molecule.MoleculeData
