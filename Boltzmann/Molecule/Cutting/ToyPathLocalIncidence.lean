module

public import Boltzmann.Molecule.Cutting.ToyPathLocalPieces

/-!
# The original empty upper lines of the local path piece

The two upper continuations use the existing empty-line identity and the
fixed native union injections. Every incident upper atom lies in the core,
so its line label is within the original core interval. In particular the
two displayed continuation lines have no upper atom. Their inequality is
witnessed by their retained labels, not by a line-count argument.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathLocal

open Boltzmann.HardSphere

noncomputable section

/-- The first original empty tail, through the inner right and outer left maps. -/
def firstEmptyLine (m k : ℕ) (R : Finset ℕ) : (upper m k R).data.incidence.Line :=
  RawIncidence.inlLine (upperFirst m k R).data.incidence
    (equation588RootedEmptyLineMolecule k (2 * m + 4)).data.incidence
    (RawIncidence.inrLine (ToyPathCore.reroot m k R).data.incidence
      (equation588RootedEmptyLineMolecule k (2 * m + 3)).data.incidence
      equation588RootedEmptyLine)

/-- The second original empty tail, through the outer right map. -/
def secondEmptyLine (m k : ℕ) (R : Finset ℕ) : (upper m k R).data.incidence.Line :=
  RawIncidence.inrLine (upperFirst m k R).data.incidence
    (equation588RootedEmptyLineMolecule k (2 * m + 4)).data.incidence
    equation588RootedEmptyLine

@[simp] theorem firstEmptyLine_label (m k : ℕ) (R : Finset ℕ) :
    (upper m k R).labels (firstEmptyLine m k R) = 2 * m + 3 :=
  upper_label_first_empty m k R _

@[simp] theorem secondEmptyLine_label (m k : ℕ) (R : Finset ℕ) :
    (upper m k R).labels (secondEmptyLine m k R) = 2 * m + 4 :=
  upper_label_second_empty m k R _

/-- The literal different labels distinguish the two actual empty lines. -/
theorem emptyLines_ne (m k : ℕ) (R : Finset ℕ) :
    firstEmptyLine m k R ≠ secondEmptyLine m k R := by
  intro heq
  have hlabel := congrArg (upper m k R).labels heq
  rw [firstEmptyLine_label, secondEmptyLine_label] at hlabel
  omega

/-- Any actual incident upper atom and line come from the core, since both
appended original summands have empty atom carriers. -/
theorem upper_incident_label_le_core (m k : ℕ) (R : Finset ℕ)
    {atom : (upper m k R).data.incidence.Atom}
    {line : (upper m k R).data.incidence.Line}
    (h : (upper m k R).data.incidence.AtomOnLine atom line) :
    (upper m k R).labels line ≤ 2 * m + 2 := by
  rcases RawIncidence.atomOnLine_disjointUnion_cases
      (upperFirst m k R).data.incidence
      (equation588RootedEmptyLineMolecule k (2 * m + 4)).data.incidence h with
    ⟨innerAtom, innerLine, _hatom, hline, hinner⟩ | ⟨emptyAtom, _⟩
  · rcases RawIncidence.atomOnLine_disjointUnion_cases
        (ToyPathCore.reroot m k R).data.incidence
        (equation588RootedEmptyLineMolecule k (2 * m + 3)).data.incidence hinner with
      ⟨coreAtom, coreLine, _hcoreAtom, hcoreLine, _hcore⟩ | ⟨emptyAtom, _⟩
    · rw [hline, hcoreLine, upper_label_core]
      have hbound := coreLine.val.isLt
      change coreLine.val.val < 2 * m + 2 at hbound
      omega
    · exact Fin.elim0 emptyAtom.val
  · exact Fin.elim0 emptyAtom.val

/-- Neither of the two actual upper continuation lines has an upper atom. -/
theorem emptyLines_no_atom (m k : ℕ) (R : Finset ℕ)
    (line : (upper m k R).data.incidence.Line)
    (hline : line = firstEmptyLine m k R ∨ line = secondEmptyLine m k R)
    (atom : (upper m k R).data.incidence.Atom) :
    ¬ (upper m k R).data.incidence.AtomOnLine atom line := by
  intro hon
  have hle := upper_incident_label_le_core m k R hon
  rcases hline with rfl | rfl
  · rw [firstEmptyLine_label] at hle
    omega
  · rw [secondEmptyLine_label] at hle
    omega

end

end Boltzmann.Molecule.ToyPathLocal
