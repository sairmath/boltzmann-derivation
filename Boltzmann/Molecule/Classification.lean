module

public import Boltzmann.Molecule.Layering

/-!
# Basic molecule classifications and cardinalities

This file implements paper Definitions 3.2, 3.6(2), and 3.12. Fullness means
exactly that no fixed end is present; it does not remove empty or free ends. A
C-molecule means exactly that every atom is a collision atom. The numerical
quantities are derived from the finite identity carriers and the already
defined root-line predicate.
-/

@[expose] public section

namespace Boltzmann.Molecule

namespace RawIncidence

/-- Paper Definition 3.2: a molecule is full when it has no fixed end. -/
def IsFull (M : RawIncidence) : Prop :=
  M.fixedEndEdges = ∅

/-- Paper Definition 3.12: every atom of a C-molecule is a collision atom. -/
def IsCMolecule (M : RawIncidence) : Prop :=
  ∀ atom : M.Atom, M.atomKind atom = .C

theorem isFull_iff_no_fixedEnd (M : RawIncidence) :
    M.IsFull ↔ ∀ edge : M.Edge, M.edgeForm edge ≠ .nonemptyEnd .fixed := by
  constructor
  · intro hFull edge hFixed
    have hmem : edge ∈ M.fixedEndEdges := by simp [hFixed]
    rw [IsFull] at hFull
    rw [hFull] at hmem
    simp at hmem
  · intro hNoFixed
    ext edge
    simp [hNoFixed edge]

theorem isFull_iff_fixedEndEdges_card_zero (M : RawIncidence) :
    M.IsFull ↔ M.fixedEndEdges.card = 0 := by
  exact Finset.card_eq_zero.symm.trans Iff.rfl

theorem isCMolecule_iff_overlapAtoms_eq_empty (M : RawIncidence) :
    M.IsCMolecule ↔ M.overlapAtoms = ∅ := by
  constructor
  · intro hC
    ext atom
    simp [hC atom]
  · intro hEmpty atom
    cases hkind : M.atomKind atom with
    | C => rfl
    | O =>
        have hmem : atom ∈ M.overlapAtoms := by simp [hkind]
        rw [hEmpty] at hmem
        simp at hmem

theorem IsCMolecule.collisionAtoms_eq_atomFinset {M : RawIncidence}
    (h : M.IsCMolecule) : M.collisionAtoms = M.atomFinset := by
  ext atom
  simp [h atom]

/-- Definition 3.6's number `|M|` of atoms. -/
def atomNumber (M : RawIncidence) : ℕ :=
  M.atomFinset.card

/-- Definition 3.6's number `|M|_O` of overlap atoms. -/
def overlapAtomNumber (M : RawIncidence) : ℕ :=
  M.overlapAtoms.card

/-- Definition 3.6's number `|M|_p` of particle lines. -/
def particleLineNumber (M : RawIncidence) : ℕ :=
  M.lineFinset.card

@[simp] theorem atomNumber_eq_atomCount (M : RawIncidence) :
    M.atomNumber = M.atomCount := by
  simp [atomNumber]

@[simp] theorem particleLineNumber_eq_lineCount (M : RawIncidence) :
    M.particleLineNumber = M.lineCount := by
  simp [particleLineNumber]

theorem IsCMolecule.overlapAtomNumber_eq_zero {M : RawIncidence}
    (h : M.IsCMolecule) : M.overlapAtomNumber = 0 := by
  rw [overlapAtomNumber, (M.isCMolecule_iff_overlapAtoms_eq_empty).mp h]
  rfl

end RawIncidence

namespace LayerData

/-- Definition 3.6's number `|M|_r` of root particle lines. -/
def rootLineNumber {M : RawIncidence} (data : LayerData M) : ℕ :=
  data.rootLines.card

/-- Definition 3.6's number `|M|_(p\r)` of non-root particle lines. -/
def nonrootLineNumber {M : RawIncidence} (data : LayerData M) : ℕ :=
  data.nonrootLines.card

theorem rootLines_union_nonrootLines {M : RawIncidence}
    (data : LayerData M) :
    data.rootLines ∪ data.nonrootLines = M.lineFinset := by
  rw [nonrootLines]
  exact Finset.union_sdiff_of_subset (by
    intro line _
    exact M.mem_lineFinset line)

theorem disjoint_rootLines_nonrootLines {M : RawIncidence}
    (data : LayerData M) :
    Disjoint data.rootLines data.nonrootLines := by
  rw [nonrootLines]
  exact Finset.disjoint_sdiff

theorem rootLineNumber_add_nonrootLineNumber {M : RawIncidence}
    (data : LayerData M) :
    data.rootLineNumber + data.nonrootLineNumber = M.particleLineNumber := by
  rw [rootLineNumber, nonrootLineNumber, ← Finset.card_union_of_disjoint
    data.disjoint_rootLines_nonrootLines]
  rw [data.rootLines_union_nonrootLines]
  rfl

end LayerData

end Boltzmann.Molecule
