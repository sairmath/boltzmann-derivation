module

public import Boltzmann.Molecule.Connections

/-!
# Root descent into a particle-line set

This file formalizes paper Definition 5.14 and Remark 5.15.  For a molecule
`M` and a subset `H` of its particle lines, the notation `r(M) ↘ H` says
that the component containing every root line contains either another root
line or a line in `H`.

Remark 5.15 explicitly invokes Definition 3.19.  Accordingly, connectivity
through `M` below is `LinesConnectedVia` with the complete atom set of `M`.
Equality is retained as a separate alternative because an empty particle
line need not intersect an atom but still belongs to its own component.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

/-! ## Sharing a component of the complete molecule -/

/-- Two particle lines belong to the same component of `M`: either they are
the same line, or they are connected through the complete atom set in the
exact sense of paper Definition 3.19. -/
def Definition514LinesShareComponent
    (data : MoleculeData)
    (first second : data.incidence.Line) : Prop :=
  first = second ∨
    data.incidence.LinesConnectedVia data.incidence.atomFinset first second

@[simp]
theorem definition514LinesShareComponent_self
    (data : MoleculeData) (line : data.incidence.Line) :
    Definition514LinesShareComponent data line line :=
  Or.inl rfl

theorem definition514LinesShareComponent_symm
    (data : MoleculeData) {first second : data.incidence.Line}
    (h : Definition514LinesShareComponent data first second) :
    Definition514LinesShareComponent data second first := by
  rcases h with rfl | hconnected
  · exact Or.inl rfl
  · exact Or.inr
      (data.incidence.linesConnectedVia_symm data.incidence.atomFinset
        hconnected)

/-! ## Definition 5.14 -/

/-- Paper Definition 5.14: `r(M) ↘ H`.

The type of `H` enforces the printed condition `H ⊆ p(M)`.  The first
alternative requires another root particle line.  The second permits the
line from `H` to be the selected root itself, exactly as the phrase “the
component contains a particle line in `H`” does. -/
def Definition514RootDescendsInto
    (data : MoleculeData) (H : Finset data.incidence.Line) : Prop :=
  ∀ root, root ∈ data.layers.rootLines →
    (∃ otherRoot, otherRoot ∈ data.layers.rootLines ∧
        otherRoot ≠ root ∧
        data.incidence.LinesConnectedVia data.incidence.atomFinset
          root otherRoot) ∨
      ∃ line, line ∈ H ∧
        Definition514LinesShareComponent data root line

/-- A source-readable alias for the notation `r(M) ↘ H`. -/
abbrev RootLinesDescendInto
    (data : MoleculeData) (H : Finset data.incidence.Line) : Prop :=
  Definition514RootDescendsInto data H

/-! ## Remark 5.15 -/

/-- Remark 5.15's three printed alternatives for every root line:

1. it is connected through `M` to another root line;
2. it is connected through `M` to a particle line in `H`;
3. it itself belongs to `H`.
-/
def Definition514Remark515Form
    (data : MoleculeData) (H : Finset data.incidence.Line) : Prop :=
  ∀ root, root ∈ data.layers.rootLines →
    (∃ otherRoot, otherRoot ∈ data.layers.rootLines ∧
        otherRoot ≠ root ∧
        data.incidence.LinesConnectedVia data.incidence.atomFinset
          root otherRoot) ∨
      (∃ line, line ∈ H ∧
        data.incidence.LinesConnectedVia data.incidence.atomFinset
          root line) ∨
      root ∈ H

/-- Definition 5.14 is exactly equivalent to the Definition-3.19
reformulation in Remark 5.15. -/
theorem definition514RootDescendsInto_iff_remark515
    (data : MoleculeData) (H : Finset data.incidence.Line) :
    Definition514RootDescendsInto data H ↔
      Definition514Remark515Form data H := by
  constructor
  · intro h root hroot
    rcases h root hroot with hother | ⟨line, hline, hcomponent⟩
    · exact Or.inl hother
    · rcases hcomponent with hsame | hconnected
      · right
        right
        simpa [hsame] using hline
      · right
        left
        exact ⟨line, hline, hconnected⟩
  · intro h root hroot
    rcases h root hroot with hother | hH
    · exact Or.inl hother
    · right
      rcases hH with ⟨line, hline, hconnected⟩ | hrootH
      · exact ⟨line, hline, Or.inr hconnected⟩
      · exact ⟨root, hrootH, Or.inl rfl⟩

/-- Membership in `H` is by itself sufficient for the Definition-5.14
condition at that root, including the empty-line case. -/
theorem definition514RootDescendsInto_at_of_mem
    (data : MoleculeData) (H : Finset data.incidence.Line)
    {root : data.incidence.Line} (hroot : root ∈ H) :
    (∃ otherRoot, otherRoot ∈ data.layers.rootLines ∧
        otherRoot ≠ root ∧
        data.incidence.LinesConnectedVia data.incidence.atomFinset
          root otherRoot) ∨
      ∃ line, line ∈ H ∧
        Definition514LinesShareComponent data root line :=
  Or.inr ⟨root, hroot, Or.inl rfl⟩

/-- Enlarging `H` preserves the root-descent condition. -/
theorem definition514RootDescendsInto_mono
    (data : MoleculeData)
    {H K : Finset data.incidence.Line} (hHK : H ⊆ K)
    (h : Definition514RootDescendsInto data H) :
    Definition514RootDescendsInto data K := by
  intro root hroot
  rcases h root hroot with hother | ⟨line, hline, hcomponent⟩
  · exact Or.inl hother
  · exact Or.inr ⟨line, hHK hline, hcomponent⟩

end

end Boltzmann.Molecule
