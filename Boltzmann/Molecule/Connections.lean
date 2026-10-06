module

public import Boltzmann.Molecule.Core
public import Boltzmann.Molecule.Recollision

/-!
# Particle-line connections through atom sets

This file formalizes paper Definition 3.19.  All connectivity is taken in the
bond graph induced by the selected atom set.  A line is connected to a cycle
only when the particular induced component it intersects has positive
recollision number; cycles in other components do not suffice.  Initial-link
incidence is read from the unique bottom end of the selected line.
-/

@[expose] public section

namespace Boltzmann.Molecule

namespace RawIncidence

noncomputable section

/-- Definition 3.19: a particle line intersects an atom set when one selected
atom is incident to an edge owned by that line. -/
def LineIntersectsAtomSet (M : RawIncidence) (A : Finset M.Atom)
    (line : M.Line) : Prop :=
  ∃ atom : M.Atom, atom ∈ A ∧ M.AtomOnLine atom line

/-- Definition 3.19: two particle lines are connected via `A` when they
intersect the same connected component of the bond graph induced by `A`. -/
def LinesConnectedVia (M : RawIncidence) (A : Finset M.Atom)
    (first second : M.Line) : Prop :=
  ∃ (firstAtom secondAtom : M.Atom)
      (hFirst : firstAtom ∈ A) (hSecond : secondAtom ∈ A),
    M.AtomOnLine firstAtom first ∧
      M.AtomOnLine secondAtom second ∧
      M.SameBondComponentWithin A ⟨firstAtom, hFirst⟩
        ⟨secondAtom, hSecond⟩

/-- The exact atom set of the induced bond component containing `anchor`.
The subtype carrier ensures every tested atom belongs to `A`. -/
noncomputable def connectedComponentAtomsAt (M : RawIncidence)
    (A : Finset M.Atom) (anchor : M.AtomIn A) : Finset M.Atom := by
  classical
  exact (A.attach.filter fun atom =>
    M.SameBondComponentWithin A anchor atom).image Subtype.val

@[simp]
theorem mem_connectedComponentAtomsAt (M : RawIncidence)
    (A : Finset M.Atom) (anchor : M.AtomIn A) (atom : M.Atom) :
    atom ∈ M.connectedComponentAtomsAt A anchor ↔
      ∃ hAtom : atom ∈ A,
        M.SameBondComponentWithin A anchor ⟨atom, hAtom⟩ := by
  classical
  constructor
  · intro hmem
    rcases Finset.mem_image.mp hmem with ⟨selected, hselected, hvalue⟩
    have hsame : M.SameBondComponentWithin A anchor selected :=
      (Finset.mem_filter.mp hselected).2
    have hAtom : atom ∈ A := by
      simpa [hvalue] using selected.2
    refine ⟨hAtom, ?_⟩
    have hselected : selected = ⟨atom, hAtom⟩ :=
      Subtype.ext hvalue
    simpa only [hselected] using hsame
  · rintro ⟨hAtom, hsame⟩
    rw [connectedComponentAtomsAt, Finset.mem_image]
    exact ⟨⟨atom, hAtom⟩, by simp [hsame], rfl⟩

/-- The anchor belongs to its own induced component. -/
@[simp]
theorem anchor_mem_connectedComponentAtomsAt (M : RawIncidence)
    (A : Finset M.Atom) (anchor : M.AtomIn A) :
    anchor.1 ∈ M.connectedComponentAtomsAt A anchor := by
  rw [M.mem_connectedComponentAtomsAt]
  exact ⟨anchor.2, Relation.EqvGen.refl _⟩

/-- The component atom set is contained in the selected set. -/
theorem connectedComponentAtomsAt_subset (M : RawIncidence)
    (A : Finset M.Atom) (anchor : M.AtomIn A) :
    M.connectedComponentAtomsAt A anchor ⊆ A := by
  intro atom hmem
  exact (M.mem_connectedComponentAtomsAt A anchor atom).mp hmem |>.choose

/-- Anchors in the same induced component determine the same finite atom
set. -/
theorem connectedComponentAtomsAt_eq_of_same (M : RawIncidence)
    (A : Finset M.Atom) {first second : M.AtomIn A}
    (hsame : M.SameBondComponentWithin A first second) :
    M.connectedComponentAtomsAt A first =
      M.connectedComponentAtomsAt A second := by
  ext atom
  rw [M.mem_connectedComponentAtomsAt, M.mem_connectedComponentAtomsAt]
  constructor
  · rintro ⟨hAtom, hfirst⟩
    exact ⟨hAtom,
      Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hsame) hfirst⟩
  · rintro ⟨hAtom, hsecond⟩
    exact ⟨hAtom, Relation.EqvGen.trans _ _ _ hsame hsecond⟩

/-- Definition 3.19: a particle line is connected to a cycle within `A` when
it intersects an induced component whose recollision number is positive. -/
def LineConnectedToCycleWithin (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (line : M.Line) : Prop :=
  ∃ anchor : M.AtomIn A,
    M.AtomOnLine anchor.1 line ∧
      M.IsRecollisional h (M.connectedComponentAtomsAt A anchor)

/-- Symmetry of connection via an atom set. -/
theorem linesConnectedVia_symm (M : RawIncidence) (A : Finset M.Atom)
    {first second : M.Line} (h : M.LinesConnectedVia A first second) :
    M.LinesConnectedVia A second first := by
  rcases h with ⟨firstAtom, secondAtom, hFirst, hSecond,
    hFirstLine, hSecondLine, hsame⟩
  exact ⟨secondAtom, firstAtom, hSecond, hFirst,
    hSecondLine, hFirstLine, hsame.symm⟩

/-- A line connected via `A` necessarily intersects `A`. -/
theorem LinesConnectedVia.first_intersects (M : RawIncidence)
    (A : Finset M.Atom) {first second : M.Line}
    (h : M.LinesConnectedVia A first second) :
    M.LineIntersectsAtomSet A first := by
  rcases h with ⟨firstAtom, _, hFirst, _, hFirstLine, _, _⟩
  exact ⟨firstAtom, hFirst, hFirstLine⟩

/-- The second line in a connection via `A` also intersects `A`. -/
theorem LinesConnectedVia.second_intersects (M : RawIncidence)
    (A : Finset M.Atom) {first second : M.Line}
    (h : M.LinesConnectedVia A first second) :
    M.LineIntersectsAtomSet A second :=
  (M.linesConnectedVia_symm A h).first_intersects

end

end RawIncidence

namespace MoleculeData

/-- A particle line's bottom end is involved in an initial link exactly when
the corresponding line is incident to one stored initial-link identity. -/
def LineHasInitialLink (data : MoleculeData) (h : data.WellFormed)
    (line : data.incidence.Line) : Prop :=
  ∃ link : data.incidence.Link,
    data.links.LineIncident h.lineEndWellFormed link line

/-- Definition 3.19: `line` forms an initial link within `A` when some line
equal to it or connected to it via `A` has its bottom end in an initial
link. -/
def FormsInitialLinkWithin (data : MoleculeData) (h : data.WellFormed)
    (A : Finset data.incidence.Atom) (line : data.incidence.Line) : Prop :=
  ∃ linkedLine : data.incidence.Line,
    (linkedLine = line ∨
      data.incidence.LinesConnectedVia A line linkedLine) ∧
      data.LineHasInitialLink h linkedLine

/-- A line already incident to an initial link forms an initial link within
every selected atom set, using the equality alternative in Definition 3.19. -/
theorem lineHasInitialLink_implies_formsInitialLinkWithin
    (data : MoleculeData) (h : data.WellFormed)
    (A : Finset data.incidence.Atom) (line : data.incidence.Line)
    (hlink : data.LineHasInitialLink h line) :
    data.FormsInitialLinkWithin h A line :=
  ⟨line, Or.inl rfl, hlink⟩

end MoleculeData

end Boltzmann.Molecule
