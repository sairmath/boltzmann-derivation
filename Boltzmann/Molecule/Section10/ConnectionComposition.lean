module

public import Boltzmann.Molecule.Section10.IntervalComponentUnions
public import Boltzmann.Molecule.Cutting.ToyLayerBottomTransport

/-!
# Remark 10.5: actual connections and equality alternatives

Locked source: arXiv:2408.07818v3, printed pages 31 and 98,
Definition 3.19, Remark 10.5, and Figure 19. Connection retains its actual
atom witnesses and bond-component path. Equality is treated separately:
an empty particle line is equal to itself but does not intersect an atom set.
The composition lemma for distinct output lines removes the equality branch
explicitly, as required in the descent/ascent proof of Proposition 10.4(9).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

namespace RawIncidence

variable (M : RawIncidence)

/-- Self-connection has the actual intersection witness required by
Definition 3.19; it is not reflexivity on every particle line. -/
theorem section10_linesConnectedVia_self_iff (A : Finset M.Atom) (line : M.Line) :
    M.LinesConnectedVia A line line ↔ M.LineIntersectsAtomSet A line := by
  constructor
  · exact fun h => h.first_intersects
  · rintro ⟨atom, member, onLine⟩
    exact ⟨atom, atom, member, member, onLine, onLine, Relation.EqvGen.refl _⟩

/-- Atomless original lines intersect no selected set, even when present in
the molecule's physical particle carrier. -/
theorem section10_atomless_not_intersects (A : Finset M.Atom) (line : M.Line)
    (empty : M.atomsOnLine line = ∅) : ¬ M.LineIntersectsAtomSet A line := by
  rintro ⟨atom, _, onLine⟩
  have member := (M.mem_atomsOnLine line atom).mpr onLine
  rw [empty] at member
  exact Finset.notMem_empty _ member

/-- Equality alone cannot manufacture the connection of an atomless line. -/
theorem section10_atomless_not_connected (A : Finset M.Atom) (line other : M.Line)
    (empty : M.atomsOnLine line = ∅) : ¬ M.LinesConnectedVia A line other := by
  exact fun connected => M.section10_atomless_not_intersects A line empty
    connected.first_intersects

/-- Connection composition uses an actual path between the two atoms of
the intermediate particle line. This general helper also applies to refined
layers once their own interval path theorem has been established. -/
theorem section10_linesConnectedVia_trans_of_sameLine (A : Finset M.Atom)
    (withinLine : ∀ (line : M.Line) (first second : M.AtomIn A),
      M.AtomOnLine first.1 line → M.AtomOnLine second.1 line →
        M.SameBondComponentWithin A first second)
    {first middle last : M.Line}
    (head : M.LinesConnectedVia A first middle)
    (tail : M.LinesConnectedVia A middle last) : M.LinesConnectedVia A first last := by
  obtain ⟨a, b, ha, hb, hal, hbl, hab⟩ := head
  obtain ⟨c, d, hc, hd, hcl, hdl, hcd⟩ := tail
  exact ⟨a, d, ha, hd, hal, hdl, Relation.EqvGen.trans _ _ _ hab
    (Relation.EqvGen.trans _ _ _ (withinLine middle ⟨b, hb⟩ ⟨c, hc⟩ hbl hcl) hcd)⟩

/-- The equality branches in Proposition 10.4's descent/ascent compose
without claiming that every line intersects the selected interval. -/
theorem section10_eq_or_linesConnectedVia_trans (A : Finset M.Atom)
    (withinLine : ∀ (line : M.Line) (first second : M.AtomIn A),
      M.AtomOnLine first.1 line → M.AtomOnLine second.1 line →
        M.SameBondComponentWithin A first second)
    {first middle last : M.Line}
    (head : first = middle ∨ M.LinesConnectedVia A first middle)
    (tail : middle = last ∨ M.LinesConnectedVia A middle last) :
    first = last ∨ M.LinesConnectedVia A first last := by
  rcases head with rfl | head
  · exact tail
  rcases tail with rfl | tail
  · exact Or.inr head
  exact Or.inr (M.section10_linesConnectedVia_trans_of_sameLine A withinLine head tail)

/-- With distinct endpoint lines, the composed equality/connection path is
an actual Definition-3.19 connection, with no reflexive alternative. -/
theorem section10_distinct_linesConnectedVia_of_composition (A : Finset M.Atom)
    (withinLine : ∀ (line : M.Line) (first second : M.AtomIn A),
      M.AtomOnLine first.1 line → M.AtomOnLine second.1 line →
        M.SameBondComponentWithin A first second)
    {first middle last : M.Line} (distinct : first ≠ last)
    (head : first = middle ∨ M.LinesConnectedVia A first middle)
    (tail : middle = last ∨ M.LinesConnectedVia A middle last) :
    M.LinesConnectedVia A first last := by
  exact (M.section10_eq_or_linesConnectedVia_trans A withinLine head tail).resolve_left distinct

end RawIncidence

namespace LayerData

variable {M : RawIncidence}

/-- Remark 10.5(ii) for an original physical-layer interval: the two actual
connections to the intermediate line compose. Equal endpoint lines still
carry genuine atom intersection witnesses. -/
theorem section10IntervalAtoms_connection_composition (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    {I : Set ℕ} (hI : I.OrdConnected) {first middle last : M.Line}
    (head : M.LinesConnectedVia (data.section10IntervalAtoms I) first middle)
    (tail : M.LinesConnectedVia (data.section10IntervalAtoms I) last middle) :
    M.LinesConnectedVia (data.section10IntervalAtoms I) first last :=
  M.section10_linesConnectedVia_trans_of_sameLine _
    (data.section10IntervalAtoms_sameLine_connected hdata hpath hI)
    head (M.linesConnectedVia_symm _ tail)

/-- Remark 10.5(ii) for a union of whole components of an interval. The
actual original bond paths remain in the selected component union. -/
theorem section10IntervalComponentUnion_connection_composition (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    {I : Set ℕ} (hI : I.OrdConnected)
    (components : Finset (M.BondComponent (data.section10IntervalAtoms I)))
    {first middle last : M.Line}
    (head : M.LinesConnectedVia
      (M.toySelectedComponentAtoms (data.section10IntervalAtoms I) components) first middle)
    (tail : M.LinesConnectedVia
      (M.toySelectedComponentAtoms (data.section10IntervalAtoms I) components) last middle) :
    M.LinesConnectedVia
      (M.toySelectedComponentAtoms (data.section10IntervalAtoms I) components) first last :=
  M.section10_linesConnectedVia_trans_of_sameLine _
    (data.section10IntervalComponentUnion_sameLine_connected hdata hpath hI components)
    head (M.linesConnectedVia_symm _ tail)

/-- The distinct-line statement used after equality/connection descent and
ascent, including all open/closed interval conventions. -/
theorem section10IntervalAtoms_distinct_connection (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    {I : Set ℕ} (hI : I.OrdConnected) {first middle last : M.Line}
    (distinct : first ≠ last)
    (head : first = middle ∨ M.LinesConnectedVia (data.section10IntervalAtoms I) first middle)
    (tail : middle = last ∨ M.LinesConnectedVia (data.section10IntervalAtoms I) middle last) :
    M.LinesConnectedVia (data.section10IntervalAtoms I) first last :=
  M.section10_distinct_linesConnectedVia_of_composition _
    (data.section10IntervalAtoms_sameLine_connected hdata hpath hI) distinct head tail

end LayerData
end
end Boltzmann.Molecule
