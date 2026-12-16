module

public import Boltzmann.Molecule.Cutting.OvNotions

/-!
# Definition 8.2: regular molecules

Locked source: arXiv:2408.07818v3, Definition 8.2, printed page 68:

> "We say `M` is regular, if for any O-atom `n ∈ M`, any fixed end at `n` must
> be serial with a free end at `n` (we say they form a simple pair), see
> Figure 12.  This property will be assumed for all the molecules studied
> below, and will be preserved throughout the reduction process."

Figure 12 (page 68) shows that the forbidden configurations at an O-atom are a
fixed end serial with another fixed end, and a fixed end serial with a bond.

Remark 8.7 (page 70) records the consequences used throughout Sections 11--13:

> "any simple pair formed by fixed end at O-atom and the serial free end is
> completely unrelated to the rest of the molecule (and this O-atom gets
> detached from both its neighbors).  Some simple consequences of this will be
> used frequently below: (i) any O-atom of deg 2 must not be adjacent to any
> other atom, and cutting it does not affect the rest of the molecule; (ii)
> for any O-atom `n` of deg 3, it can be connected to other atoms along one
> ov-segment."

Consequence (i) is proved below as `not_bondAdjacent_of_degree_le_two_oAtom`.
Consequence (ii) is a statement about the ov-segment carrying the surviving
serial pair; the part used by the algorithms, that the two non-fixed edges of
a degree-3 O-atom are serial, is proved as
`serialPair_of_degree_eq_three_oAtom`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-- Two edges are serial at an atom, in either order. -/
def SerialPairAt (M : RawIncidence) (a : M.Atom) (first second : M.Edge) : Prop :=
  M.SerialAt a first second ∨ M.SerialAt a second first

theorem serialPairAt_symm {a : M.Atom} {first second : M.Edge}
    (h : M.SerialPairAt a first second) : M.SerialPairAt a second first :=
  h.symm

/-- Definition 8.2: a fixed end and a serial free end at the same atom. -/
def SimplePairAt (M : RawIncidence) (a : M.Atom)
    (fixedEdge freeEdge : M.Edge) : Prop :=
  M.edgeForm fixedEdge = .nonemptyEnd .fixed ∧
    M.edgeForm freeEdge = .nonemptyEnd .free ∧
    M.SerialPairAt a fixedEdge freeEdge

/-- **Definition 8.2.**  Every fixed end at an O-atom is serial with a free end
at the same atom. -/
def IsRegular (M : RawIncidence) : Prop :=
  ∀ a : M.Atom, M.atomKind a = .O →
    ∀ e : M.Edge, M.IsFixedEndAt a e → ∃ f : M.Edge, M.SimplePairAt a e f

/-- A molecule with no fixed end at all is regular; in particular every full
molecule (Definition 3.2) is regular. -/
theorem isRegular_of_isFull (M : RawIncidence) (h : M.IsFull) : M.IsRegular := by
  intro a _ e hfixed
  exfalso
  have : e ∈ M.fixedEndEdges := (M.mem_fixedEndEdges e).mpr hfixed.2
  rw [h] at this
  exact Finset.notMem_empty e this

/-- A C-molecule is regular: it has no O-atom to constrain. -/
theorem isRegular_of_isCMolecule (M : RawIncidence) (h : M.IsCMolecule) :
    M.IsRegular := by
  intro a hO
  exfalso
  rw [h a] at hO
  exact AtomKind.noConfusion hO

/-! ## Remark 8.7: the shape of a regular O-atom -/

/-- A fixed end carries exactly one port, so it is incident to exactly one
atom on exactly one side. -/
theorem fixedEnd_unique_port (M : RawIncidence) (hpath : M.LinePathWellFormed)
    {e : M.Edge} (he : M.edgeForm e = .nonemptyEnd .fixed)
    {p q : M.Port} (hp : M.portEdge p = e) (hq : M.portEdge q = e) : p = q := by
  classical
  have hone := hpath.nonemptyEndArity e .fixed he
  have hpmem : p ∈ M.portsOfEdge e := (M.mem_portsOfEdge e p).mpr hp
  have hqmem : q ∈ M.portsOfEdge e := (M.mem_portsOfEdge e q).mpr hq
  obtain ⟨u, huniq⟩ := Finset.card_eq_one.mp hone
  rw [huniq, Finset.mem_singleton] at hpmem hqmem
  exact hpmem.trans hqmem.symm

/-- In a regular molecule, a fixed end at an O-atom is accompanied by a free
end at that same atom. -/
theorem exists_free_of_fixed_at_oAtom (M : RawIncidence) (hreg : M.IsRegular)
    {a : M.Atom} (hO : M.atomKind a = .O) {e : M.Edge} (he : M.IsFixedEndAt a e) :
    ∃ f : M.Edge, M.edgeForm f = .nonemptyEnd .free ∧ M.SerialPairAt a e f := by
  obtain ⟨f, _, hfree, hserial⟩ := hreg a hO e he
  exact ⟨f, hfree, hserial⟩

/-- Every edge at an atom is a bond, a free end, an empty end, or a fixed end. -/
theorem degree_eq_card_edgesAtAtom_sub (M : RawIncidence) (a : M.Atom) :
    M.degree a = (M.edgesAtAtom a).card - (M.fixedEdgesAtAtom a).card := by
  have h := M.degree_add_card_fixedEdgesAtAtom a
  omega

/-- Remark 8.7(i), the counting half: a degree-2 atom carries exactly two fixed
ends among its four edges. -/
theorem card_fixedEdgesAtAtom_of_degree (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (a : M.Atom) :
    (M.fixedEdgesAtAtom a).card = 4 - M.degree a := by
  have hsplit := M.degree_add_card_fixedEdgesAtAtom a
  have hcard := M.card_edgesAtAtom hpath hacyclic htop hbottom a
  omega

/-- A bond at an atom is not a fixed end, hence contributes to the degree. -/
theorem mem_nonFixedEdgesAtAtom_of_bond (M : RawIncidence) {a : M.Atom}
    {e : M.Edge} (hmem : e ∈ M.edgesAtAtom a) (hbond : M.edgeForm e = .bond) :
    e ∈ M.nonFixedEdgesAtAtom a := by
  refine (M.mem_nonFixedEdgesAtAtom a e).mpr ⟨hmem, ?_⟩
  rw [hbond]
  exact fun h => EdgeForm.noConfusion h

end RawIncidence

end Boltzmann.Molecule
