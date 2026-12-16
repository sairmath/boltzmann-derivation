module

public import Boltzmann.Molecule.Cutting.ToyFreePieceForms

/-!
# The complete incidence carrier of a C-atom cut

Definition 8.3 retains every atom and port. A bond crossing the selected
atom set has two distinct copies, a free end on the selected side and a
fixed end on the complementary side. An uncut edge has one copy. Empty
ends have their unique copy on the free side, as explicitly required by
Definition 8.3. The finite naming below enumerates these actual copies.

This intermediate raw incidence still labels edges by their original
line. Those labels need not have connected fibers after a cut. No path
well-formedness is asserted for this intermediate representation: the
actual output line carrier is constructed separately from serial components.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- The selected side of the cut is the free side. -/
noncomputable def toyCutPortSide (M : RawIncidence) (A : Finset M.Atom)
    (p : M.Port) : Bool := decide (M.portAtom p ∈ A)

@[simp] theorem toyCutPortSide_eq_true (M : RawIncidence) (A : Finset M.Atom)
    (p : M.Port) : M.toyCutPortSide A p = true ↔ M.portAtom p ∈ A := by
  simp [toyCutPortSide]

@[simp] theorem toyCutPortSide_eq_false (M : RawIncidence) (A : Finset M.Atom)
    (p : M.Port) : M.toyCutPortSide A p = false ↔ M.portAtom p ∉ A := by
  simp [toyCutPortSide]

/-- Actual edge copies: an incident edge on each occupied side, and one
free-side copy of every original empty end. -/
noncomputable def toyCutEdgeCopies (M : RawIncidence) (A : Finset M.Atom) :
    Finset (M.Edge × Bool) := Finset.univ.filter fun c =>
  (∃ p : M.Port, M.portEdge p = c.1 ∧ M.toyCutPortSide A p = c.2) ∨
    (M.edgeForm c.1 = .emptyEnd ∧ c.2 = true)

@[simp] theorem mem_toyCutEdgeCopies (M : RawIncidence) (A : Finset M.Atom)
    (e : M.Edge) (s : Bool) : (e, s) ∈ M.toyCutEdgeCopies A ↔
      (∃ p : M.Port, M.portEdge p = e ∧ M.toyCutPortSide A p = s) ∨
        (M.edgeForm e = .emptyEnd ∧ s = true) := by
  simp [toyCutEdgeCopies]

/-- Naming an actual finite set of edge copies. This enumerates the set;
it does not identify unrelated carriers using equality of cardinalities. -/
noncomputable def toyCutEdgeNaming (M : RawIncidence) (A : Finset M.Atom) :
    ↥(M.toyCutEdgeCopies A) ≃ EdgeId (M.toyCutEdgeCopies A).card :=
  (M.toyCutEdgeCopies A).equivFin.trans Identity.equivFin.symm

/-- The copy incident to a given original port. -/
noncomputable def toyCutPortCopy (M : RawIncidence) (A : Finset M.Atom)
    (p : M.Port) : ↥(M.toyCutEdgeCopies A) :=
  ⟨(M.portEdge p, M.toyCutPortSide A p),
    (M.mem_toyCutEdgeCopies A _ _).mpr (Or.inl ⟨p, rfl, rfl⟩)⟩

/-- An edge is cut precisely when it has an incidence on each side. -/
def ToyCutCrosses (M : RawIncidence) (A : Finset M.Atom) (e : M.Edge) : Prop :=
  (∃ p : M.Port, M.portEdge p = e ∧ M.portAtom p ∈ A) ∧
    (∃ p : M.Port, M.portEdge p = e ∧ M.portAtom p ∉ A)

/-- Complete atom/port/edge incidence of the cut, before splitting the
original line labels into actual serial components. -/
noncomputable abbrev toyCutRaw (M : RawIncidence) (A : Finset M.Atom) : RawIncidence where
  atomCount := M.atomCount
  edgeCount := (M.toyCutEdgeCopies A).card
  portCount := M.portCount
  lineCount := M.lineCount
  linkCount := M.linkCount
  atomKind := M.atomKind
  edgeForm e :=
    let c := (M.toyCutEdgeNaming A).symm e
    if M.ToyCutCrosses A c.1.1 then
      .nonemptyEnd (if c.1.2 then .free else .fixed)
    else M.edgeForm c.1.1
  portEdge p := M.toyCutEdgeNaming A (M.toyCutPortCopy A p)
  portAtom := M.portAtom
  portSide := M.portSide
  lineOfEdge e := M.lineOfEdge ((M.toyCutEdgeNaming A).symm e).1.1

/-- Decode an output edge as its original identity and its actual side. -/
noncomputable abbrev toyCutEdgeEquiv (M : RawIncidence) (A : Finset M.Atom) :
    (M.toyCutRaw A).Edge ≃ ↥(M.toyCutEdgeCopies A) :=
  (M.toyCutEdgeNaming A).symm

@[simp] theorem toyCutRaw_atomKind (M : RawIncidence) (A : Finset M.Atom)
    (a : M.Atom) : (M.toyCutRaw A).atomKind a = M.atomKind a := rfl

@[simp] theorem toyCutRaw_portAtom (M : RawIncidence) (A : Finset M.Atom)
    (p : M.Port) : (M.toyCutRaw A).portAtom p = M.portAtom p := rfl

@[simp] theorem toyCutRaw_portSide (M : RawIncidence) (A : Finset M.Atom)
    (p : M.Port) : (M.toyCutRaw A).portSide p = M.portSide p := rfl

@[simp] theorem toyCutRaw_portEdge_decode (M : RawIncidence) (A : Finset M.Atom)
    (p : M.Port) : M.toyCutEdgeEquiv A ((M.toyCutRaw A).portEdge p) =
      M.toyCutPortCopy A p := (M.toyCutEdgeNaming A).symm_apply_apply _

@[simp] theorem toyCutRaw_portEdge_original (M : RawIncidence) (A : Finset M.Atom)
    (p : M.Port) :
    (M.toyCutEdgeEquiv A ((M.toyCutRaw A).portEdge p)).1.1 = M.portEdge p := by
  rw [M.toyCutRaw_portEdge_decode]
  rfl

@[simp] theorem toyCutRaw_lineOfEdge (M : RawIncidence) (A : Finset M.Atom)
    (e : (M.toyCutRaw A).Edge) : (M.toyCutRaw A).lineOfEdge e =
      M.lineOfEdge (M.toyCutEdgeEquiv A e).1.1 := rfl

@[simp] theorem toyCutRaw_edgeForm (M : RawIncidence) (A : Finset M.Atom)
    (e : (M.toyCutRaw A).Edge) : (M.toyCutRaw A).edgeForm e =
      if M.ToyCutCrosses A (M.toyCutEdgeEquiv A e).1.1 then
        .nonemptyEnd (if (M.toyCutEdgeEquiv A e).1.2 then .free else .fixed)
      else M.edgeForm (M.toyCutEdgeEquiv A e).1.1 := rfl

/-- Two ports share an output edge exactly when their original edge and
their cut side both agree. Crossing incidences are therefore separated. -/
theorem toyCutRaw_portEdge_eq_iff (M : RawIncidence) (A : Finset M.Atom)
    (p q : M.Port) :
    (M.toyCutRaw A).portEdge p = (M.toyCutRaw A).portEdge q ↔
      M.portEdge p = M.portEdge q ∧ M.toyCutPortSide A p = M.toyCutPortSide A q := by
  change M.toyCutEdgeNaming A _ = M.toyCutEdgeNaming A _ ↔ _
  rw [Equiv.apply_eq_iff_eq]
  simp only [Subtype.ext_iff, toyCutPortCopy, Prod.mk.injEq]

/-- Exact fiber of an arbitrary output edge in terms of original ports. -/
theorem toyCutRaw_portEdge_eq_iff_decode (M : RawIncidence) (A : Finset M.Atom)
    (p : M.Port) (e : (M.toyCutRaw A).Edge) :
    (M.toyCutRaw A).portEdge p = e ↔
      M.portEdge p = (M.toyCutEdgeEquiv A e).1.1 ∧
        M.toyCutPortSide A p = (M.toyCutEdgeEquiv A e).1.2 := by
  rw [← (M.toyCutEdgeEquiv A).apply_eq_iff_eq, M.toyCutRaw_portEdge_decode]
  rw [Subtype.ext_iff]
  exact Prod.ext_iff

theorem toyCutRaw_isCMolecule (M : RawIncidence) (A : Finset M.Atom)
    (hC : M.IsCMolecule) : (M.toyCutRaw A).IsCMolecule := hC

theorem toyCutRaw_atomsHaveTwoTopPorts (M : RawIncidence) (A : Finset M.Atom)
    (htop : M.AtomsHaveTwoTopPorts) : (M.toyCutRaw A).AtomsHaveTwoTopPorts := htop

theorem toyCutRaw_atomsHaveTwoBottomPorts (M : RawIncidence) (A : Finset M.Atom)
    (hbottom : M.AtomsHaveTwoBottomPorts) : (M.toyCutRaw A).AtomsHaveTwoBottomPorts := hbottom

end Boltzmann.Molecule.RawIncidence
