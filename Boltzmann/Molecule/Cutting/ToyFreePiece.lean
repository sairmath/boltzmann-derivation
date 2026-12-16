module

public import Boltzmann.Molecule.Cutting.ToyDown
public import Mathlib.Data.Finset.Sort

/-!
# The actual finite incidence carrier of a free toy piece

For a C-molecule, a free cut retains the original ports at its selected
atoms. It retains exactly the original edges incident to these ports and
the particle lines owning these edges. An edge crossing the cut becomes a
free end. The finite identity maps below enumerate these actual subsets in
the order of their original identities; they are not obtained from an
unrelated equality of cardinalities.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

/-- Increasing enumeration of an actual subset of an identity carrier.
The inverse is the position of the original identity in that sorted list. -/
noncomputable def toyIdentityEnumeration {kind : CarrierKind} {count : ℕ}
    (selected : Finset (Identity kind count)) :
    Identity kind selected.card ≃ ↥selected := by
  letI : LinearOrder (Identity kind count) :=
    LinearOrder.lift' Identity.val Identity.equivFin.injective
  exact Identity.equivFin.trans (selected.orderIsoOfFin rfl).toEquiv

namespace RawIncidence

attribute [local instance] Classical.propDecidable

/-- The original ports retained by a free cut. -/
def toyFreePiecePorts (M : RawIncidence) (A : Finset M.Atom) : Finset M.Port :=
  Finset.univ.filter fun p => M.portAtom p ∈ A

@[simp] theorem mem_toyFreePiecePorts (M : RawIncidence) (A : Finset M.Atom)
    (p : M.Port) : p ∈ M.toyFreePiecePorts A ↔ M.portAtom p ∈ A := by
  simp [toyFreePiecePorts]

/-- The original edge identities incident to the retained ports. -/
def toyFreePieceEdges (M : RawIncidence) (A : Finset M.Atom) : Finset M.Edge :=
  (M.toyFreePiecePorts A).image M.portEdge

@[simp] theorem mem_toyFreePieceEdges (M : RawIncidence) (A : Finset M.Atom)
    (e : M.Edge) : e ∈ M.toyFreePieceEdges A ↔
      ∃ p : M.Port, M.portAtom p ∈ A ∧ M.portEdge p = e := by
  simp [toyFreePieceEdges]

/-- The original nonempty particle-line fibers retained by the cut. -/
def toyFreePieceLines (M : RawIncidence) (A : Finset M.Atom) : Finset M.Line :=
  (M.toyFreePieceEdges A).image M.lineOfEdge

@[simp] theorem mem_toyFreePieceLines (M : RawIncidence) (A : Finset M.Atom)
    (l : M.Line) : l ∈ M.toyFreePieceLines A ↔
      ∃ e ∈ M.toyFreePieceEdges A, M.lineOfEdge e = l := by
  simp [toyFreePieceLines]

/-- The raw free piece of a toy C-molecule, with all incidences transported
through the increasing enumerations of their original identity subsets.
The link carrier is retained literally, since raw links have no incidence
or ownership map. No link or physical cut theorem is asserted here. -/
noncomputable def toyFreePiece (M : RawIncidence) (A : Finset M.Atom) : RawIncidence where
  atomCount := A.card
  edgeCount := (M.toyFreePieceEdges A).card
  portCount := (M.toyFreePiecePorts A).card
  lineCount := (M.toyFreePieceLines A).card
  linkCount := M.linkCount
  atomKind n := M.atomKind (toyIdentityEnumeration A n).1
  edgeForm e := if M.SegmentIntact A (toyIdentityEnumeration (M.toyFreePieceEdges A) e).1
    then M.edgeForm (toyIdentityEnumeration (M.toyFreePieceEdges A) e).1
    else .nonemptyEnd .free
  portEdge p := (toyIdentityEnumeration (M.toyFreePieceEdges A)).symm
    ⟨M.portEdge (toyIdentityEnumeration (M.toyFreePiecePorts A) p).1,
      (M.mem_toyFreePieceEdges A _).mpr
        ⟨_, (M.mem_toyFreePiecePorts A _).mp
          (toyIdentityEnumeration (M.toyFreePiecePorts A) p).2, rfl⟩⟩
  portAtom p := (toyIdentityEnumeration A).symm
    ⟨M.portAtom (toyIdentityEnumeration (M.toyFreePiecePorts A) p).1,
      (M.mem_toyFreePiecePorts A _).mp
        (toyIdentityEnumeration (M.toyFreePiecePorts A) p).2⟩
  portSide p := M.portSide (toyIdentityEnumeration (M.toyFreePiecePorts A) p).1
  lineOfEdge e := (toyIdentityEnumeration (M.toyFreePieceLines A)).symm
    ⟨M.lineOfEdge (toyIdentityEnumeration (M.toyFreePieceEdges A) e).1,
      (M.mem_toyFreePieceLines A _).mpr
        ⟨_, (toyIdentityEnumeration (M.toyFreePieceEdges A) e).2, rfl⟩⟩

/-- The actual original identity of a free-piece atom. -/
noncomputable abbrev toyFreeAtomEquiv (M : RawIncidence) (A : Finset M.Atom) :
    (M.toyFreePiece A).Atom ≃ ↥A := toyIdentityEnumeration A

/-- The actual original identity of a free-piece port. -/
noncomputable abbrev toyFreePortEquiv (M : RawIncidence) (A : Finset M.Atom) :
    (M.toyFreePiece A).Port ≃ ↥(M.toyFreePiecePorts A) :=
  toyIdentityEnumeration (M.toyFreePiecePorts A)

/-- The actual original identity of a free-piece edge. -/
noncomputable abbrev toyFreeEdgeEquiv (M : RawIncidence) (A : Finset M.Atom) :
    (M.toyFreePiece A).Edge ≃ ↥(M.toyFreePieceEdges A) :=
  toyIdentityEnumeration (M.toyFreePieceEdges A)

/-- The actual original identity of a free-piece particle line. -/
noncomputable abbrev toyFreeLineEquiv (M : RawIncidence) (A : Finset M.Atom) :
    (M.toyFreePiece A).Line ≃ ↥(M.toyFreePieceLines A) :=
  toyIdentityEnumeration (M.toyFreePieceLines A)

@[simp] theorem toyFreePiece_atomKind (M : RawIncidence) (A : Finset M.Atom)
    (n : (M.toyFreePiece A).Atom) :
    (M.toyFreePiece A).atomKind n = M.atomKind (M.toyFreeAtomEquiv A n).1 := rfl

@[simp] theorem toyFreePiece_portAtom (M : RawIncidence) (A : Finset M.Atom)
    (p : (M.toyFreePiece A).Port) :
    (M.toyFreeAtomEquiv A ((M.toyFreePiece A).portAtom p)).1 =
      M.portAtom (M.toyFreePortEquiv A p).1 := by
  exact congrArg Subtype.val ((toyIdentityEnumeration A).apply_symm_apply _)

@[simp] theorem toyFreePiece_portEdge (M : RawIncidence) (A : Finset M.Atom)
    (p : (M.toyFreePiece A).Port) :
    (M.toyFreeEdgeEquiv A ((M.toyFreePiece A).portEdge p)).1 =
      M.portEdge (M.toyFreePortEquiv A p).1 := by
  exact congrArg Subtype.val ((toyIdentityEnumeration (M.toyFreePieceEdges A)).apply_symm_apply _)

@[simp] theorem toyFreePiece_portSide (M : RawIncidence) (A : Finset M.Atom)
    (p : (M.toyFreePiece A).Port) :
    (M.toyFreePiece A).portSide p = M.portSide (M.toyFreePortEquiv A p).1 := rfl

@[simp] theorem toyFreePiece_lineOfEdge (M : RawIncidence) (A : Finset M.Atom)
    (e : (M.toyFreePiece A).Edge) :
    (M.toyFreeLineEquiv A ((M.toyFreePiece A).lineOfEdge e)).1 =
      M.lineOfEdge (M.toyFreeEdgeEquiv A e).1 := by
  exact congrArg Subtype.val ((toyIdentityEnumeration (M.toyFreePieceLines A)).apply_symm_apply _)

@[simp] theorem toyFreePiece_edgeForm (M : RawIncidence) (A : Finset M.Atom)
    (e : (M.toyFreePiece A).Edge) :
    (M.toyFreePiece A).edgeForm e =
      if M.SegmentIntact A (M.toyFreeEdgeEquiv A e).1
      then M.edgeForm (M.toyFreeEdgeEquiv A e).1 else .nonemptyEnd .free := rfl

/-- Every atom in the realized piece is an original C-atom. -/
theorem toyFreePiece_isCMolecule (M : RawIncidence) (hC : M.IsCMolecule)
    (A : Finset M.Atom) : (M.toyFreePiece A).IsCMolecule := by
  intro n
  exact hC _

end RawIncidence
end Boltzmann.Molecule
