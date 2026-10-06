module

public import Boltzmann.Molecule.Definition812OrderedCutIncidence

/-!
# Exact bond/side and atom/side coordinates for the ordered cut ports

Every original bond has its parent's bottom port and its child's top port.
The index map sends bond i/bottom to atom i/bottom, and bond i/top to atom
i+1/top. Its explicit inverse uses the same index or predecessor index.
The two original boundary sides without a bond are excluded by the actual
OrderedPort predicate; zero bonds give empty carriers on both sides.

This is the finite index component of the original-port bridge. The actual
M.Port identities are supplied separately by the bond orientation and the
already proved indexed original atom endpoints.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition812OrderedCut.PortIndex

open Incidence

/-- Bond i contributes its parent's bottom port or child's top port. -/
def bondSideToAtomSide (q : ℕ) (source : Fin q × Side) : OrderedPort q := by
  rcases source with ⟨bond, side⟩
  cases side with
  | bottom => exact ⟨(bond.castSucc, .bottom), bond.isLt⟩
  | top => exact ⟨(bond.succ, .top), by simp⟩

/-- The exact adjacent original bond, read from the ordered atom and side. -/
def atomSideToBondSide (q : ℕ) (target : OrderedPort q) : Fin q × Side := by
  rcases target with ⟨⟨atom, side⟩, within⟩
  cases side with
  | bottom => exact (⟨atom.val, within⟩, .bottom)
  | top =>
      exact (⟨atom.val - 1, by have bound := atom.isLt; omega⟩, .top)

theorem atomSideToBondSide_bondSideToAtomSide (q : ℕ) (source : Fin q × Side) :
    atomSideToBondSide q (bondSideToAtomSide q source) = source := by
  rcases source with ⟨bond, side⟩
  cases side with
  | bottom => rfl
  | top =>
      apply Prod.ext
      · apply Fin.ext
        simp [atomSideToBondSide, bondSideToAtomSide]
      · rfl

theorem bondSideToAtomSide_atomSideToBondSide (q : ℕ) (target : OrderedPort q) :
    bondSideToAtomSide q (atomSideToBondSide q target) = target := by
  rcases target with ⟨⟨atom, side⟩, within⟩
  cases side with
  | bottom => rfl
  | top =>
      apply Subtype.ext
      apply Prod.ext
      · apply Fin.ext
        change atom.val - 1 + 1 = atom.val
        change 0 < atom.val at within
        omega
      · rfl

/-- Exact two-sided equivalence; no finite-cardinality shortcut is used. -/
def bondPortIndexEquiv (q : ℕ) : (Fin q × Side) ≃ OrderedPort q where
  toFun := bondSideToAtomSide q
  invFun := atomSideToBondSide q
  left_inv := atomSideToBondSide_bondSideToAtomSide q
  right_inv := bondSideToAtomSide_atomSideToBondSide q

/-- The original parent's bottom-side index is unchanged. -/
theorem bondPortIndexEquiv_bottom_atom (q : ℕ) (bond : Fin q) :
    (bondPortIndexEquiv q (bond, .bottom)).val.1 = bond.castSucc := rfl

/-- The original child's top-side index is exactly the next atom. -/
theorem bondPortIndexEquiv_top_atom (q : ℕ) (bond : Fin q) :
    (bondPortIndexEquiv q (bond, .top)).val.1 = bond.succ := rfl

/-- The native side label is retained in every coordinate. -/
theorem bondPortIndexEquiv_side (q : ℕ) (bond : Fin q) (side : Side) :
    (bondPortIndexEquiv q (bond, side)).val.2 = side := by
  cases side <;> rfl

/-- With no original bonds there are no bond-associated ordered ports. -/
theorem no_orderedPort_of_zero (port : OrderedPort 0) : False :=
  Fin.elim0 ((bondPortIndexEquiv 0).symm port).1

end Boltzmann.Molecule.Definition812OrderedCut.PortIndex
