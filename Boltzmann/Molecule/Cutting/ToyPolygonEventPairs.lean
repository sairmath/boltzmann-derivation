module

public import Mathlib.Data.Fin.Basic

/-!
# Explicit original ghost labels for the four polygon groups

Each original native interface index supplies two labels in the original
`Fin (2*m+2)` carrier. The group and interface must have the same parity for
the distinctness and inverse statements. These names do not assert incoming
velocity order or physical rank: those require subsequent trigonometric and
sorting proofs. No correspondence is selected from cardinalities.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

/-- First explicit original ghost label associated with a group and a
native interface index. Its later physical orientation is not asserted here. -/
def toyPolygonPairFirst (m : ℕ) (group : Fin 4) (atom : Fin (2 * m + 1)) :
    Fin (2 * m + 2) :=
  ⟨m + group.val / 2 - atom.val / 2, by have := group.isLt; have := atom.isLt; omega⟩

/-- Second explicit original ghost label, reduced modulo the original
particle number. This is a literal label formula, not a cardinality choice. -/
def toyPolygonPairSecond (m : ℕ) (group : Fin 4) (atom : Fin (2 * m + 1)) :
    Fin (2 * m + 2) :=
  ⟨(m + 1 + (group.val + 1) / 2 + atom.val / 2) % (2 * m + 2),
    Nat.mod_lt _ (by omega)⟩

/-- The first-label subtraction is never truncated for a native interface,
including before the group-parity condition is imposed. -/
theorem toyPolygonPairFirst_add_half (m : ℕ) (group : Fin 4)
    (atom : Fin (2 * m + 1)) :
    (toyPolygonPairFirst m group atom).val + atom.val / 2 = m + group.val / 2 := by
  dsimp only [toyPolygonPairFirst]
  have := atom.isLt
  omega

/-- The two explicit original labels have exactly the original reflection
group residue. This retains their actual identities, with any wrap explicit. -/
theorem toyPolygonPair_sum_mod (m : ℕ) (group : Fin 4)
    (atom : Fin (2 * m + 1)) :
    ((toyPolygonPairFirst m group atom).val + (toyPolygonPairSecond m group atom).val) %
        (2 * m + 2) =
      (group.val + (2 * m + 2) - 1) % (2 * m + 2) := by
  have hsum : (toyPolygonPairFirst m group atom).val +
      (m + 1 + (group.val + 1) / 2 + atom.val / 2) = group.val + (2 * m + 2) - 1 := by
    have := toyPolygonPairFirst_add_half m group atom
    omega
  change ((toyPolygonPairFirst m group atom).val +
    (m + 1 + (group.val + 1) / 2 + atom.val / 2) % (2 * m + 2)) % (2 * m + 2) = _
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hsum]

/-- For the actual group/interface parity, the two formulas name distinct
original particles. No lower bound on m beyond the native index is required. -/
theorem toyPolygonPair_ne (m : ℕ) (group : Fin 4) (atom : Fin (2 * m + 1))
    (hparity : atom.val % 2 = group.val % 2) :
    toyPolygonPairFirst m group atom ≠ toyPolygonPairSecond m group atom := by
  intro heq
  have hvalue := congrArg Fin.val heq
  have hfirst := toyPolygonPairFirst_add_half m group atom
  have hg := group.isLt
  have ha := atom.isLt
  change (toyPolygonPairFirst m group atom).val =
    (m + 1 + (group.val + 1) / 2 + atom.val / 2) % (2 * m + 2) at hvalue
  by_cases hsmall : m + 1 + (group.val + 1) / 2 + atom.val / 2 < 2 * m + 2
  · rw [Nat.mod_eq_of_lt hsmall] at hvalue
    omega
  · have hwrap : m + 1 + (group.val + 1) / 2 + atom.val / 2 = 2 * m + 2 := by omega
    rw [hwrap, Nat.mod_self] at hvalue
    omega

/-- The original native interface index is recovered by this explicit
inverse formula from the first original label and the same group parity.
This yields pointwise uniqueness without a cardinality argument. -/
theorem toyPolygonPair_recover_atom (m : ℕ) (group : Fin 4) (atom : Fin (2 * m + 1))
    (hparity : atom.val % 2 = group.val % 2) :
    2 * (m + group.val / 2 - (toyPolygonPairFirst m group atom).val) + group.val % 2 =
      atom.val := by
  have := toyPolygonPairFirst_add_half m group atom
  omega

end Boltzmann.Molecule
