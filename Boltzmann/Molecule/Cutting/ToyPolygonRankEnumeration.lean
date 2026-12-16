module

public import Boltzmann.Molecule.Cutting.ToyPolygonEventPairs
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Explicit original-label enumeration for each polygon group

An explicit alternating enumeration and its pointwise inverse are followed
by the existing one-step rotation of the original label carrier. This is a
candidate rank-to-label enumeration, not a second definition of canonical
sorting. Its later identification with `Tuple.sort` requires the actual
height and velocity inequalities. No equivalence is selected from matching
cardinalities, and no physical rank assertion is made in this module.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

private def toyPolygonBaseEnumeration (m : ℕ) (parity : Fin 2) :
    Equiv.Perm (Fin (2 * m + 2)) where
  toFun rank :=
    if rank.val % 2 = parity.val then
      ⟨m - rank.val / 2, by have := rank.isLt; omega⟩
    else ⟨m + 1 + rank.val / 2, by have := rank.isLt; omega⟩
  invFun label :=
    if label.val ≤ m then
      ⟨2 * (m - label.val) + parity.val, by have := parity.isLt; omega⟩
    else ⟨2 * (label.val - (m + 1)) + (1 - parity.val), by
      have := label.isLt; have := parity.isLt; omega⟩
  left_inv rank := by
    have hr := rank.isLt
    have hp := parity.isLt
    apply Fin.ext
    dsimp only
    split_ifs <;> dsimp at * <;> omega
  right_inv label := by
    have hl := label.isLt
    have hp := parity.isLt
    apply Fin.ext
    dsimp only
    split_ifs <;> dsimp at * <;> omega

/-- A permutation of the actual original labels, defined by an explicit
alternating map with its actual inverse and the existing label rotation.
It is a candidate enumeration, not a claim about sorted physical positions. -/
def toyPolygonRankEnumeration (m : ℕ) (group : Fin 4) : Equiv.Perm (Fin (2 * m + 2)) :=
  let base := toyPolygonBaseEnumeration m ⟨group.val % 2, Nat.mod_lt _ (by omega)⟩
  if group.val < 2 then base else base.trans (finRotate (2 * m + 2))

/-- The enumeration has one literal formula for every group and every
rank, including the two unpaired endpoint labels of odd groups. -/
theorem toyPolygonRankEnumeration_apply (m : ℕ) (group : Fin 4)
    (rank : Fin (2 * m + 2)) :
    (toyPolygonRankEnumeration m group rank).val =
      if rank.val % 2 = group.val % 2 then m + group.val / 2 - rank.val / 2
      else (m + 1 + group.val / 2 + rank.val / 2) % (2 * m + 2) := by
  have hg := group.isLt
  have hr := rank.isLt
  unfold toyPolygonRankEnumeration
  dsimp only
  by_cases hgroup : group.val < 2
  · rw [ite_eq_left hgroup]
    have hhalf : group.val / 2 = 0 := by omega
    rw [hhalf]
    simp only [toyPolygonBaseEnumeration, Equiv.coe_fn_mk]
    split_ifs <;> dsimp only
    · omega
    · rw [Nat.mod_eq_of_lt (show m + 1 + 0 + rank.val / 2 < 2 * m + 2 by omega)]
  · rw [ite_eq_right hgroup]
    have hhalf : group.val / 2 = 1 := by omega
    rw [hhalf]
    rw [Equiv.trans_apply, finRotate_apply]
    simp only [Fin.val_add, Fin.val_one]
    simp only [toyPolygonBaseEnumeration, Equiv.coe_fn_mk]
    split_ifs <;> dsimp only
    · rw [Nat.mod_eq_of_lt (show m - rank.val / 2 + 1 < 2 * m + 2 by omega)]
      omega
    · congr 1
      omega

/-- At the two specified adjacent enumeration indices, the labels are
the exact original pair formulas for that same native atom and group. -/
theorem toyPolygonRankEnumeration_pair (m : ℕ) (group : Fin 4)
    (atom : Fin (2 * m + 1)) (hparity : atom.val % 2 = group.val % 2) :
    toyPolygonRankEnumeration m group atom.castSucc = toyPolygonPairFirst m group atom ∧
      toyPolygonRankEnumeration m group atom.succ = toyPolygonPairSecond m group atom := by
  constructor
  · apply Fin.ext
    rw [toyPolygonRankEnumeration_apply]
    simp only [Fin.val_castSucc, hparity, ↓reduceIte, toyPolygonPairFirst]
  · apply Fin.ext
    rw [toyPolygonRankEnumeration_apply]
    have hnext : (atom.val + 1) % 2 ≠ group.val % 2 := by omega
    simp only [Fin.val_succ, hnext, ↓reduceIte, toyPolygonPairSecond]
    congr 1
    omega

/-- The actual inverse permutation recovers the same adjacent native
indices from the two original pair labels, pointwise. -/
theorem toyPolygonRankEnumeration_symm_pair (m : ℕ) (group : Fin 4)
    (atom : Fin (2 * m + 1)) (hparity : atom.val % 2 = group.val % 2) :
    (toyPolygonRankEnumeration m group).symm (toyPolygonPairFirst m group atom) = atom.castSucc ∧
      (toyPolygonRankEnumeration m group).symm (toyPolygonPairSecond m group atom) = atom.succ := by
  obtain ⟨hfirst, hsecond⟩ := toyPolygonRankEnumeration_pair m group atom hparity
  constructor
  · rw [← hfirst, Equiv.symm_apply_apply]
  · rw [← hsecond, Equiv.symm_apply_apply]

/-- In an odd group, the bottom and top enumeration entries are precisely
its two explicit fixed reflection labels. Their geometric heights are not
part of this finite identity. -/
theorem toyPolygonRankEnumeration_odd_endpoints (m : ℕ) (hm : 2 ≤ m)
    (group : Fin 4) (hodd : group.val % 2 = 1) :
    (toyPolygonRankEnumeration m group 0).val = m + 1 + group.val / 2 ∧
      (toyPolygonRankEnumeration m group (Fin.last (2 * m + 1))).val = group.val / 2 := by
  have hg := group.isLt
  constructor
  · rw [toyPolygonRankEnumeration_apply]
    simp only [Fin.val_zero, Nat.zero_mod, hodd, Nat.zero_div, Nat.add_zero, Nat.zero_ne_one, ↓reduceIte]
    rw [Nat.mod_eq_of_lt (by omega)]
  · rw [toyPolygonRankEnumeration_apply]
    simp only [Fin.val_last]
    have hpar : (2 * m + 1) % 2 = group.val % 2 := by omega
    rw [ite_eq_left hpar]
    omega

end Boltzmann.Molecule
