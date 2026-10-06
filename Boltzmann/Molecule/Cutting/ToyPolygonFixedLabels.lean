module

public import Boltzmann.Molecule.Cutting.ToyPolygonPairGroup
public import Boltzmann.Molecule.Cutting.ToyPolygonPairCoverage

/-!
# The two unmatched original labels of an odd polygon group

For groups one and three, the two fixed labels of the original reflection
are named by their literal indices. Their angle identities and exclusion
from every actual same-parity pair are pointwise statements on the original
`Fin (2*m+2)` carrier. No physical rank or perturbation stability is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

/-- The original lower extreme label of an odd group. The same literal
index is a valid original label for every group under the stated bound. -/
def toyPolygonFixedBottom (m : ℕ) (hm : 2 ≤ m) (group : Fin 4) : Fin (2 * m + 2) :=
  ⟨m + 1 + (group.val - 1) / 2, by have := group.isLt; omega⟩

/-- The original upper extreme label of an odd group. This definition
retains the original label index rather than a selected sorted rank. -/
def toyPolygonFixedTop (m : ℕ) (hm : 2 ≤ m) (group : Fin 4) : Fin (2 * m + 2) :=
  ⟨(group.val - 1) / 2, by have := group.isLt; omega⟩

/-- For each odd group, the two original relative angles are exactly pi
and zero, respectively. -/
theorem toy_polygon_fixed_labels_angles (m : ℕ) (hm : 2 ≤ m) (group : Fin 4)
    (hodd : group.val % 2 = 1) :
    let alpha := Real.pi / (2 * m + 2)
    let beta := ((group.val : ℝ) - 3 / 2) * alpha
    ((2 * ((toyPolygonFixedBottom m hm group).val : ℝ) - 1 / 2) * alpha - beta =
      Real.pi) ∧
    ((2 * ((toyPolygonFixedTop m hm group).val : ℝ) - 1 / 2) * alpha - beta = 0) := by
  have hg := group.isLt
  have hindex : 2 * ((group.val - 1) / 2) + 1 = group.val := by omega
  have hindexReal : 2 * (((group.val - 1) / 2 : ℕ) : ℝ) + 1 = group.val := by
    exact_mod_cast hindex
  have hscale : (2 * (m : ℝ) + 2) * (Real.pi / (2 * m + 2)) = Real.pi := by
    field_simp
  have hmul := congrArg (fun x : ℝ => x * (Real.pi / (2 * m + 2))) hindexReal
  dsimp only [toyPolygonFixedBottom, toyPolygonFixedTop]
  push_cast
  constructor <;> nlinarith [hmul]

/-- Neither unmatched original label belongs to any actual pair of the
same odd group. All four exclusions retain the original pair orientation. -/
theorem toy_polygon_fixed_labels_not_pair (m : ℕ) (hm : 2 ≤ m) (group : Fin 4)
    (hodd : group.val % 2 = 1) (atom : Fin (2 * m + 1))
    (hparity : atom.val % 2 = group.val % 2) :
    toyPolygonFixedBottom m hm group ≠ toyPolygonPairFirst m group atom ∧
      toyPolygonFixedBottom m hm group ≠ toyPolygonPairSecond m group atom ∧
      toyPolygonFixedTop m hm group ≠ toyPolygonPairFirst m group atom ∧
      toyPolygonFixedTop m hm group ≠ toyPolygonPairSecond m group atom := by
  have hg := group.isLt
  have ha := atom.isLt
  have hfirst := toyPolygonPairFirst_add_half m group atom
  have hsecond : (toyPolygonPairSecond m group atom).val =
      (m + 1 + (group.val + 1) / 2 + atom.val / 2) % (2 * m + 2) := rfl
  have hbottom : (toyPolygonFixedBottom m hm group).val =
      m + 1 + (group.val - 1) / 2 := rfl
  have htop : (toyPolygonFixedTop m hm group).val = (group.val - 1) / 2 := rfl
  have hfirstBottom : toyPolygonFixedBottom m hm group ≠ toyPolygonPairFirst m group atom := by
    intro h
    have := congrArg Fin.val h
    omega
  have hfirstTop : toyPolygonFixedTop m hm group ≠ toyPolygonPairFirst m group atom := by
    intro h
    have := congrArg Fin.val h
    omega
  have hsecondBoth : toyPolygonFixedBottom m hm group ≠ toyPolygonPairSecond m group atom ∧
      toyPolygonFixedTop m hm group ≠ toyPolygonPairSecond m group atom := by
    by_cases hsmall : m + 1 + (group.val + 1) / 2 + atom.val / 2 < 2 * m + 2
    · rw [Nat.mod_eq_of_lt hsmall] at hsecond
      constructor <;> intro h <;> have := congrArg Fin.val h <;> omega
    · have hwrap : m + 1 + (group.val + 1) / 2 + atom.val / 2 = 2 * m + 2 := by omega
      rw [hwrap, Nat.mod_self] at hsecond
      constructor <;> intro h <;> have := congrArg Fin.val h <;> omega
  exact ⟨hfirstBottom, hsecondBoth.1, hfirstTop, hsecondBoth.2⟩

/-- At the actual original group time, the unmatched original labels have
the two extreme scalar coordinates. The phase family and time are precisely
those of the existing polygon coordinate theorem. -/
theorem toy_polygon_fixed_labels_coordinates (m : ℕ) (hm : 2 ≤ m)
    (tau : ℝ) (htau : 0 < tau) (group : Fin 4) (hodd : group.val % 2 = 1) :
    let alpha := Real.pi / (2 * m + 2)
    let beta := ((group.val : ℝ) - 3 / 2) * alpha
    let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    let time := tau * (1 + Real.tan beta / c)
    (X (toyPolygonFixedBottom m hm group) + time * V (toyPolygonFixedBottom m hm group) =
      -1 / Real.cos beta) ∧
    (X (toyPolygonFixedTop m hm group) + time * V (toyPolygonFixedTop m hm group) =
      1 / Real.cos beta) := by
  have hbottom := toy_polygon_coordinate_at_group_time m hm tau htau group
    (toyPolygonFixedBottom m hm group)
  have htop := toy_polygon_coordinate_at_group_time m hm tau htau group
    (toyPolygonFixedTop m hm group)
  have hangles := toy_polygon_fixed_labels_angles m hm group hodd
  dsimp only at hbottom htop hangles ⊢
  rw [hangles.1, Real.cos_pi] at hbottom
  rw [hangles.2, Real.cos_zero] at htop
  exact ⟨hbottom, htop⟩

end Boltzmann.Molecule
