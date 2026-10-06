module

public import Boltzmann.Molecule.Cutting.ToyPolygonRankEnumeration
public import Boltzmann.Molecule.Cutting.ToyPolygonFixedLabels
public import Boltzmann.Molecule.Cutting.ToyPolygonPairOrder
public import Boltzmann.Molecule.Cutting.ToySortedGhost
public import Mathlib.Order.Fin.Basic

/-!
# Canonical sorting at an original polygon group time

The explicit original-label enumeration is identified with the existing
canonical ghost sorter. Every adjacent key comparison is proved: inside
a pair by its actual common coordinate and positive incoming velocity
difference, between pairs by actual crossing-height order, and at the odd
group endpoints by the two actual fixed-label coordinates. No key order or
rank identity is supplied as an assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

/-- At the actual group time, the existing canonical ghost sorter is
exactly the explicit permutation of the original labels. -/
theorem toyGhostLabelPermutation_polygon_group (m : ℕ) (hm : 2 ≤ m)
    (tau : ℝ) (htau : 0 < tau) (group : Fin 4) :
    let alpha := Real.pi / (2 * m + 2)
    let beta := ((group.val : ℝ) - 3 / 2) * alpha
    let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    let time := tau * (1 + Real.tan beta / c)
    toyGhostLabelPermutation X V time = toyPolygonRankEnumeration m group := by
  let alpha : ℝ := Real.pi / (2 * m + 2)
  let beta := ((group.val : ℝ) - 3 / 2) * alpha
  let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
  let c := Real.tan (2 * alpha)
  let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
  let V := fun label => (c / tau) * Real.sin (angle label)
  let time := tau * (1 + Real.tan beta / c)
  let enumeration := toyPolygonRankEnumeration m group
  have pairTime (atom : Fin (2 * m + 1)) (hp : atom.val % 2 = group.val % 2) :
      toyAffineCrossingTime X V (toyPolygonPairFirst m group atom)
        (toyPolygonPairSecond m group atom) = time :=
    toyPolygonPair_crossingTime_eq_group m hm tau htau group atom hp
  have pairCoordinates (atom : Fin (2 * m + 1)) (hp : atom.val % 2 = group.val % 2) :
      X (toyPolygonPairFirst m group atom) + time * V (toyPolygonPairFirst m group atom) =
        X (toyPolygonPairSecond m group atom) + time * V (toyPolygonPairSecond m group atom) := by
    have hgap := (toyPolygonPair_velocity_difference m hm group atom hp tau htau).2
    have hvel : V (toyPolygonPairFirst m group atom) ≠
        V (toyPolygonPairSecond m group atom) := by
      change 0 < V (toyPolygonPairFirst m group atom) -
        V (toyPolygonPairSecond m group atom) at hgap
      intro heq
      rw [heq, sub_self] at hgap
      exact (lt_irrefl _ hgap)
    exact (toyAffineCrossingTime_eq_iff X V _ _ hvel time).mp (pairTime atom hp).symm
  have pairKey (atom : Fin (2 * m + 1)) (hp : atom.val % 2 = group.val % 2) :
      toyGhostKey X V time (toyPolygonPairFirst m group atom) <
        toyGhostKey X V time (toyPolygonPairSecond m group atom) := by
    apply Prod.Lex.toLex_lt_toLex.mpr
    right
    refine ⟨pairCoordinates atom hp, ?_⟩
    apply neg_lt_neg
    exact sub_pos.mp (toyPolygonPair_velocity_difference m hm group atom hp tau htau).2
  have betweenKey (firstAtom secondAtom : Fin (2 * m + 1))
      (hfirst : firstAtom.val % 2 = group.val % 2)
      (hsecond : secondAtom.val % 2 = group.val % 2) (horder : firstAtom < secondAtom) :
      toyGhostKey X V time (toyPolygonPairSecond m group firstAtom) <
        toyGhostKey X V time (toyPolygonPairFirst m group secondAtom) := by
    apply Prod.Lex.toLex_lt_toLex.mpr
    left
    change X (toyPolygonPairSecond m group firstAtom) + time * V (toyPolygonPairSecond m group firstAtom) <
      X (toyPolygonPairFirst m group secondAtom) + time * V (toyPolygonPairFirst m group secondAtom)
    rw [← pairCoordinates firstAtom hfirst]
    have hheight := toyPolygonPair_crossing_height_lt m hm group firstAtom secondAtom
      hfirst hsecond horder tau htau
    change X (toyPolygonPairFirst m group firstAtom) +
        toyAffineCrossingTime X V (toyPolygonPairFirst m group firstAtom)
          (toyPolygonPairSecond m group firstAtom) * V (toyPolygonPairFirst m group firstAtom) <
      X (toyPolygonPairFirst m group secondAtom) +
        toyAffineCrossingTime X V (toyPolygonPairFirst m group secondAtom)
          (toyPolygonPairSecond m group secondAtom) * V (toyPolygonPairFirst m group secondAtom) at hheight
    rwa [pairTime firstAtom hfirst, pairTime secondAtom hsecond] at hheight
  have endpointKeys (hodd : group.val % 2 = 1) (atom : Fin (2 * m + 1))
      (hp : atom.val % 2 = group.val % 2) :
      toyGhostKey X V time (toyPolygonFixedBottom m hm group) <
          toyGhostKey X V time (toyPolygonPairFirst m group atom) ∧
        toyGhostKey X V time (toyPolygonPairSecond m group atom) <
          toyGhostKey X V time (toyPolygonFixedTop m hm group) := by
    have hfixed := toy_polygon_fixed_labels_coordinates m hm tau htau group hodd
    change (X (toyPolygonFixedBottom m hm group) + time * V (toyPolygonFixedBottom m hm group) =
        -1 / Real.cos beta) ∧
      (X (toyPolygonFixedTop m hm group) + time * V (toyPolygonFixedTop m hm group) =
        1 / Real.cos beta) at hfixed
    have hbounds := toyPolygonPair_crossing_height_bounds m hm group atom hp tau htau
    change -1 / Real.cos beta < X (toyPolygonPairFirst m group atom) +
        toyAffineCrossingTime X V (toyPolygonPairFirst m group atom)
          (toyPolygonPairSecond m group atom) * V (toyPolygonPairFirst m group atom) ∧
      X (toyPolygonPairFirst m group atom) +
        toyAffineCrossingTime X V (toyPolygonPairFirst m group atom)
          (toyPolygonPairSecond m group atom) * V (toyPolygonPairFirst m group atom) <
        1 / Real.cos beta at hbounds
    rw [pairTime atom hp] at hbounds
    constructor
    · apply Prod.Lex.toLex_lt_toLex.mpr
      left
      change X (toyPolygonFixedBottom m hm group) + time * V (toyPolygonFixedBottom m hm group) < _
      rw [hfixed.1]
      exact hbounds.1
    · apply Prod.Lex.toLex_lt_toLex.mpr
      left
      change X (toyPolygonPairSecond m group atom) + time * V (toyPolygonPairSecond m group atom) <
        X (toyPolygonFixedTop m hm group) + time * V (toyPolygonFixedTop m hm group)
      rw [hfixed.2, ← pairCoordinates atom hp]
      exact hbounds.2
  have enumerationEndpoints (hodd : group.val % 2 = 1) :
      enumeration 0 = toyPolygonFixedBottom m hm group ∧
        enumeration (Fin.last (2 * m + 1)) = toyPolygonFixedTop m hm group := by
    have hends := toyPolygonRankEnumeration_odd_endpoints m hm group hodd
    constructor
    · apply Fin.ext
      change (enumeration 0).val = m + 1 + (group.val - 1) / 2
      rw [hends.1]
      omega
    · apply Fin.ext
      change (enumeration (Fin.last (2 * m + 1))).val = (group.val - 1) / 2
      rw [hends.2]
      omega
  have hstrict : StrictMono (fun rank => toyGhostKey X V time (enumeration rank)) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro atom
    by_cases hp : atom.val % 2 = group.val % 2
    · have he := toyPolygonRankEnumeration_pair m group atom hp
      change toyGhostKey X V time (enumeration atom.castSucc) <
        toyGhostKey X V time (enumeration atom.succ)
      rw [he.1, he.2]
      exact pairKey atom hp
    · by_cases hzero : atom.val = 0
      · have hodd : group.val % 2 = 1 := by omega
        let nextAtom : Fin (2 * m + 1) := ⟨1, by omega⟩
        have hnext : nextAtom.val % 2 = group.val % 2 := by dsimp [nextAtom]; omega
        have hleft : atom.castSucc = (0 : Fin (2 * m + 2)) := Fin.ext hzero
        have hright : atom.succ = nextAtom.castSucc := by
          apply Fin.ext
          change atom.val + 1 = 1
          omega
        change toyGhostKey X V time (enumeration atom.castSucc) <
          toyGhostKey X V time (enumeration atom.succ)
        rw [hleft, hright, (enumerationEndpoints hodd).1,
          (toyPolygonRankEnumeration_pair m group nextAtom hnext).1]
        exact (endpointKeys hodd nextAtom hnext).1
      · by_cases hlast : atom.val = 2 * m
        · have hodd : group.val % 2 = 1 := by omega
          let previousAtom : Fin (2 * m + 1) := ⟨2 * m - 1, by omega⟩
          have hprevious : previousAtom.val % 2 = group.val % 2 := by dsimp [previousAtom]; omega
          have hleft : atom.castSucc = previousAtom.succ := by apply Fin.ext; dsimp [previousAtom]; omega
          have hright : atom.succ = Fin.last (2 * m + 1) := by apply Fin.ext; dsimp; omega
          change toyGhostKey X V time (enumeration atom.castSucc) <
            toyGhostKey X V time (enumeration atom.succ)
          rw [hleft, hright, (enumerationEndpoints hodd).2,
            (toyPolygonRankEnumeration_pair m group previousAtom hprevious).2]
          exact (endpointKeys hodd previousAtom hprevious).2
        · let previousAtom : Fin (2 * m + 1) := ⟨atom.val - 1, by have := atom.isLt; omega⟩
          let nextAtom : Fin (2 * m + 1) := ⟨atom.val + 1, by have := atom.isLt; omega⟩
          have hprevious : previousAtom.val % 2 = group.val % 2 := by dsimp [previousAtom]; omega
          have hnext : nextAtom.val % 2 = group.val % 2 := by dsimp [nextAtom]; omega
          have horder : previousAtom < nextAtom := by change atom.val - 1 < atom.val + 1; omega
          have hleft : atom.castSucc = previousAtom.succ := by apply Fin.ext; dsimp [previousAtom]; omega
          have hright : atom.succ = nextAtom.castSucc := by apply Fin.ext; rfl
          change toyGhostKey X V time (enumeration atom.castSucc) <
            toyGhostKey X V time (enumeration atom.succ)
          rw [hleft, hright, (toyPolygonRankEnumeration_pair m group previousAtom hprevious).2,
            (toyPolygonRankEnumeration_pair m group nextAtom hnext).1]
          exact betweenKey previousAtom nextAtom hprevious hnext horder
  change Tuple.sort (toyGhostKey X V time) = enumeration
  symm
  apply Tuple.eq_sort_iff.mpr
  refine ⟨hstrict.monotone, ?_⟩
  intro first second hlt heq
  exact ((hstrict hlt).ne heq).elim

/-- The two actual canonical ranks attached to an original native atom
read precisely its original first and second labels, in incoming order. -/
theorem toyGhostLabelPermutation_polygon_pair (m : ℕ) (hm : 2 ≤ m)
    (tau : ℝ) (htau : 0 < tau) (group : Fin 4) (atom : Fin (2 * m + 1))
    (hparity : atom.val % 2 = group.val % 2) :
    let alpha := Real.pi / (2 * m + 2)
    let beta := ((group.val : ℝ) - 3 / 2) * alpha
    let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    let time := tau * (1 + Real.tan beta / c)
    toyGhostLabelPermutation X V time atom.castSucc = toyPolygonPairFirst m group atom ∧
      toyGhostLabelPermutation X V time atom.succ = toyPolygonPairSecond m group atom := by
  dsimp only
  rw [toyGhostLabelPermutation_polygon_group m hm tau htau group]
  exact toyPolygonRankEnumeration_pair m group atom hparity

end Boltzmann.Molecule
