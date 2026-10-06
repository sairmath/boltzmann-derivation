module

public import Boltzmann.Molecule.Cutting.ToyPolygonGroupDisjoint
public import Boltzmann.Molecule.Cutting.ToyPolygonPairGroup

/-!
# No third original label at a specified polygon pair crossing

A purported third label at the same scalar coordinate gives another
actual pair crossing at that time. The existing window classification
and original-pair coverage place it in one of the four groups. Strict
chronological group order and same-group original-label disjointness then
force it to be the original pair. No absence of triple intersections is
assumed, and simultaneous disjoint pairs are still allowed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

/-- At the actual unperturbed crossing of an original native pair, every
other original label has a different scalar coordinate. The statement
allows other disjoint pairs to cross at the same group time. -/
theorem toyPolygonPair_no_third_at_crossing (m : ℕ) (hm : 2 ≤ m)
    (tau : ℝ) (htau : 0 < tau) (group : Fin 4) (atom : Fin (2 * m + 1))
    (hparity : atom.val % 2 = group.val % 2) (other : Fin (2 * m + 2))
    (hneFirst : other ≠ toyPolygonPairFirst m group atom)
    (hneSecond : other ≠ toyPolygonPairSecond m group atom) :
    let alpha := Real.pi / (2 * m + 2)
    let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    let first := toyPolygonPairFirst m group atom
    let second := toyPolygonPairSecond m group atom
    let time := toyAffineCrossingTime X V first second
    X other + time * V other ≠ X first + time * V first := by
  let alpha : ℝ := Real.pi / (2 * m + 2)
  let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
  let c := Real.tan (2 * alpha)
  let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
  let V := fun label => (c / tau) * Real.sin (angle label)
  let first := toyPolygonPairFirst m group atom
  let second := toyPolygonPairSecond m group atom
  let time := toyAffineCrossingTime X V first second
  let groupTime := fun g : Fin 4 => tau *
    (1 + Real.tan (((g.val : ℝ) - 3 / 2) * alpha) / c)
  change X other + time * V other ≠ X first + time * V first
  intro hcoincide
  have hV : Function.Injective V := by
    have h := toy_polygon_velocity_injective (2 * m + 2) ⟨m + 1, by omega⟩
      (by omega) tau htau
    push_cast at h
    exact h
  have hvelocity : V first ≠ V other := fun heq => hneFirst (hV heq).symm
  have htime : time = groupTime group :=
    toyPolygonPair_crossingTime_eq_group m hm tau htau group atom hparity
  have hnewTime : toyAffineCrossingTime X V first other = time :=
    ((toyAffineCrossingTime_eq_iff X V first other hvelocity time).mpr hcoincide.symm).symm
  have hmem : toyAffineCrossingTime X V first other ∈ Set.Ioo 0 (2 * tau) := by
    rw [hnewTime, htime]
    exact toy_polygon_group_time_mem_Ioo m hm tau htau group
  have hwindow := (toy_polygon_crossingTime_mem_Ioo_iff m hm tau htau first other hneFirst.symm).mp hmem
  have hsomeGroup : ∃ nextGroup : Fin 4,
      (first.val + other.val) % (2 * m + 2) =
        (nextGroup.val + (2 * m + 2) - 1) % (2 * m + 2) := by
    rcases hwindow with hlast | hzero | hone | htwo
    · refine ⟨⟨0, by omega⟩, ?_⟩
      change (first.val + other.val) % (2 * m + 2) = (0 + (2 * m + 2) - 1) % (2 * m + 2)
      rw [show 0 + (2 * m + 2) - 1 = 2 * m + 1 by omega,
        Nat.mod_eq_of_lt (show 2 * m + 1 < 2 * m + 2 by omega)]
      exact hlast
    · refine ⟨⟨1, by omega⟩, ?_⟩
      change (first.val + other.val) % (2 * m + 2) = (1 + (2 * m + 2) - 1) % (2 * m + 2)
      rw [show 1 + (2 * m + 2) - 1 = 2 * m + 2 by omega, Nat.mod_self]
      exact hzero
    · refine ⟨⟨2, by omega⟩, ?_⟩
      change (first.val + other.val) % (2 * m + 2) = (2 + (2 * m + 2) - 1) % (2 * m + 2)
      rw [show 2 + (2 * m + 2) - 1 = 1 + (2 * m + 2) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (show 1 < 2 * m + 2 by omega)]
      exact hone
    · refine ⟨⟨3, by omega⟩, ?_⟩
      change (first.val + other.val) % (2 * m + 2) = (3 + (2 * m + 2) - 1) % (2 * m + 2)
      rw [show 3 + (2 * m + 2) - 1 = 2 + (2 * m + 2) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (show 2 < 2 * m + 2 by omega)]
      exact htwo
  obtain ⟨nextGroup, hnextGroup⟩ := hsomeGroup
  obtain ⟨nextAtom, ⟨hnextParity, hnextPair⟩, _⟩ :=
    (toyPolygonPair_group_iff_existsUnique m hm nextGroup first other hneFirst.symm).mp hnextGroup
  have hnextTime : toyAffineCrossingTime X V (toyPolygonPairFirst m nextGroup nextAtom)
      (toyPolygonPairSecond m nextGroup nextAtom) = groupTime nextGroup :=
    toyPolygonPair_crossingTime_eq_group m hm tau htau nextGroup nextAtom hnextParity
  have hnextVelocity : V (toyPolygonPairFirst m nextGroup nextAtom) ≠
      V (toyPolygonPairSecond m nextGroup nextAtom) := fun heq =>
    toyPolygonPair_ne m nextGroup nextAtom hnextParity (hV heq)
  have hnextCoordinate := (toyAffineCrossingTime_eq_iff X V _ _ hnextVelocity
    (groupTime nextGroup)).mp hnextTime.symm
  have hnextActual : groupTime nextGroup = toyAffineCrossingTime X V first other := by
    apply (toyAffineCrossingTime_eq_iff X V first other hvelocity _).mpr
    rcases hnextPair with hordered | hswapped
    · simpa only [hordered.1, hordered.2] using hnextCoordinate
    · simpa only [hswapped.1, hswapped.2] using hnextCoordinate.symm
  have hgroups : nextGroup = group :=
    (toy_polygon_group_times_strictMono m hm tau htau).injective
      (hnextActual.trans (hnewTime.trans htime))
  subst nextGroup
  have hshared : first = toyPolygonPairFirst m group nextAtom ∨
      first = toyPolygonPairSecond m group nextAtom := by
    rcases hnextPair with hordered | hswapped
    · exact .inl hordered.1.symm
    · exact .inr hswapped.2.symm
  have hatoms := toyPolygonPair_shared_label_eq m group atom nextAtom hparity hnextParity
    first (.inl rfl) hshared
  subst nextAtom
  rcases hnextPair with hordered | hswapped
  · exact hneSecond hordered.2.symm
  · exact toyPolygonPair_ne m group atom hparity hswapped.2.symm

end Boltzmann.Molecule
