module

public import Boltzmann.Molecule.Cutting.ToyCutRaw

/-! # Exact edge fibers and arities of the complete cut -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- An uncut edge has all its incidences on the same cut side. -/
theorem toyCutPortSide_eq_of_not_crosses (M : RawIncidence) (A : Finset M.Atom)
    {e : M.Edge} (hn : ¬ M.ToyCutCrosses A e) {p q : M.Port}
    (hp : M.portEdge p = e) (hq : M.portEdge q = e) :
    M.toyCutPortSide A p = M.toyCutPortSide A q := by
  by_cases hpA : M.portAtom p ∈ A <;> by_cases hqA : M.portAtom q ∈ A
  · simp [toyCutPortSide, hpA, hqA]
  · exact False.elim (hn ⟨⟨p, hp, hpA⟩, ⟨q, hq, hqA⟩⟩)
  · exact False.elim (hn ⟨⟨q, hq, hqA⟩, ⟨p, hp, hpA⟩⟩)
  · simp [toyCutPortSide, hpA, hqA]

/-- A genuine end cannot cross the cut. -/
theorem toyCutCrosses_form_bond (M : RawIncidence) (A : Finset M.Atom)
    (hpath : M.LinePathWellFormed) {e : M.Edge} (hc : M.ToyCutCrosses A e) :
    M.edgeForm e = .bond := by
  obtain ⟨⟨p, hp, hpA⟩, ⟨q, hq, hqA⟩⟩ := hc
  have hpq : p ≠ q := by rintro rfl; exact hqA hpA
  cases he : M.edgeForm e with
  | bond => rfl
  | nonemptyEnd status =>
      obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (hpath.nonemptyEndArity e status he)
      have hpr : p = r := by simpa [hr] using (M.mem_portsOfEdge e p).mpr hp
      have hqr : q = r := by simpa [hr] using (M.mem_portsOfEdge e q).mpr hq
      exact False.elim (hpq (hpr.trans hqr.symm))
  | emptyEnd =>
      have hz := M.portsOfEdge_eq_empty_of_emptyEnd hpath.emptyEndArity he
      have hm := (M.mem_portsOfEdge e p).mpr hp
      rw [hz] at hm
      exact False.elim (Finset.notMem_empty p hm)

/-- Before a cut, the two witnessed crossing ports exhaust their bond. -/
theorem toyCutCrosses_ports_eq_pair (M : RawIncidence) (A : Finset M.Atom)
    (hpath : M.LinePathWellFormed) {e : M.Edge} {p q : M.Port}
    (hp : M.portEdge p = e) (hq : M.portEdge q = e)
    (hpA : M.portAtom p ∈ A) (hqA : M.portAtom q ∉ A) :
    M.portsOfEdge e = {p, q} := by
  have hpq : p ≠ q := by rintro rfl; exact hqA hpA
  have hb := M.toyCutCrosses_form_bond A hpath ⟨⟨p, hp, hpA⟩, ⟨q, hq, hqA⟩⟩
  apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact (M.mem_portsOfEdge e _).mpr hp
    · exact (M.mem_portsOfEdge e _).mpr hq
  · simp [hpath.bondOrientation.bondsHaveTwoPorts e hb, hpq]

/-- The edge fiber of an uncut copy is the entire original edge fiber. -/
theorem toyCutRaw_portsOfEdge_of_not_crosses (M : RawIncidence) (A : Finset M.Atom)
    (hpath : M.LinePathWellFormed) (e : (M.toyCutRaw A).Edge)
    (hn : ¬ M.ToyCutCrosses A (M.toyCutEdgeEquiv A e).1.1) :
    (M.toyCutRaw A).portsOfEdge e = M.portsOfEdge (M.toyCutEdgeEquiv A e).1.1 := by
  ext p
  rw [mem_portsOfEdge, M.mem_portsOfEdge, M.toyCutRaw_portEdge_eq_iff_decode]
  constructor
  · exact And.left
  · intro hp
    refine ⟨hp, ?_⟩
    have he := (M.toyCutEdgeEquiv A e).2
    rw [mem_toyCutEdgeCopies] at he
    rcases he with ⟨q, hq, hqs⟩ | ⟨hempty, _⟩
    · exact (M.toyCutPortSide_eq_of_not_crosses A hn hp hq).trans hqs
    · have hz := M.portsOfEdge_eq_empty_of_emptyEnd hpath.emptyEndArity hempty
      have hm := (M.mem_portsOfEdge _ p).mpr hp
      rw [hz] at hm
      exact False.elim (Finset.notMem_empty p hm)

/-- Each copy of a crossing bond has exactly one of its two original ports. -/
theorem toyCutRaw_portsOfEdge_of_crosses (M : RawIncidence) (A : Finset M.Atom)
    (hpath : M.LinePathWellFormed) (e : (M.toyCutRaw A).Edge)
    (hc : M.ToyCutCrosses A (M.toyCutEdgeEquiv A e).1.1) :
    ∃ p : M.Port, (M.toyCutRaw A).portsOfEdge e = {p} := by
  obtain ⟨⟨p, hp, hpA⟩, ⟨q, hq, hqA⟩⟩ := hc
  have hfib := M.toyCutCrosses_ports_eq_pair A hpath hp hq hpA hqA
  have hpq : p ≠ q := by rintro rfl; exact hqA hpA
  have hsidep : M.toyCutPortSide A p = true := (M.toyCutPortSide_eq_true A p).mpr hpA
  have hsideq : M.toyCutPortSide A q = false := (M.toyCutPortSide_eq_false A q).mpr hqA
  have hports (r : M.Port) :
      M.portEdge r = (M.toyCutEdgeEquiv A e).1.1 ↔ r = p ∨ r = q := by
    rw [← M.mem_portsOfEdge, hfib]
    simp
  cases hs : (M.toyCutEdgeEquiv A e).1.2 with
  | false =>
      refine ⟨q, ?_⟩
      ext r
      rw [mem_portsOfEdge, M.toyCutRaw_portEdge_eq_iff_decode, hports]
      simp only [hs, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hr⟩
        · simp [hsidep] at hr
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, hsideq⟩
  | true =>
      refine ⟨p, ?_⟩
      ext r
      rw [mem_portsOfEdge, M.toyCutRaw_portEdge_eq_iff_decode, hports]
      simp only [hs, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hr⟩
        · rfl
        · simp [hsideq] at hr
      · rintro rfl
        exact ⟨Or.inl rfl, hsidep⟩

theorem toyCutRaw_bond_iff (M : RawIncidence) (A : Finset M.Atom)
    (e : (M.toyCutRaw A).Edge) : (M.toyCutRaw A).edgeForm e = .bond ↔
      ¬ M.ToyCutCrosses A (M.toyCutEdgeEquiv A e).1.1 ∧
        M.edgeForm (M.toyCutEdgeEquiv A e).1.1 = .bond := by
  rw [M.toyCutRaw_edgeForm]
  split <;> simp_all

theorem toyCutRaw_bondOrientation (M : RawIncidence) (A : Finset M.Atom)
    (hpath : M.LinePathWellFormed) : (M.toyCutRaw A).BondOrientationWellFormed := by
  have fibers (e : (M.toyCutRaw A).Edge) (side : Side)
      (hb : (M.toyCutRaw A).edgeForm e = .bond) :
      (M.toyCutRaw A).portsOfEdgeOnSide e side =
        M.portsOfEdgeOnSide (M.toyCutEdgeEquiv A e).1.1 side := by
    unfold portsOfEdgeOnSide
    rw [M.toyCutRaw_portsOfEdge_of_not_crosses A hpath e
      ((M.toyCutRaw_bond_iff A e).mp hb).1]
  constructor
  · intro e hb
    rw [fibers e .bottom hb]
    exact hpath.bondOrientation.bottomPort_card _ ((M.toyCutRaw_bond_iff A e).mp hb).2
  · intro e hb
    rw [fibers e .top hb]
    exact hpath.bondOrientation.topPort_card _ ((M.toyCutRaw_bond_iff A e).mp hb).2

theorem toyCutRaw_nonemptyEndArity (M : RawIncidence) (A : Finset M.Atom)
    (hpath : M.LinePathWellFormed) : (M.toyCutRaw A).NonemptyEndsHaveOnePort := by
  intro e status he
  by_cases hc : M.ToyCutCrosses A (M.toyCutEdgeEquiv A e).1.1
  · obtain ⟨p, hp⟩ := M.toyCutRaw_portsOfEdge_of_crosses A hpath e hc
    rw [hp, Finset.card_singleton]
  · rw [M.toyCutRaw_portsOfEdge_of_not_crosses A hpath e hc]
    apply hpath.nonemptyEndArity _ status
    simpa only [M.toyCutRaw_edgeForm, ite_eq_right hc] using he

theorem toyCutRaw_emptyEndArity (M : RawIncidence) (A : Finset M.Atom)
    (hpath : M.LinePathWellFormed) : (M.toyCutRaw A).EmptyEndsHaveNoPorts := by
  intro e he
  have hc : ¬ M.ToyCutCrosses A (M.toyCutEdgeEquiv A e).1.1 := by
    intro hc
    simp only [ite_eq_left hc] at he
    contradiction
  rw [M.toyCutRaw_portsOfEdge_of_not_crosses A hpath e hc]
  apply hpath.emptyEndArity
  simpa only [M.toyCutRaw_edgeForm, ite_eq_right hc] using he

end Boltzmann.Molecule.RawIncidence
