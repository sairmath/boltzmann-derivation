module

public import Boltzmann.Molecule.Cutting.ToyTwoConnIncidence
public import Boltzmann.Molecule.Cutting.ToyChildBound
public import Boltzmann.Molecule.Cutting.ToyMainMono
public import Boltzmann.Molecule.Cutting.ToyProper

/-!
# Model III: upper atoms removed in pairs have no other surviving child

A degree-three upper atom has two non-fixed top ports. Its lower partner
uses its only possible live bottom port. Consequently an upper atom removed
by the lower phase cannot change any other surviving lower atom or create
a top fixed end at a surviving upper atom. This is the local mechanism behind
the DOWN comparison in Proposition 11.22.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- A degree-three atom with no fixed top port has at most one surviving
child, because the two top ports leave room for only one live bottom port. -/
theorem toy_child_unique_of_degree_three_noTop (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    {S : Finset M.Atom} {n first second : M.Atom}
    (hn : n ∈ S) (hthree : M.degreeIn S n = 3)
    (hnoTop : ∀ p : M.Port, M.portAtom p = n → M.portSide p = .top →
      M.portForm S p ≠ .nonemptyEnd .fixed)
    (hfirst : first ∈ S) (hsecond : second ∈ S)
    (hnfirst : M.Parent n first) (hnsecond : M.Parent n second) : first = second := by
  have hcard := M.toy_child_card_add_two_le_degree_at hpath hacyclic hC htop hn hnoTop
  have hle : (S.filter fun c => M.Parent n c).card ≤ 1 := by omega
  exact Finset.card_le_one.mp hle first (Finset.mem_filter.mpr ⟨hfirst, hnfirst⟩)
    second (Finset.mem_filter.mpr ⟨hsecond, hnsecond⟩)

/-- Every upper atom removed during the lower phase has no surviving child
outside that same cut. This is derived from the legal pair's actual degree. -/
theorem ToyTwoConnStep.lower_upper_cut_no_surviving_child
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    {U D : Finset M.Atom} (hdisjoint : Disjoint U D)
    {st st' : ToyTwoConnState M} {A : Finset M.Atom}
    (step : M.ToyTwoConnStep U D st A st')
    (hinv : M.ToyTwoConnCarrierInvariant U D st) (hstage : st.stage = .lower)
    (hnoTop : M.NoCTopFixedEndIn st.up.remaining (st.up.remaining ∩ U)) :
    ∀ p ∈ A, p ∈ U → ∀ q ∈ st.up.remaining \ A, ¬ M.Parent p q := by
  intro p hp hpU q hq hpq
  have hnotLower (a : M.Atom) (haD : a ∈ D) (heq : p = a) : False :=
    Finset.disjoint_left.mp hdisjoint hpU (heq.symm ▸ haD)
  cases step with
  | lowerTwo _ _ hm _ => exact hnotLower _ (Finset.mem_inter.mp hm).2 (Finset.mem_singleton.mp hp)
  | lowerChooseThree => exact Finset.notMem_empty _ hp
  | lowerChooseAny => exact Finset.notMem_empty _ hp
  | lowerSingle hs hm _ => exact hnotLower _ (hinv.lowerFocus hs hm.1) (Finset.mem_singleton.mp hp)
  | @lowerPair m upper hs hm _ hu hparent hu3 =>
      rcases Finset.mem_insert.mp hp with hpm | hpu
      · exact hnotLower m (hinv.lowerFocus hs hm.1) hpm
      · have hpu := Finset.mem_singleton.mp hpu
        subst p
        have hqeq := M.toy_child_unique_of_degree_three_noTop hpath hacyclic hC htop
          (Finset.mem_inter.mp hu).1 hu3
          (fun port hatom hside => hnoTop port (hatom ▸ hu) (hC _) hside)
          (hinv.focus hm.1) (Finset.mem_sdiff.mp hq).1 hparent hpq
        exact (Finset.mem_sdiff.mp hq).2 (by rw [← hqeq]; simp)
  | finishLower => exact Finset.notMem_empty _ hp
  | upper hs _ => rw [hstage] at hs; cases hs

/-- The lower stage preserves upper no-top-fixed ends in the actual ambient
state, despite cutting one upper atom in each selected pair. -/
theorem ToyTwoConnStep.lower_noTop_upper
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    {U D : Finset M.Atom} (hdisjoint : Disjoint U D)
    (hreverse : ∀ d ∈ D, ∀ u ∈ U, ¬ M.Parent d u)
    {st st' : ToyTwoConnState M} {A : Finset M.Atom}
    (step : M.ToyTwoConnStep U D st A st')
    (hinv : M.ToyTwoConnCarrierInvariant U D st) (hstage : st.stage = .lower)
    (hnoTop : M.NoCTopFixedEndIn st.up.remaining (st.up.remaining ∩ U)) :
    M.NoCTopFixedEndIn st'.up.remaining (st'.up.remaining ∩ U) := by
  rw [step.remaining_eq]
  apply M.toy_noTop_cut hpath hacyclic hC hnoTop
  intro p hp q hq hpq
  rcases Finset.mem_union.mp (hinv.remaining (step.atoms_subset hinv hp)) with hpU | hpD
  · exact step.lower_upper_cut_no_surviving_child hpath hacyclic hC htop hdisjoint
      hinv hstage hnoTop p hp hpU q (Finset.mem_inter.mp hq).1 hpq
  · exact hreverse p hpD q (Finset.mem_inter.mp hq).2 hpq

/-- The algorithm never returns from the upper phase to the lower phase. -/
theorem ToyTwoConnStep.lower_of_next_lower {U D : Finset M.Atom}
    {st st' : ToyTwoConnState M} {A : Finset M.Atom}
    (step : M.ToyTwoConnStep U D st A st') (hnext : st'.stage = .lower) :
    st.stage = .lower := by
  cases step <;> simp_all

/-- Every lower-phase pre-state inherits upper no-top-fixed ends from the
initial state. No claim is made about an arbitrary later UP pre-state. -/
theorem ToyTwoConnRun.lower_noTop_entries
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    {U D : Finset M.Atom} (hdisjoint : Disjoint U D)
    (hreverse : ∀ d ∈ D, ∀ u ∈ U, ¬ M.Parent d u)
    {st fin : ToyTwoConnState M} {steps : List (ToyTwoConnState M × Finset M.Atom)}
    (run : M.ToyTwoConnRun U D st steps fin)
    (hinv : M.ToyTwoConnCarrierInvariant U D st)
    (hnoTop : st.stage = .lower →
      M.NoCTopFixedEndIn st.up.remaining (st.up.remaining ∩ U)) :
    ∀ entry ∈ steps, entry.1.stage = .lower →
      M.NoCTopFixedEndIn entry.1.up.remaining (entry.1.up.remaining ∩ U) := by
  induction run with
  | nil => simp
  | cons step run ih =>
      intro entry hentry hstage
      rcases List.mem_cons.mp hentry with rfl | htail
      · exact hnoTop hstage
      · apply ih (step.carrierInvariant hinv) ?_ entry htail hstage
        intro hnext
        have hprevious := step.lower_of_next_lower hnext
        exact step.lower_noTop_upper hpath hacyclic hC htop hdisjoint hreverse
          hinv hprevious (hnoTop hprevious)

/-- In a lower-phase pair the removed upper atom has no effect on any
other lower survivor's degree. The equality compares the literal current
state after the whole cut with the state after only its lower part. -/
theorem ToyTwoConnStep.lower_degree_eq_cut_lower_part
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    {U D : Finset M.Atom} (hdisjoint : Disjoint U D)
    (hreverse : ∀ d ∈ D, ∀ u ∈ U, ¬ M.Parent d u)
    {st st' : ToyTwoConnState M} {A : Finset M.Atom}
    (step : M.ToyTwoConnStep U D st A st')
    (hinv : M.ToyTwoConnCarrierInvariant U D st) (hstage : st.stage = .lower)
    (hnoTop : M.NoCTopFixedEndIn st.up.remaining (st.up.remaining ∩ U))
    {q : M.Atom} (hq : q ∈ st'.up.remaining ∩ D) :
    M.degreeIn st'.up.remaining q = M.degreeIn (st.up.remaining \ (A ∩ D)) q := by
  have hA : A ⊆ U ∪ D := (step.atoms_subset hinv).trans hinv.remaining
  have hunion : (A ∩ D) ∪ (A ∩ U) = A := by
    rw [← Finset.inter_union_distrib_left, Finset.union_comm D U,
      Finset.inter_eq_left.mpr hA]
  have hcut : (st.up.remaining \ (A ∩ D)) \ (A ∩ U) = st'.up.remaining := by
    rw [Finset.sdiff_sdiff_left', ← Finset.sdiff_union_distrib, hunion, step.remaining_eq]
  rw [← hcut]
  apply M.toy_degree_cut_of_not_adjacent hpath hC
    (hcut.symm ▸ (Finset.mem_inter.mp hq).1)
  intro p hp hadj
  obtain ⟨hpA, hpU⟩ := Finset.mem_inter.mp hp
  rcases hadj with hpq | hqp
  · exact step.lower_upper_cut_no_surviving_child hpath hacyclic hC htop hdisjoint
      hinv hstage hnoTop p hpA hpU q
      (step.remaining_eq ▸ (Finset.mem_inter.mp hq).1) hpq
  · exact hreverse q (Finset.mem_inter.mp hq).2 p hpU hqp

/-- Once an upper atom has been removed by the lower phase, it is not a
parent of any surviving lower atom. The statement is preserved using the
actual removed-upper no-surviving-child theorem. -/
theorem ToyTwoConnStep.lower_missing_upper_no_parent
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    {U D : Finset M.Atom} (hdisjoint : Disjoint U D)
    {st st' : ToyTwoConnState M} {A : Finset M.Atom}
    (step : M.ToyTwoConnStep U D st A st')
    (hinv : M.ToyTwoConnCarrierInvariant U D st) (hstage : st.stage = .lower)
    (hnoTop : M.NoCTopFixedEndIn st.up.remaining (st.up.remaining ∩ U))
    (hmissing : ∀ p ∈ U, p ∉ st.up.remaining →
      ∀ q ∈ st.up.remaining ∩ D, ¬ M.Parent p q) :
    ∀ p ∈ U, p ∉ st'.up.remaining →
      ∀ q ∈ st'.up.remaining ∩ D, ¬ M.Parent p q := by
  intro p hpU hpnew q hq hpq
  by_cases hpold : p ∈ st.up.remaining
  · have hpA : p ∈ A := by
      by_contra hpA
      exact hpnew (step.remaining_eq.symm ▸ Finset.mem_sdiff.mpr ⟨hpold, hpA⟩)
    exact step.lower_upper_cut_no_surviving_child hpath hacyclic hC htop hdisjoint
      hinv hstage hnoTop p hpA hpU q
      (step.remaining_eq ▸ (Finset.mem_inter.mp hq).1) hpq
  · exact hmissing p hpU hpold q
      (Finset.mem_inter.mpr ⟨step.remaining_subset (Finset.mem_inter.mp hq).1,
        (Finset.mem_inter.mp hq).2⟩) hpq

/-- If the missing upper atoms have no surviving lower child, their removal
can be ignored when computing a lower survivor's actual degree. `S ∪ U`
is an explicitly displayed ambient state; it is not silently treated as a
standalone DOWN molecule. -/
theorem toyTwoConn_lower_degree_eq_restore_upper (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {S U D : Finset M.Atom}
    (hreverse : ∀ d ∈ D, ∀ u ∈ U, ¬ M.Parent d u)
    (hmissing : ∀ p ∈ U, p ∉ S → ∀ q ∈ S ∩ D, ¬ M.Parent p q)
    {q : M.Atom} (hq : q ∈ S ∩ D) :
    M.degreeIn S q = M.degreeIn (S ∪ U) q := by
  have hcarrier : (S ∪ U) \ (U \ S) = S := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  conv_lhs => rw [← hcarrier]
  apply M.toy_degree_cut_of_not_adjacent hpath hC
    (hcarrier.symm ▸ (Finset.mem_inter.mp hq).1)
  intro p hp hadj
  obtain ⟨hpU, hpS⟩ := Finset.mem_sdiff.mp hp
  rcases hadj with hpq | hqp
  · exact hmissing p hpU hpS q hq hpq
  · exact hreverse q (Finset.mem_inter.mp hq).2 p hpU hqp

end Boltzmann.Molecule.RawIncidence
