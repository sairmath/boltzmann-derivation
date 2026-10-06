module

public import Boltzmann.Molecule.Cutting.ToyTwoConnLower

/-!
# Preservation of the model III lower tree invariant

The existing Definition 11.21 transitions preserve connectedness of removed
lower atoms. This is proved for the actual anchor and lowest-ancestor choices,
including cross-layer pairs. No lower degree or connectivity conclusion is
an extra assumption on the run.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- A focused cut removes its lowest surviving lower ancestor, together
with at most one upper atom. The connected removed-lower invariant and
anchor bookkeeping are preserved on the actual new state. -/
theorem ToyTwoConnStep.lowerTreeInvariant_focused
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (hmodel : M.ToyTwoLayerStructure orientation U D rho)
    {st st' : ToyTwoConnState M} {A : Finset M.Atom}
    (step : M.ToyTwoConnStep U D st A st') (hstage : st.stage = .lower)
    (hinv : M.ToyTwoConnLowerTreeInvariant U D st)
    {m : M.Atom} (hlow : M.IsLowestIn st.up.focus m) (hcutD : A ∩ D = {m})
    (hfocus : st'.up.focus = st.up.focus \ A) (hanchor : st'.up.anchor = st.up.anchor) :
    M.ToyTwoConnLowerTreeInvariant U D st' := by
  have hmS := hinv.carrier.focus hlow.1
  obtain ⟨n, hnanchor, hnfocus⟩ : ∃ n : M.Atom,
      st.up.anchor = {n} ∧ st.up.focus = (st.up.remaining ∩ D) ∩ M.ancestorsOf n := by
    rcases hinv.anchorSpec with ⟨_, hf⟩ | hn
    · exact False.elim (Finset.notMem_empty _ (hf ▸ hlow.1))
    · exact hn
  have hlow' : M.IsLowestIn ((st.up.remaining ∩ D) ∩ M.ancestorsOf n) m := hnfocus ▸ hlow
  have hmD := hinv.carrier.lowerFocus hstage hlow.1
  have hmA : m ∈ A := (Finset.mem_inter.mp (hcutD.symm ▸ Finset.mem_singleton_self m)).1
  have hremoved : D \ st'.up.remaining = (D \ st.up.remaining) ∪ {m} := by
    rw [step.remaining_eq]
    ext a
    have hcut : a ∈ A ∧ a ∈ D ↔ a = m := by
      rw [← Finset.mem_inter, hcutD, Finset.mem_singleton]
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
    tauto
  refine ⟨step.carrierInvariant hinv.carrier,
    step.lower_noTop_upper hpath hacyclic hmodel.cMolecule htop hmodel.disjoint
      hmodel.noReverseParent hinv.carrier hstage hinv.noTop,
    step.lower_missing_upper_no_parent hpath hacyclic hmodel.cMolecule htop hmodel.disjoint
      hinv.carrier hstage hinv.noTop hinv.missingUpper, ?_, ?_, ?_⟩
  · rw [hremoved]
    apply M.toyTwoConn_removed_connected_next hmodel.cover hmodel.noReverseParent hinv.removedConnected ?_ hlow'
    intro heq
    exact hinv.anchorBoundary n (hnanchor.symm ▸ Finset.mem_singleton_self n) (heq ▸ hmS)
  · refine Or.inr ⟨n, hanchor.trans hnanchor, ?_⟩
    rw [hfocus, hnfocus, step.remaining_eq]
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  · intro a ha haS
    have han : a = n := Finset.mem_singleton.mp ((hanchor.trans hnanchor) ▸ ha)
    subst a
    have hnS := step.remaining_subset haS
    have hnD : n ∈ D := by
      have hanc : M.IsAncestor m n :=
        (M.mem_ancestorsOf n m).mp (Finset.mem_inter.mp hlow'.1).2
      have hDclosed : M.ToyNoBottom D := by
        intro p hp q hpq
        have hqcover : q ∈ U ∪ D := hmodel.cover.symm ▸ Finset.mem_univ q
        rcases Finset.mem_union.mp hqcover with hqU | hqD
        · exact False.elim (hmodel.noReverseParent p hp q hqU hpq)
        · exact hqD
      exact hDclosed.mem_of_descendant hmD hanc
    have hmn := M.toyTwoConn_lowest_eq_surviving_anchor
      (Finset.mem_inter.mpr ⟨hnS, hnD⟩) hlow'
    have hnnot := (Finset.mem_sdiff.mp (step.remaining_eq ▸ haS)).2
    exact False.elim (hnnot (hmn ▸ hmA))

/-- Every transition that remains in the lower phase preserves the actual
lower tree invariant. The degree-two constructor is ruled out by the proved
per-atom three-or-four bound; both anchor choices satisfy their boundary
condition by the original lower tree. -/
theorem ToyTwoConnStep.lowerTreeInvariant
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (hmodel : M.ToyTwoLayerStructure orientation U D rho)
    {st st' : ToyTwoConnState M} {A : Finset M.Atom}
    (step : M.ToyTwoConnStep U D st A st') (hstage : st.stage = .lower)
    (hinv : M.ToyTwoConnLowerTreeInvariant U D st) (hnext : st'.stage = .lower) :
    M.ToyTwoConnLowerTreeInvariant U D st' := by
  cases step with
  | lowerTwo _ _ hn htwo =>
      have hd := hinv.lower_three_or_four hpath hacyclic htop hbottom hmodel hn
      omega
  | @lowerChooseThree n hs hf htwo hn =>
      have step := ToyTwoConnStep.lowerChooseThree (U := U) hs hf htwo hn
      refine ⟨step.carrierInvariant hinv.carrier, hinv.noTop, hinv.missingUpper,
        hinv.removedConnected, Or.inr ⟨n, rfl, rfl⟩, ?_⟩
      intro a ha _
      have heq : a = n := Finset.mem_singleton.mp ha
      subst a
      exact Or.inr (hinv.lower_three_has_boundary hpath hacyclic htop hbottom hmodel
        (Finset.mem_filter.mp hn.1).1 (Finset.mem_filter.mp hn.1).2)
  | @lowerChooseAny n hs hf htwo hthree hn =>
      have step := ToyTwoConnStep.lowerChooseAny (U := U) hs hf htwo hthree hn
      refine ⟨step.carrierInvariant hinv.carrier, hinv.noTop, hinv.missingUpper,
        hinv.removedConnected, Or.inr ⟨n, rfl, rfl⟩, ?_⟩
      intro _ _ _
      exact Or.inl (hinv.no_three_removed_empty hpath hacyclic htop hbottom hmodel ⟨n, hn.1⟩ hthree)
  | @lowerSingle m hs hm hnot =>
      have step := ToyTwoConnStep.lowerSingle (U := U) (D := D) hs hm hnot
      apply step.lowerTreeInvariant_focused hpath hacyclic htop hmodel hs hinv hm
      · have hmD := hinv.carrier.lowerFocus hs hm.1
        ext a
        simp only [Finset.mem_inter, Finset.mem_singleton]
        exact ⟨And.left, fun heq => ⟨heq, heq.symm ▸ hmD⟩⟩
      · exact (Finset.sdiff_singleton_eq_erase _ _).symm
      · rfl
  | @lowerPair m p hs hm hm3 hp hparent hp3 =>
      have step := ToyTwoConnStep.lowerPair (D := D) hs hm hm3 hp hparent hp3
      apply step.lowerTreeInvariant_focused hpath hacyclic htop hmodel hs hinv hm
      · have hmD := hinv.carrier.lowerFocus hs hm.1
        have hpNotD : p ∉ D := fun hpD => Finset.disjoint_left.mp hmodel.disjoint
          (Finset.mem_inter.mp hp).2 hpD
        ext a
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨heq | heq, haD⟩
          · exact heq
          · exact False.elim (hpNotD (heq ▸ haD))
        · intro heq
          exact ⟨Or.inl heq, heq.symm ▸ hmD⟩
      · rfl
      · rfl
  | finishLower => cases hnext
  | upper hs _ => rw [hstage] at hs; cases hs

end Boltzmann.Molecule.RawIncidence
