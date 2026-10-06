module

public import Boltzmann.Molecule.Cutting.ToyTwoConnLowerStep

/-!
# Model III: actual lower runs have degree-three cuts after their first cut

The phase order and lower-tree invariant are propagated through the existing
execution relation. A nonempty removed lower set forces every subsequent
cut lower atom to lie on its boundary and thus to have degree three.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- A run ending in the lower stage has stayed in that stage throughout. -/
theorem ToyTwoConnRun.lower_of_final_lower {U D : Finset M.Atom}
    {st fin : ToyTwoConnState M} {steps : List (ToyTwoConnState M × Finset M.Atom)}
    (run : M.ToyTwoConnRun U D st steps fin) (hfin : fin.stage = .lower) :
    st.stage = .lower := by
  induction run with
  | nil => exact hfin
  | cons step run ih => exact step.lower_of_next_lower (ih hfin)

/-- Every pre-state in a run ending in the lower stage is lower. -/
theorem ToyTwoConnRun.entries_lower_of_final_lower {U D : Finset M.Atom}
    {st fin : ToyTwoConnState M} {steps : List (ToyTwoConnState M × Finset M.Atom)}
    (run : M.ToyTwoConnRun U D st steps fin) (hfin : fin.stage = .lower) :
    ∀ entry ∈ steps, entry.1.stage = .lower := by
  induction run with
  | nil => simp
  | cons step run ih =>
      intro entry he
      rcases List.mem_cons.mp he with rfl | he
      · exact step.lower_of_next_lower (run.lower_of_final_lower hfin)
      · exact ih hfin entry he

/-- The lower-tree invariant is preserved at the final state of every
actual lower-phase run. -/
theorem ToyTwoConnRun.lowerTreeInvariant_final
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (hmodel : M.ToyTwoLayerStructure orientation U D rho)
    {st fin : ToyTwoConnState M} {steps : List (ToyTwoConnState M × Finset M.Atom)}
    (run : M.ToyTwoConnRun U D st steps fin) (hfin : fin.stage = .lower)
    (hinv : M.ToyTwoConnLowerTreeInvariant U D st) :
    M.ToyTwoConnLowerTreeInvariant U D fin := by
  induction run with
  | nil => exact hinv
  | cons step run ih =>
      have hnext := run.lower_of_final_lower hfin
      exact ih hfin (step.lowerTreeInvariant hpath hacyclic htop hbottom hmodel
        (step.lower_of_next_lower hnext) hinv hnext)

/-- The same proved invariant is available at every recorded lower cut. -/
theorem ToyTwoConnRun.lowerTreeInvariant_entries
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (hmodel : M.ToyTwoLayerStructure orientation U D rho)
    {st fin : ToyTwoConnState M} {steps : List (ToyTwoConnState M × Finset M.Atom)}
    (run : M.ToyTwoConnRun U D st steps fin) (hfin : fin.stage = .lower)
    (hinv : M.ToyTwoConnLowerTreeInvariant U D st) :
    ∀ entry ∈ steps, M.ToyTwoConnLowerTreeInvariant U D entry.1 := by
  induction run with
  | nil => simp
  | cons step run ih =>
      intro entry he
      rcases List.mem_cons.mp he with rfl | he
      · exact hinv
      · have hnext := run.lower_of_final_lower hfin
        exact ih hfin (step.lowerTreeInvariant hpath hacyclic htop hbottom hmodel
          (step.lower_of_next_lower hnext) hinv hnext) entry he

/-- After some lower atom has been removed, the next lowest focused lower
atom is degree three, by its actual path to the removed set. -/
theorem ToyTwoConnLowerTreeInvariant.focus_three_of_removed_nonempty
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (hmodel : M.ToyTwoLayerStructure orientation U D rho)
    {st : ToyTwoConnState M} (hinv : M.ToyTwoConnLowerTreeInvariant U D st)
    (hstage : st.stage = .lower) (hne : (D \ st.up.remaining).Nonempty)
    {m : M.Atom} (hlow : M.IsLowestIn st.up.focus m) :
    M.degreeIn st.up.remaining m = 3 := by
  have hm := Finset.mem_inter.mpr ⟨hinv.carrier.focus hlow.1, hinv.carrier.lowerFocus hstage hlow.1⟩
  obtain ⟨n, hnanchor, hnfocus⟩ : ∃ n : M.Atom,
      st.up.anchor = {n} ∧ st.up.focus = (st.up.remaining ∩ D) ∩ M.ancestorsOf n := by
    rcases hinv.anchorSpec with ⟨_, hf⟩ | h
    · exact False.elim (Finset.notMem_empty _ (hf ▸ hlow.1))
    · exact h
  have hlow' : M.IsLowestIn ((st.up.remaining ∩ D) ∩ M.ancestorsOf n) m := hnfocus ▸ hlow
  obtain ⟨b, hb, hbm⟩ : ∃ b ∈ D \ st.up.remaining, M.BondAdjacent b m := by
    rcases M.toyTwoConn_lowest_ancestor_or_missing_child hmodel.cover hmodel.noReverseParent hlow' with heq | ⟨b, hb, hmb⟩
    · have hboundary := hinv.anchorBoundary n (hnanchor.symm ▸ Finset.mem_singleton_self n)
        (heq ▸ (Finset.mem_inter.mp hm).1)
      rcases hboundary with hzero | ⟨b, hb, hbn⟩
      · exact False.elim (Finset.nonempty_iff_ne_empty.mp hne hzero)
      · exact ⟨b, hb, heq.symm ▸ hbn⟩
    · exact ⟨b, hb, Or.inr hmb⟩
  exact hinv.lower_boundary_three hpath hacyclic htop hbottom hmodel hb hm hbm

/-- Every lower atom cut after the first lower cut has degree three. This
is a property of the actual transition, not a supplied degree certificate. -/
theorem ToyTwoConnStep.lower_cut_three_of_removed_nonempty
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (hmodel : M.ToyTwoLayerStructure orientation U D rho)
    {st st' : ToyTwoConnState M} {A : Finset M.Atom}
    (step : M.ToyTwoConnStep U D st A st') (hstage : st.stage = .lower)
    (hinv : M.ToyTwoConnLowerTreeInvariant U D st)
    (hne : (D \ st.up.remaining).Nonempty)
    {m : M.Atom} (hm : m ∈ A ∩ D) : M.degreeIn st.up.remaining m = 3 := by
  cases step with
  | lowerTwo _ _ hn htwo =>
      have hd := hinv.lower_three_or_four hpath hacyclic htop hbottom hmodel hn
      omega
  | lowerChooseThree => simp at hm
  | lowerChooseAny => simp at hm
  | lowerSingle hs hlow _ =>
      have heq := Finset.mem_singleton.mp (Finset.mem_inter.mp hm).1
      subst m
      exact hinv.focus_three_of_removed_nonempty hpath hacyclic htop hbottom hmodel hs hne hlow
  | @lowerPair n p _ _ hn3 hp _ _ =>
      have hmn : m = n := by
        rcases Finset.mem_insert.mp (Finset.mem_inter.mp hm).1 with heq | heq
        · exact heq
        · have heq := Finset.mem_singleton.mp heq
          exact False.elim (Finset.disjoint_left.mp hmodel.disjoint
            (Finset.mem_inter.mp hp).2 (heq ▸ (Finset.mem_inter.mp hm).2))
      exact hmn.symm ▸ hn3
  | finishLower => simp at hm
  | upper hs _ => rw [hstage] at hs; cases hs

/-- Every nonempty lower-phase output is a singleton `{3}`, singleton `{4}`,
or a genuine cross-layer `{33}`. In particular all these outputs are elementary. -/
theorem ToyTwoConnStep.lower_piece_shape
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (hmodel : M.ToyTwoLayerStructure orientation U D rho)
    {st st' : ToyTwoConnState M} {A : Finset M.Atom}
    (step : M.ToyTwoConnStep U D st A st') (hstage : st.stage = .lower)
    (hinv : M.ToyTwoConnLowerTreeInvariant U D st) (hA : A.Nonempty) :
    M.PieceIsThree st.up.remaining A ∨ M.PieceIsFour st.up.remaining A ∨
      M.PieceIsThirtyThree st.up.remaining A := by
  cases step with
  | lowerTwo _ _ hn htwo =>
      have hd := hinv.lower_three_or_four hpath hacyclic htop hbottom hmodel hn
      omega
  | lowerChooseThree => simp at hA
  | lowerChooseAny => simp at hA
  | lowerSingle hs hm _ =>
      rcases hinv.lower_three_or_four hpath hacyclic htop hbottom hmodel
        (Finset.mem_inter.mpr ⟨hinv.carrier.focus hm.1, hinv.carrier.lowerFocus hs hm.1⟩) with h3 | h4
      · exact Or.inl (M.pieceIsThree_of_degreeIn_eq_three hpath (M.isRegular_of_isCMolecule hmodel.cMolecule) h3)
      · exact Or.inr (Or.inl (M.pieceIsFour_of_degreeIn_eq_four hpath (M.isRegular_of_isCMolecule hmodel.cMolecule) h4))
  | @lowerPair m p hs hm hm3 hp hparent hp3 =>
      have hne : m ≠ p := fun heq => Finset.disjoint_left.mp hmodel.disjoint
        (Finset.mem_inter.mp hp).2 (heq ▸ hinv.carrier.lowerFocus hs hm.1)
      exact Or.inr (Or.inr (M.toy_pieceIsThirtyThree_of_adjacent hpath hacyclic hmodel.cMolecule
        (hinv.carrier.focus hm.1) (Finset.mem_inter.mp hp).1 hne (Or.inr hparent) hm3 hp3))
  | finishLower => simp at hA
  | upper hs _ => rw [hstage] at hs; cases hs

end Boltzmann.Molecule.RawIncidence
