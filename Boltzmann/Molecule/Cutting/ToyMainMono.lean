module

public import Boltzmann.Molecule.Cutting.ToyMainInvariant

/-!
# Monotonicity of upper cuts in toy model I

Locked source: arXiv:2408.07818v3, Proposition 11.7, printed pages 104--107.
The no-top-fixed-end assertion is proved on the upper atoms in the whole
ambient state, and is preserved through actual lower greedy cuts.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- Cutting atoms that are not parents of any surviving atom of `U`
preserves the no-top-fixed-end condition on that displayed upper carrier. -/
theorem toy_noTop_cut (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (hC : M.IsCMolecule)
    {S U A : Finset M.Atom} (hnoTop : M.NoCTopFixedEndIn S (S ∩ U))
    (hparent : ∀ a ∈ A, ∀ q ∈ (S \ A) ∩ U, ¬ M.Parent a q) :
    M.NoCTopFixedEndIn (S \ A) ((S \ A) ∩ U) := by
  intro p hp hc hside hfixed
  have hpS := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hp).1).1
  have hold := hnoTop p (Finset.mem_inter.mpr ⟨hpS, (Finset.mem_inter.mp hp).2⟩) hc hside
  obtain ⟨b, hbS, hbnew, hbparent, _⟩ :=
    M.exists_cut_ovParent_of_newlyFixed_top hpath Finset.sdiff_subset hc hside
      (Finset.mem_inter.mp hp).1 hold hfixed
  have hbA : b ∈ A := by
    by_contra hn
    exact hbnew (Finset.mem_sdiff.mpr ⟨hbS, hn⟩)
  exact hparent b hbA (M.portAtom p) hp
    ((M.toy_ovParentIn_iff hpath hacyclic hC).mp hbparent).2.2

/-- Every model-I step preserves upper no-top fixed ends, including the
interleaved lower greedy and final lower singleton operations. -/
theorem ToyMainStep.noTop_modelI {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (hC : M.IsCMolecule)
    {U D X : Finset M.Atom} {st st' : ToyMainState M} {op : ToyMainAction M}
    (h : M.ToyMainStep .modelI U D X st op st')
    (hreverse : ∀ d ∈ D, ∀ u ∈ U, ¬ M.Parent d u)
    (hlow : ∀ n ∈ st.up.focus, M.IsLowestIn (st.up.remaining ∩ U) n)
    (hnoTop : M.NoCTopFixedEndIn st.up.remaining (st.up.remaining ∩ U)) :
    M.NoCTopFixedEndIn st'.up.remaining (st'.up.remaining ∩ U) := by
  rw [h.remaining_eq]
  apply M.toy_noTop_cut hpath hacyclic hC hnoTop
  intro a ha q hq haq
  have hqSU : q ∈ st.up.remaining ∩ U := Finset.mem_inter.mpr
    ⟨(Finset.mem_sdiff.mp (Finset.mem_inter.mp hq).1).1, (Finset.mem_inter.mp hq).2⟩
  have upper {n : M.Atom} (hn : n ∈ st.up.focus) (hnq : M.Parent n q) : False :=
    (hlow n hn).2 q hqSU (M.precedes_of_parent hnq)
  have lower {n : M.Atom} (hn : n ∈ D) (hnq : M.Parent n q) : False :=
    hreverse n hn q (Finset.mem_inter.mp hq).2 hnq
  cases h with
  | chooseI => exact Finset.notMem_empty _ ha
  | cutTwoPlus hkind => cases hkind
  | choosePlus hkind => cases hkind
  | choosePlusAny hkind => cases hkind
  | upperSingle _ hn _ =>
      have heq := Finset.mem_singleton.mp ha
      subst a
      exact upper hn.1 haq
  | upperPair _ hn hm _ _ _ =>
      rcases Finset.mem_insert.mp ha with heq | heq
      · subst a
        exact upper hn.1 haq
      · have heq' := Finset.mem_singleton.mp heq
        subst a
        exact lower (Finset.mem_inter.mp hm).2 haq
  | upperSplitPair _ hn hm _ _ _ =>
      rcases Finset.mem_insert.mp ha with heq | heq
      · subst a
        exact upper hn.1 haq
      · have heq' := Finset.mem_singleton.mp heq
        subst a
        exact lower (Finset.mem_inter.mp hm).2 haq
  | greedy _ hop => exact lower (Finset.mem_inter.mp (hop.atoms_subset ha)).2 haq
  | resumeUpper => exact Finset.notMem_empty _ ha
  | nextAnchor => exact Finset.notMem_empty _ ha
  | beginFinalLower => exact Finset.notMem_empty _ ha
  | finalLowerSingle _ _ _ _ hn _ =>
      have heq := Finset.mem_singleton.mp ha
      subst a
      exact lower (Finset.mem_inter.mp hn).2 haq

/-- Every model-I pre-state has no upper top fixed end, on the literal
ambient surviving state, from the same property before the run. -/
theorem ToyMainRun.modelI_noTop_entries {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (hC : M.IsCMolecule)
    {U D X : Finset M.Atom} {st fin : ToyMainState M}
    {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun .modelI U D X st steps fin) (hdis : Disjoint U D)
    (hreverse : ∀ d ∈ D, ∀ u ∈ U, ¬ M.Parent d u)
    (hf : st.up.focus ⊆ st.up.remaining ∩ U)
    (hlow : ∀ n ∈ st.up.focus, M.IsLowestIn (st.up.remaining ∩ U) n)
    (hnoTop : M.NoCTopFixedEndIn st.up.remaining (st.up.remaining ∩ U)) :
    ∀ entry ∈ steps,
      M.NoCTopFixedEndIn entry.1.up.remaining (entry.1.up.remaining ∩ U) := by
  induction run with
  | nil => simp
  | cons hstep _ ih =>
      intro entry hentry
      rcases List.mem_cons.mp hentry with heq | htail
      · subst entry
        exact hnoTop
      · exact ih (hstep.focus_subset hdis hf) (hstep.lowest_modelI hdis hf hlow)
          (hstep.noTop_modelI hpath hacyclic hC hreverse hlow hnoTop) entry htail


/-- A displayed C-atom with two nonfixed top ports has degree at least two,
regardless of fixed ends at atoms outside the displayed carrier. -/
theorem toy_two_le_degree_noTop_at (M : RawIncidence)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    {S E : Finset M.Atom} (hnoTop : M.NoCTopFixedEndIn S E)
    {n : M.Atom} (hn : n ∈ E) : 2 ≤ M.degreeIn S n := by
  have hsub : M.topPortsAt n ⊆ M.nonFixedPortsIn S n := by
    intro p hp
    obtain ⟨hpn, hside⟩ := (M.mem_topPortsAt n p).mp hp
    exact (M.mem_nonFixedPortsIn S n p).mpr
      ⟨hpn, hnoTop p (hpn ▸ hn) (hC _) hside⟩
  have hcard := Finset.card_le_card hsub
  change 2 ≤ (M.nonFixedPortsIn S n).card
  simpa only [M.card_topPortsAt htop n] using hcard

/-- A live child bond adds a bottom port distinct from both nonfixed top
ports. This gives the local degree-three lower bound for a cross pair. -/
theorem toy_three_le_degree_noTop_live_child (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    {S E : Finset M.Atom} (hnoTop : M.NoCTopFixedEndIn S E)
    {n c : M.Atom} (hnE : n ∈ E) (hn : n ∈ S) (hc : c ∈ S)
    (hparent : M.Parent n c) : 3 ≤ M.degreeIn S n := by
  obtain ⟨p, hpn, hbottom, hlive, _⟩ :=
    M.toy_child_live_bottom_port hpath hacyclic hC hn hc hparent
  have hpnot : p ∉ M.topPortsAt n := by
    intro hp
    have ht := ((M.mem_topPortsAt n p).mp hp).2
    rw [hbottom] at ht
    exact Side.noConfusion ht
  have hsub : insert p (M.topPortsAt n) ⊆ M.nonFixedPortsIn S n := by
    intro q hq
    rcases Finset.mem_insert.mp hq with heq | hq
    · subst q
      exact (M.mem_nonFixedPortsIn S n p).mpr
        ⟨hpn, by rw [hlive]; exact EdgeForm.noConfusion⟩
    · obtain ⟨hqn, hside⟩ := (M.mem_topPortsAt n q).mp hq
      exact (M.mem_nonFixedPortsIn S n q).mpr
        ⟨hqn, hnoTop q (hqn ▸ hnE) (hC _) hside⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hpnot, M.card_topPortsAt htop n] at hcard
  exact hcard

/-- In a model-I upper pair the upper degree is exactly three. It cannot be
two because the lower partner is a surviving child, and the constructor
excludes four. No conclusion about the pair is assumed. -/
theorem ToyMainStep.upperPair_degree_modelI {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {U D X : Finset M.Atom} {st st' : ToyMainState M} {n m : M.Atom}
    (step : M.ToyMainStep .modelI U D X st (.upperPair n m) st')
    (hreverse : ∀ d ∈ D, ∀ u ∈ U, ¬ M.Parent d u)
    (hf : st.up.focus ⊆ st.up.remaining ∩ U)
    (hnoTop : M.NoCTopFixedEndIn st.up.remaining (st.up.remaining ∩ U)) :
    M.degreeIn st.up.remaining n = 3 := by
  cases step with
  | upperPair _ hn hm hadj _ hn4 =>
      have hnSU := hf hn.1
      have hparent : M.Parent n m := hadj.resolve_right
        (hreverse m (Finset.mem_inter.mp hm).2 n (Finset.mem_inter.mp hnSU).2)
      have hthree := M.toy_three_le_degree_noTop_live_child hpath hacyclic hC htop
        hnoTop hnSU (Finset.mem_inter.mp hnSU).1 (Finset.mem_inter.mp hm).1 hparent
      have hfour := M.degreeIn_add_card_fixedPortsIn htop hbottom st.up.remaining n
      omega

end Boltzmann.Molecule.RawIncidence
