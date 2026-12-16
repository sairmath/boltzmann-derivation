module

public import Boltzmann.Molecule.Cutting.ToyPlusLower
public import Boltzmann.Molecule.Cutting.ToyMainFour

/-!
# The actual upper MONO regions in model I plus

Locked source: arXiv:2408.07818v3, printed pages 110--113. The original `X`
is fixed for the entire execution. The existing no-fixed-end predicates
are applied to the exact upper carriers in the ambient surviving state;
lower normalization may change ports elsewhere.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- The focused main algorithm's state invariant. The descendant set and
all port predicates are existing definitions. Every field is proved initially
and preserved through actual cuts below. The anchor degree condition of the
UP algorithm is intentionally not asserted for an anchor selected from `X`. -/
structure ToyPlusStateInvariant (M : RawIncidence) (U X : Finset M.Atom)
    (st : UpState M) : Prop where
  focus_subset : st.focus ⊆ st.remaining ∩ U
  anchor_spec : (st.anchor = ∅ ∧ st.focus = ∅) ∨
    ∃ n, st.anchor = {n} ∧ st.focus = M.descendantsIn (st.remaining ∩ U) n
  outside_X : ∀ n ∈ st.focus \ st.anchor, n ∉ X
  noBottom : M.NoCBottomFixedEndIn st.remaining (st.focus \ st.anchor)
  noTop : M.NoCTopFixedEndIn st.remaining ((st.remaining ∩ U) \ (st.focus \ st.anchor))

/-- Empty focus exposes the entire surviving upper carrier to the no-top
part of MONO, exactly when the degree-two priority test is performed. -/
theorem ToyPlusStateInvariant.noTop_of_focus_empty {M : RawIncidence}
    {U X : Finset M.Atom} {st : UpState M}
    (h : M.ToyPlusStateInvariant U X st) (hf : st.focus = ∅) :
    M.NoCTopFixedEndIn st.remaining (st.remaining ∩ U) := by
  simpa [hf] using h.noTop

/-- Every degree-four atom has no fixed port, on either side. -/
theorem toy_port_ne_fixed_of_degree_four (M : RawIncidence)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S : Finset M.Atom} {n : M.Atom} (h4 : M.degreeIn S n = 4)
    {p : M.Port} (hpn : M.portAtom p = n) :
    M.portForm S p ≠ .nonemptyEnd .fixed := by
  have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom S n
  have hzero : M.fixedPortsIn S n = ∅ := Finset.card_eq_zero.mp (by omega)
  intro hp
  have hmem := (M.mem_fixedPortsIn S n p).mpr ⟨hpn, hp⟩
  rw [hzero] at hmem
  exact Finset.notMem_empty _ hmem

/-- The full initial toy molecule satisfies the upper MONO invariant. -/
theorem toyPlusStateInvariant_initial (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (hfull : M.IsFull) (U X : Finset M.Atom) :
    M.ToyPlusStateInvariant U X M.initialUpState := by
  refine ⟨by simp [initialUpState], Or.inl ⟨rfl, rfl⟩,
    by simp [initialUpState], ?_, ?_⟩
  · intro p hp
    simp [initialUpState] at hp
  · intro p _ _ _
    apply M.toy_port_ne_fixed_of_degree_four htop hbottom (n := M.portAtom p) _ rfl
    exact (M.degreeIn_univ_eq_degree hpath hacyclic _).trans
      ((M.forall_degree_eq_four_iff_isFull hpath hacyclic htop hbottom).mpr hfull _)

/-- Choosing a focus preserves MONO when every strict descendant has actual
degree four and lies outside the original `X`. These are established by the
priority and lowest-choice tests in Definition 11.13. -/
theorem ToyPlusStateInvariant.choose {M : RawIncidence}
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {U X : Finset M.Atom} {st : UpState M} {n : M.Atom}
    (h : M.ToyPlusStateInvariant U X st) (hf : st.focus = ∅)
    (hstrict : ∀ a ∈ M.descendantsIn (st.remaining ∩ U) n, a ≠ n →
      M.degreeIn st.remaining a = 4 ∧ a ∉ X) :
    M.ToyPlusStateInvariant U X
      ⟨st.remaining, M.descendantsIn (st.remaining ∩ U) n, {n}⟩ := by
  refine ⟨M.descendantsIn_subset _ _, Or.inr ⟨n, rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨ha, hne⟩ := Finset.mem_sdiff.mp ha
    exact (hstrict a ha (by simpa using hne)).2
  · intro p hp _ _
    obtain ⟨hp, hne⟩ := Finset.mem_sdiff.mp hp
    exact M.toy_port_ne_fixed_of_degree_four htop hbottom
      (hstrict _ hp (by simpa using hne)).1 rfl
  · exact (h.noTop_of_focus_empty hf).mono Finset.sdiff_subset

/-- The source's lowest candidate test makes every strict focused descendant
an actual degree-four atom outside the original fixed `X`. -/
theorem toyPlus_candidate_strict (M : RawIncidence)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {U X : Finset M.Atom} {st : UpState M}
    (h : M.ToyPlusStateInvariant U X st) (hf : st.focus = ∅)
    (h2 : ∀ a ∈ st.remaining ∩ U, M.degreeIn st.remaining a ≠ 2)
    {n : M.Atom} (hlow : M.IsLowestIn (M.toyMainCandidates st.remaining U X) n) :
    ∀ a ∈ M.descendantsIn (st.remaining ∩ U) n, a ≠ n →
      M.degreeIn st.remaining a = 4 ∧ a ∉ X := by
  intro a ha hne
  have haSU := M.descendantsIn_subset _ _ ha
  have h3 := M.toyMainCandidates_no_three_below hlow ha hne
  have hx := M.toyMainCandidates_no_X_below hlow ha hne
  have htwo := M.toy_two_le_degree_noTop_at hC htop (h.noTop_of_focus_empty hf) haSU
  have hfour := M.degreeIn_add_card_fixedPortsIn htop hbottom st.remaining a
  have hnotTwo := h2 a haSU
  exact ⟨by omega, hx⟩

/-- With an empty candidate set the same fact holds for every upper atom. -/
theorem toyPlus_emptyCandidates_strict (M : RawIncidence)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {U X : Finset M.Atom} {st : UpState M}
    (h : M.ToyPlusStateInvariant U X st) (hf : st.focus = ∅)
    (h2 : ∀ a ∈ st.remaining ∩ U, M.degreeIn st.remaining a ≠ 2)
    (hempty : M.toyMainCandidates st.remaining U X = ∅) (n : M.Atom) :
    ∀ a ∈ M.descendantsIn (st.remaining ∩ U) n, a ≠ n →
      M.degreeIn st.remaining a = 4 ∧ a ∉ X := by
  intro a ha _
  have haSU := M.descendantsIn_subset _ _ ha
  have hnot : ¬ (a ∈ X ∨ M.degreeIn st.remaining a = 3) := by
    intro hmem
    have hmem' : a ∈ M.toyMainCandidates st.remaining U X :=
      Finset.mem_filter.mpr ⟨haSU, hmem⟩
    rw [hempty] at hmem'
    exact Finset.notMem_empty _ hmem'
  have htwo := M.toy_two_le_degree_noTop_at hC htop (h.noTop_of_focus_empty hf) haSU
  have hfour := M.degreeIn_add_card_fixedPortsIn htop hbottom st.remaining a
  have hnotTwo := h2 a haSU
  exact ⟨by have := fun h3 => hnot (Or.inr h3); omega, fun hx => hnot (Or.inl hx)⟩

/-- Cutting a highest focused atom, together with any lower atoms, preserves
MONO. The original-X exclusion protects every strict focused atom from all
lower cuts, including the interleaved greedy macros. -/
theorem ToyPlusStateInvariant.cut {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (hC : M.IsCMolecule)
    (orientation : M.BondOrientationWellFormed) {U D X : Finset M.Atom}
    (hX : X = M.toyX orientation U D)
    (hreverse : ∀ d ∈ D, ∀ u ∈ U, ¬ M.Parent d u)
    {st : UpState M} (h : M.ToyPlusStateInvariant U X st) {A : Finset M.Atom}
    (hcut : ∀ a ∈ A, a ∈ D ∨ M.IsHighestIn st.focus a) :
    M.ToyPlusStateInvariant U X
      ⟨st.remaining \ A, st.focus \ A, st.anchor⟩ := by
  have hinter : (st.remaining \ A) ∩ U = (st.remaining ∩ U) \ A := by
    ext a
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hfsub : st.focus \ A ⊆ (st.remaining \ A) ∩ U := by
    rw [hinter]
    intro q hq
    exact Finset.mem_sdiff.mpr ⟨h.focus_subset (Finset.mem_sdiff.mp hq).1,
      (Finset.mem_sdiff.mp hq).2⟩
  refine ⟨hfsub, ?_, ?_, ?_, ?_⟩
  · rcases h.anchor_spec with ⟨ha, hf⟩ | ⟨n, ha, hf⟩
    · exact Or.inl ⟨ha, by simp [hf]⟩
    · exact Or.inr ⟨n, ha, by simp only [hf, hinter, descendantsIn_sdiff]⟩
  · intro n hn
    exact h.outside_X n (Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hn).1).1, (Finset.mem_sdiff.mp hn).2⟩)
  · intro p hp hc hside hfixed
    obtain ⟨⟨hpfocus, hpA⟩, hpanchor⟩ := Finset.mem_sdiff.mp hp |>.imp_left Finset.mem_sdiff.mp
    have hpold := Finset.mem_sdiff.mpr ⟨hpfocus, hpanchor⟩
    have hpS := (Finset.mem_inter.mp (h.focus_subset hpfocus)).1
    obtain ⟨b, hbS, hbnew, hbparent, _⟩ :=
      M.exists_cut_ovChild_of_newlyFixed_bottom hpath Finset.sdiff_subset hc hside
        (Finset.mem_sdiff.mpr ⟨hpS, hpA⟩) (h.noBottom p hpold hc hside) hfixed
    have hbA : b ∈ A := by
      by_contra hn
      exact hbnew (Finset.mem_sdiff.mpr ⟨hbS, hn⟩)
    have hparent := ((M.toy_ovParentIn_iff hpath hacyclic hC).mp hbparent).2.2
    rcases hcut b hbA with hbD | hbhigh
    · have hpnotX : M.portAtom p ∉ M.toyX orientation U D := by
        rw [← hX]
        exact h.outside_X _ hpold
      exact M.toy_no_lower_neighbor_of_not_mem_X orientation hreverse
        (Finset.mem_inter.mp (h.focus_subset hpfocus)).2 hbD hpnotX (Or.inl hparent)
    · exact hbhigh.2 _ hpfocus (M.precedes_of_parent hparent)
  · intro p hp hc hside hfixed
    obtain ⟨hpSU, hpnot⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨⟨hpS, hpA⟩, hpU⟩ := Finset.mem_inter.mp hpSU |>.imp_left Finset.mem_sdiff.mp
    have hpnotOld : M.portAtom p ∉ st.focus \ st.anchor := by
      intro hpOld
      exact hpnot (Finset.mem_sdiff.mpr
        ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hpOld).1, hpA⟩,
          (Finset.mem_sdiff.mp hpOld).2⟩)
    have hold := h.noTop p (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hpS, hpU⟩, hpnotOld⟩) hc hside
    obtain ⟨b, hbS, hbnew, hbparent, _⟩ :=
      M.exists_cut_ovParent_of_newlyFixed_top hpath Finset.sdiff_subset hc hside
        (Finset.mem_sdiff.mpr ⟨hpS, hpA⟩) hold hfixed
    have hbA : b ∈ A := by
      by_contra hn
      exact hbnew (Finset.mem_sdiff.mpr ⟨hbS, hn⟩)
    have hparent := ((M.toy_ovParentIn_iff hpath hacyclic hC).mp hbparent).2.2
    rcases hcut b hbA with hbD | hbhigh
    · exact hreverse b hbD (M.portAtom p) hpU hparent
    · rcases h.anchor_spec with ⟨_, hf⟩ | ⟨n, ha, hf⟩
      · exact Finset.notMem_empty b (hf ▸ hbhigh.1)
      · have hbdesc : b ∈ M.descendantsIn (st.remaining ∩ U) n := hf ▸ hbhigh.1
        obtain ⟨hpdesc, hpne⟩ := M.mem_descendantsIn_of_precedes hacyclic hbdesc
          (M.precedes_of_parent hparent) (Finset.mem_inter.mpr ⟨hpS, hpU⟩)
        exact hpnotOld (Finset.mem_sdiff.mpr ⟨hf ▸ hpdesc, by simpa [ha] using hpne⟩)

end Boltzmann.Molecule.RawIncidence
