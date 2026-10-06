module

public import Boltzmann.Molecule.Cutting.UpSigma

/-!
# Proposition 12.2(2) on a disconnected molecule

Locked source: arXiv:2408.07818v3, Proposition 12.2(2) and its use in the
proof of Proposition 12.3, printed pages 127–130:

> "We may assume `M` is connected (otherwise consider each component of
> `M`)."  ...  "By Proposition 12.2 (2) we have `#{4} ≤ #comp`, where `#comp`
> is the number of components of `M`."

`FourCount` proves `#{4} ≤ 1` for an ov-connected molecule.  Here the same
argument is run on a molecule with several ov-components: a `{4}` molecule
can only be cut when every surviving atom still has degree 4, so the
surviving set is then a union of untouched components; the component of the
atom being cut is never untouched again.  Hence each component yields at most
one `{4}` molecule.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

attribute [local instance] Classical.propDecidable

/-- The ov-components of the molecule that lie entirely inside a surviving
set: the components not yet touched by any cut. -/
noncomputable def untouchedComponents (M : RawIncidence) (S : Finset M.Atom) :
    Finset (Finset M.Atom) := by
  classical
  exact (M.ovComponents Finset.univ).filter fun W => W ⊆ S

theorem untouchedComponents_mono (M : RawIncidence) {S T : Finset M.Atom} (h : T ⊆ S) :
    M.untouchedComponents T ⊆ M.untouchedComponents S := by
  classical
  intro W hW
  rw [untouchedComponents, Finset.mem_filter] at hW ⊢
  exact ⟨hW.1, hW.2.trans h⟩

/-- When every surviving atom has degree 4, the ov-component of any surviving
atom survives entirely: a cut atom next to a survivor would have left a fixed
end. -/
theorem ovComponentOf_subset_of_allDegreeFour (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {S : Finset M.Atom}
    (hall : M.AllDegreeFour S) {a : M.Atom} (ha : a ∈ S) :
    M.ovComponentOf Finset.univ a ⊆ S := by
  intro b hb
  by_contra hbS
  have hconn := ((M.mem_ovComponentOf Finset.univ a b).mp hb).2
  obtain ⟨x, hx, y, hy, hadj⟩ := M.exists_boundary_of_ovConnected hconn ha hbS
  obtain ⟨r, hratom, hymem⟩ := M.exists_port_mem_segmentAtoms_of_ovAdjacent hadj
  have hle := M.degreeIn_le_three_of_broken hpath htop hbottom hratom
    (fun hint => hy (hint hymem))
  have := hall x hx
  omega

/-- A `{4}` molecule is cut only out of a state in which every surviving atom
has degree 4. -/
theorem allDegreeFour_of_pieceIsFour (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {st : UpState M} {A : Finset M.Atom}
    {st' : UpState M} (hstep : M.UpStep st A st') (hinv : M.UpInvariant st)
    (hmono : M.MonoProperty st) (hfour : M.PieceIsFour st.remaining A) :
    M.AllDegreeFour st.remaining := by
  classical
  obtain ⟨x, hAx, hdegx⟩ := hfour
  have hdeg : M.degreeIn st.remaining x = 4 := by
    rw [← hdegx, M.pieceDegree_eq_degreeIn hpath hreg (by rw [hAx]; simp)]
  cases hstep with
  | @degTwo n _ hn hdeg2 =>
      exfalso
      have : x = n := by
        have := hAx; rw [Finset.singleton_inj] at this; exact this.symm
      subst this
      omega
  | chooseDegThree _ _ _ => exact absurd hAx.symm (Finset.singleton_ne_empty x)
  | chooseAny _ _ _ _ => exact absurd hAx.symm (Finset.singleton_ne_empty x)
  | @cutSingle m hhigh _ =>
      have hxm : x = m := by
        have := hAx; rw [Finset.singleton_inj] at this; exact this.symm
      subst hxm
      obtain ⟨n, hanchor, hfocus⟩ : ∃ n : M.Atom, st.anchor = {n} ∧
          st.focus = M.descendantsIn st.remaining n := by
        rcases hinv.anchor_spec with ⟨_, hfe⟩ | h
        · exact absurd (hfe ▸ hhigh.1) (Finset.notMem_empty x)
        · exact h
      by_cases hn : n ∈ st.remaining
      · have hxn : x = n := M.eq_anchor_of_isHighestIn hinv hanchor hn hhigh
        subst hxn
        rcases hinv.anchor_degree x hanchor hn with h3 | hallne
        · exfalso; omega
        · intro a' ha'
          have h2 := M.two_le_degreeIn_of_monoProperty hpath hacyclic hreg htop hbottom
            hmono ha'
          have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom st.remaining a'
          have := hallne a' ha'
          omega
      · exfalso
        have hle := M.degreeIn_le_three_of_ne_anchor hpath htop hbottom
          (hfocus ▸ hhigh) (fun hEq => hn (by rw [← hEq]; exact hinv.focus_subset hhigh.1))
        omega
  | @cutPair m k _ _ _ hkm _ _ =>
      exfalso
      have hcard : ({m, k} : Finset M.Atom).card = 2 := Finset.card_pair (Ne.symm hkm)
      rw [hAx] at hcard
      simp at hcard

/-- A `{4}` cut removes its component from the untouched components. -/
theorem untouchedComponents_ssubset_of_pieceIsFour (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {st : UpState M} {A : Finset M.Atom} {st' : UpState M}
    (hstep : M.UpStep st A st') (hinv : M.UpInvariant st) (hmono : M.MonoProperty st)
    (hfour : M.PieceIsFour st.remaining A) :
    (M.untouchedComponents st'.remaining).card + 1 ≤
      (M.untouchedComponents st.remaining).card := by
  classical
  have hall := M.allDegreeFour_of_pieceIsFour hpath hacyclic hreg htop hbottom hstep hinv
    hmono hfour
  obtain ⟨x, hAx, _⟩ := hfour
  have hx : x ∈ st.remaining := hstep.cut_subset hinv (by rw [hAx]; simp)
  have hxnot : x ∉ st'.remaining := hstep.notMem_remaining_of_mem_cut (by rw [hAx]; simp)
  have hsub := hstep.remaining_subset
  let W := M.ovComponentOf Finset.univ x
  have hW : W ∈ M.untouchedComponents st.remaining := by
    rw [untouchedComponents, Finset.mem_filter]
    exact ⟨(M.mem_ovComponents _ _).mpr ⟨x, Finset.mem_univ x, rfl⟩,
      M.ovComponentOf_subset_of_allDegreeFour hpath htop hbottom hall hx⟩
  have hWnot : W ∉ M.untouchedComponents st'.remaining := by
    rw [untouchedComponents, Finset.mem_filter]
    rintro ⟨_, hWsub⟩
    exact hxnot (hWsub ((M.mem_ovComponentOf _ _ _).mpr ⟨Finset.mem_univ x,
      M.ovConnected_refl x⟩))
  have hsubset : M.untouchedComponents st'.remaining ⊆
      (M.untouchedComponents st.remaining).erase W := by
    intro V hV
    exact Finset.mem_erase.mpr ⟨fun h => hWnot (h ▸ hV), M.untouchedComponents_mono hsub hV⟩
  have h1 := Finset.card_le_card hsubset
  have h2 := Finset.card_erase_add_one hW
  omega

/-- **Proposition 12.2(2) on a disconnected molecule.**  An execution of UP
starting from a state produces at most as many `{4}` molecules as there are
untouched ov-components of that state. -/
theorem upTrace_count_le_untouchedComponents (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {st fin : UpState M} {c : ℕ} (htrace : M.UpTrace st fin c) (hinv : M.UpInvariant st)
    (hmono : M.MonoProperty st) :
    c ≤ (M.untouchedComponents st.remaining).card := by
  induction htrace with
  | nil => exact Nat.zero_le _
  | @consFour st st' fin A c hstep hfour _ ih =>
      have h := M.untouchedComponents_ssubset_of_pieceIsFour hpath hacyclic hreg htop hbottom
        hstep hinv hmono hfour
      have ih' := ih (hstep.upInvariant hinv)
        (M.monoProperty_step hpath hacyclic hreg htop hbottom hstep hinv hmono)
      omega
  | @consOther st st' fin A c hstep _ _ ih =>
      have ih' := ih (hstep.upInvariant hinv)
        (M.monoProperty_step hpath hacyclic hreg htop hbottom hstep hinv hmono)
      exact ih'.trans (Finset.card_le_card
        (M.untouchedComponents_mono hstep.remaining_subset))

/-- The number of ov-components of the molecule, `#comp`. -/
noncomputable def ovComponentCount (M : RawIncidence) : ℕ :=
  (M.ovComponents Finset.univ).card

theorem untouchedComponents_univ (M : RawIncidence) :
    M.untouchedComponents Finset.univ = M.ovComponents Finset.univ := by
  classical
  unfold untouchedComponents
  exact Finset.filter_true_of_mem fun _ _ => Finset.subset_univ _

/-- **`#{4} ≤ #comp`.**  A complete execution of UP on the whole molecule
produces at most one `{4}` molecule per ov-component. -/
theorem toyUp_count_four_le_ovComponentCount (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (hnoTop : M.NoCTopFixedEnd) {fin : UpState M}
    {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun M.initialUpState steps fin) :
    M.toyUpCount M.PieceIsFour steps ≤ M.ovComponentCount := by
  have h := M.upTrace_count_le_untouchedComponents hpath hacyclic hreg htop hbottom
    hrun.upTrace (M.toyUp_initial_invariant) (M.monoProperty_initialUpState hnoTop)
  change _ ≤ (M.untouchedComponents Finset.univ).card at h
  rwa [M.untouchedComponents_univ] at h

end Boltzmann.Molecule.RawIncidence
