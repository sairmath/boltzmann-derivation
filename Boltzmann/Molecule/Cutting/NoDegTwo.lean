module

public import Boltzmann.Molecule.Cutting.Identity121
public import Boltzmann.Molecule.Cutting.OvAdjacentIn

/-!
# Proposition 12.2(3): no `{33A}` molecule forces no `{2}` molecule

Locked source: arXiv:2408.07818v3, proof of Proposition 12.2(3), printed page
128:

> "We claim that if `#{33A} = 0`, then necessarily also `#{2} = 0`.  Assume the
> contrary, consider the first atom `m` that has deg 2 when it is cut, and
> consider the cutting operation that turns `m` into deg 2, which must be
> cutting a single atom `p` (otherwise `p` would belong to a `{33A}` molecule).
> Note that `m` must have deg 3 at the time `p` is cut (because cutting `p` only
> generates one fixed end at `m`, see Proposition 10.4 (2)), and `p` also has
> deg 3 or 4 when it is cut (it cannot have deg 2 because `m` is the first).  If
> `p` has deg 4 when it is cut (so `{p}` is cut as a `{4}` molecule), then by the
> proof in (2) we know that all atoms must have deg 4 initially, and `p` must be
> the first atom cut; but that would imply that `m` has deg 4 at the time `p` is
> cut, contradiction.
>   We now know that `{p}` is cut as a `{3}` molecule, and both `p` and `m` have
> deg 3 at the time `p` is cut.  As `p` must be an ov-parent or ov-child of `m`
> at this time (because cutting `p` creates a fixed end at `m`), by Definition
> 12.1 (3), we know that we should have cut `p` together with another atom
> instead of cutting it alone as a `{3}` molecule, contradiction."

The argument is recast here as an invariant: as long as no pair is cut, every
surviving atom keeps degree at least 3, because a single cut that produced a
degree-2 atom would have been an illegal step of Definition 12.1(3).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-- Only surviving atoms are cut. -/
theorem mem_remaining_of_mem_cut (M : RawIncidence) {st : UpState M}
    {A : Finset M.Atom} {st' : UpState M} (hstep : M.UpStep st A st')
    (hinv : M.UpInvariant st) {a : M.Atom} (ha : a ∈ A) :
    a ∈ st.remaining := by
  classical
  cases hstep with
  | @degTwo n _ hn _ =>
      rw [Finset.mem_singleton] at ha; exact ha ▸ hn
  | chooseDegThree _ _ _ => exact absurd ha (Finset.notMem_empty a)
  | chooseAny _ _ _ _ => exact absurd ha (Finset.notMem_empty a)
  | @cutSingle m hhigh _ =>
      rw [Finset.mem_singleton] at ha
      exact ha ▸ hinv.focus_subset hhigh.1
  | @cutPair m k hhigh _ hk _ _ _ =>
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · exact hinv.focus_subset hhigh.1
      · rw [Finset.mem_singleton] at ha'; exact ha' ▸ hk

/-- Every surviving atom has degree at least 3. -/
def AllDegreeAtLeastThree (M : RawIncidence) (S : Finset M.Atom) : Prop :=
  ∀ a ∈ S, 3 ≤ M.degreeIn S a

/-- **The heart of Proposition 12.2(3).**  A legal step that cuts at most one
atom keeps every surviving degree at least 3: a step creating a degree-2 atom
would have had a degree-3 ov-neighbour of degree 3, so Definition 12.1(3) would
have cut a pair instead. -/
theorem allDegreeAtLeastThree_of_upStep (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    {st : UpState M} {A : Finset M.Atom} {st' : UpState M}
    (hstep : M.UpStep st A st') (hinv : M.UpInvariant st)
    (hall : M.AllDegreeAtLeastThree st.remaining) (hcard : A.card ≤ 1) :
    M.AllDegreeAtLeastThree st'.remaining := by
  classical
  cases hstep with
  | @degTwo n hfocus hn hdeg =>
      exact absurd (hall n hn) (by omega)
  | chooseDegThree _ _ _ => exact hall
  | chooseAny _ _ _ _ => exact hall
  | @cutSingle m hhigh hpair =>
      intro a ha
      show 3 ≤ M.degreeIn (st.remaining.erase m) a
      obtain ⟨hane, harem⟩ := Finset.mem_erase.mp ha
      have hm : m ∈ st.remaining := hinv.focus_subset hhigh.1
      have hbounds := M.degreeIn_erase_bounds hpath hacyclic hreg h104
        (S := st.remaining) (b := m) hane ha
      have hbase := hall a harem
      by_contra hlt
      have hdeg2 : M.degreeIn (st.remaining.erase m) a = 2 := by omega
      have hdeg3 : M.degreeIn st.remaining a = 3 := by omega
      -- the cut created a fixed end at `a`, so `a` and `m` share a segment
      have hlaw := M.degreeIn_add_card_newlyFixedPortsAt hpath hreg
        (Finset.erase_subset m st.remaining) ha
      have hne : (M.newlyFixedPortsAt st.remaining (st.remaining.erase m) a)
          ≠ ∅ := by
        intro hEq
        rw [hEq] at hlaw
        simp only [Finset.card_empty] at hlaw
        omega
      obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      obtain ⟨hintact, _, hmmem⟩ :=
        M.mem_segmentAtoms_of_mem_newlyFixedPortsAt_erase hr
      have hratom : M.portAtom r = a := ((M.mem_newlyFixedPortsAt _ _ _ _).mp hr).1
      have hamem : a ∈ M.segmentAtoms (M.portEdge r) := by
        rw [← hratom]; exact M.portAtom_mem_segmentAtoms r
      have hov := M.ovParentIn_or_of_common_segment hpath hintact hamem hmmem
        hane
      have hneighbour : M.HasDegThreeOvNeighbour st.remaining m :=
        ⟨a, harem, hane, hdeg3, hov⟩
      -- so the step was legal only if `m` does not have degree 3
      have hmdeg : M.degreeIn st.remaining m ≠ 3 := fun h => hpair ⟨h, hneighbour⟩
      have hmsum := M.degreeIn_add_card_fixedPortsIn htop hbottom st.remaining m
      have hmlow := hall m hm
      have hmfour : M.degreeIn st.remaining m = 4 := by omega
      -- a degree-4 cut forces every surviving atom to have degree 4
      obtain ⟨n, hanchor, hfocus⟩ : ∃ n : M.Atom, st.anchor = {n} ∧
          st.focus = M.descendantsIn st.remaining n := by
        rcases hinv.anchor_spec with ⟨_, hfe⟩ | h
        · exact absurd (hfe ▸ hhigh.1) (Finset.notMem_empty m)
        · exact h
      by_cases hnrem : n ∈ st.remaining
      · have hmn : m = n := M.eq_anchor_of_isHighestIn hinv hanchor hnrem hhigh
        rcases hinv.anchor_degree n hanchor hnrem with h3 | hne3
        · rw [hmn] at hmfour; omega
        · exact (hne3 a harem).2 hdeg3
      · have hle := M.degreeIn_le_three_of_ne_anchor hpath htop hbottom
          (hfocus ▸ hhigh)
          (fun hEq => hnrem (by rw [← hEq]; exact hm))
        omega
  | @cutPair m k hhigh _ _ hkm _ _ =>
      exfalso
      rw [Finset.card_pair (Ne.symm hkm)] at hcard
      omega

/-! ## Proposition 12.2(3), first claim -/

/-- **Proposition 12.2(3), first claim.**  An execution of UP that produces no
`{33}` molecule produces no `{2}` molecule either, provided it starts from a
state whose atoms all have degree at least 3. -/
theorem countTwo_eq_zero_of_countPair_eq_zero (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    {st fin : UpState M} {t f p : ℕ} (hrun : M.CountedRun st fin t f p) :
    M.UpInvariant st → M.AllDegreeAtLeastThree st.remaining → p = 0 →
      t = 0 := by
  classical
  induction hrun with
  | nil _ => intro _ _ _; rfl
  | @bookkeeping st st' fin A t f p hstep hA _ ih =>
      intro hinv hall hp
      refine ih (hstep.upInvariant hinv) ?_ hp
      exact M.allDegreeAtLeastThree_of_upStep hpath hacyclic hreg htop hbottom
        h104 hstep hinv hall (by rw [hA]; simp)
  | @cutTwo st st' fin A t f p n hstep hA hdeg _ _ =>
      intro hinv hall _
      exfalso
      have hn : n ∈ st.remaining :=
        M.mem_remaining_of_mem_cut hstep hinv (by rw [hA]; simp)
      have := hall n hn
      omega
  | @cutThree st st' fin A t f p n hstep hA _ _ ih =>
      intro hinv hall hp
      refine ih (hstep.upInvariant hinv) ?_ hp
      exact M.allDegreeAtLeastThree_of_upStep hpath hacyclic hreg htop hbottom
        h104 hstep hinv hall (by rw [hA]; simp)
  | @cutFour st st' fin A t f p n hstep hA _ _ ih =>
      intro hinv hall hp
      refine ih (hstep.upInvariant hinv) ?_ hp
      exact M.allDegreeAtLeastThree_of_upStep hpath hacyclic hreg htop hbottom
        h104 hstep hinv hall (by rw [hA]; simp)
  | @cutPair st st' fin A t f p m k _ _ _ _ _ =>
      intro _ _ hp
      exact absurd hp (by omega)


/-! ## Every execution of UP can be counted -/

/-- A legal step cuts nothing, one atom, or two distinct atoms. -/
theorem upStep_cut_shape (M : RawIncidence) {st : UpState M}
    {A : Finset M.Atom} {st' : UpState M} (hstep : M.UpStep st A st') :
    A = ∅ ∨ (∃ n : M.Atom, A = {n}) ∨
      (∃ m k : M.Atom, A = {m, k} ∧ m ≠ k) := by
  cases hstep with
  | @degTwo n _ _ _ => exact Or.inr (Or.inl ⟨n, rfl⟩)
  | chooseDegThree _ _ _ => exact Or.inl rfl
  | chooseAny _ _ _ _ => exact Or.inl rfl
  | @cutSingle m _ _ => exact Or.inr (Or.inl ⟨m, rfl⟩)
  | @cutPair m k _ _ _ hkm _ _ =>
      exact Or.inr (Or.inr ⟨m, k, rfl, Ne.symm hkm⟩)

/-- **A counted execution exists.**  UP has a legal execution that cuts the
whole molecule, and every piece it cuts is recorded with its elementary type,
because (MONO) forces every cut atom to have degree 2, 3 or 4. -/
theorem exists_countedRun (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (st : UpState M) (hinv : M.UpInvariant st) (hmono : M.MonoProperty st) :
    ∃ (fin : UpState M) (t f p : ℕ),
      M.CountedRun st fin t f p ∧ fin.remaining = ∅ := by
  classical
  generalize hmeasure : M.upMeasure st = fuel
  induction fuel using Nat.strong_induction_on generalizing st with
  | _ fuel ih =>
      by_cases hempty : st.remaining = ∅
      · exact ⟨st, 0, 0, 0, CountedRun.nil st, hempty⟩
      · obtain ⟨A, st', hstep⟩ := M.exists_upStep hacyclic st
          (Finset.nonempty_iff_ne_empty.mpr hempty)
        have hlt : M.upMeasure st' < fuel := by
          rw [← hmeasure]; exact hstep.upMeasure_lt hinv.focus_subset
        obtain ⟨fin, t, f, p, hrun, hfin⟩ :=
          ih (M.upMeasure st') hlt st' (hstep.upInvariant hinv)
            (M.monoProperty_step hpath hacyclic hreg htop hbottom hstep hinv
              hmono) rfl
        rcases M.upStep_cut_shape hstep with hA | ⟨n, hA⟩ | ⟨m, k, hA, hmk⟩
        · exact ⟨fin, t, f, p, CountedRun.bookkeeping hstep hA hrun, hfin⟩
        · have hn : n ∈ st.remaining :=
            M.mem_remaining_of_mem_cut hstep hinv (by rw [hA]; simp)
          have hlow := M.two_le_degreeIn_of_monoProperty hpath hacyclic hreg
            htop hbottom hmono hn
          have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom
            st.remaining n
          rcases Nat.lt_or_ge (M.degreeIn st.remaining n) 3 with h3 | h3
          · have hdeg : M.degreeIn st.remaining n = 2 := by omega
            exact ⟨fin, t + 1, f, p, CountedRun.cutTwo hstep hA hdeg hrun, hfin⟩
          · rcases Nat.lt_or_ge (M.degreeIn st.remaining n) 4 with h4 | h4
            · have hdeg : M.degreeIn st.remaining n = 3 := by omega
              exact ⟨fin, t, f, p, CountedRun.cutThree hstep hA hdeg hrun, hfin⟩
            · have hdeg : M.degreeIn st.remaining n = 4 := by omega
              exact ⟨fin, t, f + 1, p,
                CountedRun.cutFour hstep hA hdeg hrun, hfin⟩
        · exact ⟨fin, t, f, p + 1,
            CountedRun.cutPair hstep hA hmk hrun, hfin⟩


end RawIncidence

end Boltzmann.Molecule
