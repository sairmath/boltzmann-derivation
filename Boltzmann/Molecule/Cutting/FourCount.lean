module

public import Boltzmann.Molecule.Cutting.Prop122

/-!
# Proposition 12.2(2): at most one `{4}` molecule

Locked source: arXiv:2408.07818v3, Proposition 12.2(2) and its proof, printed
pages 127-128:

> "(2) We have `#{4} ≤ 1`, and `#{4} = 1` if and only if `M` is full."

> "If `M` has only deg 4 atoms, then the first cutting in `M` must create a
> `{4}` molecule; at any time thereafter, `M` will contain at least one
> non-deg-4 atom (cf. Remark 10.6), and by Definition 12.1 (2)-(3), any
> subsequent cutting will not create any `{4}` molecule (the `n` chosen in
> Definition 12.1 (2) must have deg 3; also any `m ∈ Sn\{n}` will have deg at
> most 3 when it is cut in Definition 12.1 (3), because `m` has an ov-parent in
> `Sn` that has already been cut before)."

Proposition 12.2 reads "We may assume `M` is connected (otherwise consider each
component of `M`)", and connectedness is exactly what makes the cited step
work: on a connected molecule a proper nonempty surviving set always meets a
destroyed maximal ov-segment, so it always contains an atom of degree at most 3.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## Degree in the initial state is the degree of Definition 8.1(2) -/

/-- In the initial state every port carries its own edge, so the state degree is
the degree of Definition 8.1(2). -/
theorem degreeIn_univ_eq_degree (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (a : M.Atom) :
    M.degreeIn Finset.univ a = M.degree a := by
  classical
  have himage :
      (M.nonFixedPortsIn Finset.univ a).image M.portEdge =
        M.nonFixedEdgesAtAtom a := by
    ext e
    rw [Finset.mem_image, M.mem_nonFixedEdgesAtAtom]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [mem_nonFixedPortsIn] at hp
      refine ⟨(M.mem_edgesAtAtom a _).mpr ⟨p, hp.1, rfl⟩, ?_⟩
      rw [M.portForm_univ p] at hp
      exact hp.2
    · rintro ⟨hmem, hne⟩
      obtain ⟨p, hpatom, hpedge⟩ := (M.mem_edgesAtAtom a e).mp hmem
      exact ⟨p, (M.mem_nonFixedPortsIn Finset.univ a p).mpr ⟨hpatom, by
        rw [M.portForm_univ p, hpedge]; exact hne⟩, hpedge⟩
  have hinj : Set.InjOn M.portEdge (M.nonFixedPortsIn Finset.univ a) := by
    intro x hx y hy hEq
    have hx' : M.portAtom x = a :=
      ((M.mem_nonFixedPortsIn Finset.univ a x).mp (by simpa using hx)).1
    have hy' : M.portAtom y = a :=
      ((M.mem_nonFixedPortsIn Finset.univ a y).mp (by simpa using hy)).1
    exact M.portEdge_injOn_portsAtAtom hpath hacyclic a (by simp [hx'])
      (by simp [hy']) hEq
  unfold degreeIn degree
  rw [← himage, Finset.card_image_of_injOn hinj]

/-! ## Connectedness forces a low-degree atom in every proper state -/

/-- Ov-adjacent atoms share a maximal ov-segment. -/
theorem exists_port_mem_segmentAtoms_of_ovAdjacent (M : RawIncidence)
    {x y : M.Atom} (h : M.OvAdjacent x y) :
    ∃ r : M.Port, M.portAtom r = x ∧ y ∈ M.segmentAtoms (M.portEdge r) := by
  classical
  rcases h with ⟨upper, lower, hup, hlow, hchain⟩ | ⟨upper, lower, hup, hlow,
      hchain⟩
  · obtain ⟨r, hratom, _, hredge⟩ := M.exists_port_of_edgeAtAtomOnSide hup
    obtain ⟨q, hqatom, _, hqedge⟩ := M.exists_port_of_edgeAtAtomOnSide hlow
    refine ⟨r, hratom, (M.mem_segmentAtoms _ _).mpr ⟨q, hqatom, ?_⟩⟩
    rw [hredge, hqedge]
    exact M.sameMaximalOvSegment_symm
      (Relation.ReflTransGen.mono (fun _ _ hstep => Or.inl hstep) _ _ hchain)
  · obtain ⟨r, hratom, _, hredge⟩ := M.exists_port_of_edgeAtAtomOnSide hlow
    obtain ⟨q, hqatom, _, hqedge⟩ := M.exists_port_of_edgeAtAtomOnSide hup
    refine ⟨r, hratom, (M.mem_segmentAtoms _ _).mpr ⟨q, hqatom, ?_⟩⟩
    rw [hredge, hqedge]
    exact Relation.ReflTransGen.mono (fun _ _ hstep => Or.inl hstep) _ _ hchain

/-- A chain of ov-adjacency steps leaving a set crosses its boundary. -/
theorem exists_boundary_of_ovConnected (M : RawIncidence) {S : Finset M.Atom}
    {a b : M.Atom} (h : M.OvConnected a b) (ha : a ∈ S) :
    b ∉ S → ∃ x ∈ S, ∃ y : M.Atom, y ∉ S ∧ M.OvAdjacent x y := by
  induction h with
  | refl => intro hb; exact absurd ha hb
  | @tail c d _ hstep ih =>
      intro hd
      by_cases hc : c ∈ S
      · exact ⟨c, hc, d, hd, hstep⟩
      · exact ih hc

/-- **The input to Proposition 12.2(2).**  On an ov-connected molecule every
proper nonempty surviving set contains an atom of degree at most 3. -/
theorem exists_degreeIn_le_three_of_ne_univ (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    (hconn : M.IsOvConnected Finset.univ) {S : Finset M.Atom}
    (hne : S.Nonempty) (hproper : S ≠ Finset.univ) :
    ∃ a ∈ S, M.degreeIn S a ≤ 3 := by
  classical
  obtain ⟨a, ha⟩ := hne
  obtain ⟨b, hb⟩ : ∃ b : M.Atom, b ∉ S := by
    by_contra hcon
    exact hproper (Finset.eq_univ_iff_forall.mpr (by
      intro x
      by_contra hx
      exact hcon ⟨x, hx⟩))
  obtain ⟨x, hx, y, hy, hadj⟩ :=
    M.exists_boundary_of_ovConnected
      (hconn a (Finset.mem_univ a) b (Finset.mem_univ b)) ha hb
  obtain ⟨r, hratom, hymem⟩ := M.exists_port_mem_segmentAtoms_of_ovAdjacent hadj
  exact ⟨x, hx, M.degreeIn_le_three_of_broken hpath htop hbottom hratom
    (fun hint => hy (hint hymem))⟩

/-- A state in which every surviving atom still has degree 4. -/
def AllDegreeFour (M : RawIncidence) (S : Finset M.Atom) : Prop :=
  ∀ a ∈ S, M.degreeIn S a = 4

/-- On an ov-connected molecule only the initial state has all degrees 4. -/
theorem eq_univ_of_allDegreeFour (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    (hconn : M.IsOvConnected Finset.univ) {S : Finset M.Atom}
    (hne : S.Nonempty) (hall : M.AllDegreeFour S) : S = Finset.univ := by
  by_contra hproper
  obtain ⟨a, ha, hle⟩ := M.exists_degreeIn_le_three_of_ne_univ hpath htop
    hbottom hconn hne hproper
  rw [hall a ha] at hle
  omega

/-! ## Legal steps remove exactly the atoms they cut -/

theorem UpStep.remaining_subset {st : UpState M} {A : Finset M.Atom}
    {st' : UpState M} (hstep : M.UpStep st A st') :
    st'.remaining ⊆ st.remaining := by
  cases hstep with
  | degTwo _ _ _ => exact Finset.erase_subset _ _
  | chooseDegThree _ _ _ => exact fun x hx => hx
  | chooseAny _ _ _ _ => exact fun x hx => hx
  | cutSingle _ _ => exact Finset.erase_subset _ _
  | cutPair _ _ _ _ _ _ => exact Finset.sdiff_subset

theorem UpStep.notMem_remaining_of_mem_cut {st : UpState M} {A : Finset M.Atom}
    {st' : UpState M} (hstep : M.UpStep st A st') {a : M.Atom} (ha : a ∈ A) :
    a ∉ st'.remaining := by
  classical
  cases hstep with
  | @degTwo n _ _ _ =>
      rw [Finset.mem_singleton] at ha
      subst ha
      exact fun h => (Finset.mem_erase.mp h).1 rfl
  | chooseDegThree _ _ _ => exact absurd ha (Finset.notMem_empty a)
  | chooseAny _ _ _ _ => exact absurd ha (Finset.notMem_empty a)
  | @cutSingle m _ _ =>
      rw [Finset.mem_singleton] at ha
      subst ha
      exact fun h => (Finset.mem_erase.mp h).1 rfl
  | @cutPair m k _ _ _ _ _ _ =>
      exact fun h => (Finset.mem_sdiff.mp h).2 ha

/-! ## A `{4}` molecule is cut only out of the initial state -/

/-- **Proposition 12.2(2), the structural step.**  A `{4}` molecule can only be
cut out of a state in which every surviving atom still has degree 4, which on an
ov-connected molecule is the initial state. -/
theorem remaining_eq_univ_of_pieceIsFour (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hconn : M.IsOvConnected Finset.univ)
    {st : UpState M} {A : Finset M.Atom} {st' : UpState M}
    (hstep : M.UpStep st A st') (hinv : M.UpInvariant st)
    (hmono : M.MonoProperty st) (hfour : M.PieceIsFour st.remaining A) :
    st.remaining = Finset.univ := by
  classical
  obtain ⟨x, hAx, hdegx⟩ := hfour
  have hdeg : M.degreeIn st.remaining x = 4 := by
    rw [← hdegx, M.pieceDegree_eq_degreeIn hpath hreg (by rw [hAx]; simp)]
  cases hstep with
  | @degTwo n _ hn hdeg2 =>
      have : x = n := by
        have := hAx
        rw [Finset.singleton_inj] at this
        exact this.symm
      subst this
      omega
  | chooseDegThree _ _ _ => exact absurd hAx.symm (Finset.singleton_ne_empty x)
  | chooseAny _ _ _ _ => exact absurd hAx.symm (Finset.singleton_ne_empty x)
  | @cutSingle m hhigh _ =>
      have hxm : x = m := by
        have := hAx
        rw [Finset.singleton_inj] at this
        exact this.symm
      subst hxm
      obtain ⟨n, hanchor, hfocus⟩ : ∃ n : M.Atom, st.anchor = {n} ∧
          st.focus = M.descendantsIn st.remaining n := by
        rcases hinv.anchor_spec with ⟨_, hfe⟩ | h
        · exact absurd (hfe ▸ hhigh.1) (Finset.notMem_empty x)
        · exact h
      by_cases hn : n ∈ st.remaining
      · have hxn : x = n :=
          M.eq_anchor_of_isHighestIn hinv hanchor hn hhigh
        subst hxn
        rcases hinv.anchor_degree x hanchor hn with h3 | hall
        · omega
        · refine M.eq_univ_of_allDegreeFour hpath htop hbottom hconn ⟨x, hn⟩ ?_
          intro a ha
          have h2 := M.two_le_degreeIn_of_monoProperty hpath hacyclic hreg htop
            hbottom hmono ha
          have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom
            st.remaining a
          have := hall a ha
          omega
      · exfalso
        have hle := M.degreeIn_le_three_of_ne_anchor hpath htop hbottom
          (hfocus ▸ hhigh) (fun hEq => hn (by rw [← hEq]; exact hinv.focus_subset hhigh.1))
        omega
  | @cutPair m k _ _ _ hkm _ _ =>
      exfalso
      have hcard : ({m, k} : Finset M.Atom).card = 2 :=
        Finset.card_pair (Ne.symm hkm)
      rw [hAx] at hcard
      simp at hcard

/-! ## Counting the `{4}` molecules of an execution -/

/-- A legal execution of UP together with the number of `{4}` molecules it
produces. -/
inductive UpTrace (M : RawIncidence) : UpState M → UpState M → ℕ → Prop
  | nil (st : UpState M) : UpTrace M st st 0
  | consFour {st st' fin : UpState M} {A : Finset M.Atom} {c : ℕ} :
      M.UpStep st A st' → M.PieceIsFour st.remaining A →
      UpTrace M st' fin c → UpTrace M st fin (c + 1)
  | consOther {st st' fin : UpState M} {A : Finset M.Atom} {c : ℕ} :
      M.UpStep st A st' → ¬ M.PieceIsFour st.remaining A →
      UpTrace M st' fin c → UpTrace M st fin c

/-- Away from the initial state no execution produces a `{4}` molecule. -/
theorem upTrace_count_eq_zero (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (hconn : M.IsOvConnected Finset.univ) {st fin : UpState M} {c : ℕ}
    (htrace : M.UpTrace st fin c) (hinv : M.UpInvariant st)
    (hmono : M.MonoProperty st) (hproper : st.remaining ≠ Finset.univ) :
    c = 0 := by
  induction htrace with
  | nil => rfl
  | consFour hstep hfour _ _ =>
      exact absurd (M.remaining_eq_univ_of_pieceIsFour hpath hacyclic hreg htop
        hbottom hconn hstep hinv hmono hfour) hproper
  | @consOther st st' fin A c hstep _ _ ih =>
      refine ih (hstep.upInvariant hinv)
        (M.monoProperty_step hpath hacyclic hreg htop hbottom hstep hinv hmono)
        ?_
      intro hEq
      refine hproper (Finset.eq_univ_iff_forall.mpr fun x => ?_)
      exact hstep.remaining_subset (hEq ▸ Finset.mem_univ x)

/-- **Proposition 12.2(2), the inequality.**  Any execution of UP on an
ov-connected molecule produces at most one `{4}` molecule. -/
theorem upTrace_count_le_one (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (hconn : M.IsOvConnected Finset.univ) {st fin : UpState M} {c : ℕ}
    (htrace : M.UpTrace st fin c) (hinv : M.UpInvariant st)
    (hmono : M.MonoProperty st) : c ≤ 1 := by
  induction htrace with
  | nil => omega
  | @consFour st st' fin A c hstep hfour htail _ =>
      obtain ⟨x, hAx, _⟩ := hfour
      have hxnot : x ∉ st'.remaining :=
        hstep.notMem_remaining_of_mem_cut (by rw [hAx]; simp)
      have hzero : c = 0 :=
        M.upTrace_count_eq_zero hpath hacyclic hreg htop hbottom hconn htail
          (hstep.upInvariant hinv)
          (M.monoProperty_step hpath hacyclic hreg htop hbottom hstep hinv
            hmono)
          (fun hEq => hxnot (hEq ▸ Finset.mem_univ x))
      omega
  | @consOther st st' fin A c hstep _ _ ih =>
      exact ih (hstep.upInvariant hinv)
        (M.monoProperty_step hpath hacyclic hreg htop hbottom hstep hinv hmono)

/-- **Proposition 12.2(2), the forward implication.**  If an execution produces
a `{4}` molecule then the molecule is full. -/
theorem isFull_of_pieceIsFour (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (hconn : M.IsOvConnected Finset.univ) {st : UpState M} {A : Finset M.Atom}
    {st' : UpState M} (hstep : M.UpStep st A st') (hinv : M.UpInvariant st)
    (hmono : M.MonoProperty st) (hfour : M.PieceIsFour st.remaining A) :
    M.IsFull := by
  classical
  have huniv := M.remaining_eq_univ_of_pieceIsFour hpath hacyclic hreg htop
    hbottom hconn hstep hinv hmono hfour
  refine (M.forall_degree_eq_four_iff_isFull hpath hacyclic htop hbottom).mp ?_
  intro a
  obtain ⟨x, hAx, hdegx⟩ := hfour
  have hdeg : M.degreeIn st.remaining x = 4 := by
    rw [← hdegx, M.pieceDegree_eq_degreeIn hpath hreg (by rw [hAx]; simp)]
  have hall : M.AllDegreeFour st.remaining := by
    cases hstep with
    | @degTwo n _ hn hdeg2 =>
        exfalso
        have : x = n := by
          have := hAx; rw [Finset.singleton_inj] at this; exact this.symm
        subst this
        omega
    | chooseDegThree _ _ _ =>
        exact absurd hAx.symm (Finset.singleton_ne_empty x)
    | chooseAny _ _ _ _ =>
        exact absurd hAx.symm (Finset.singleton_ne_empty x)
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
            have h2 := M.two_le_degreeIn_of_monoProperty hpath hacyclic hreg
              htop hbottom hmono ha'
            have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom
              st.remaining a'
            have := hallne a' ha'
            omega
        · exfalso
          have hle := M.degreeIn_le_three_of_ne_anchor hpath htop hbottom
            (hfocus ▸ hhigh) (fun hEq => hn (by rw [← hEq]; exact hinv.focus_subset hhigh.1))
          omega
    | @cutPair m k _ _ _ hkm _ _ =>
        exfalso
        have hcard : ({m, k} : Finset M.Atom).card = 2 :=
          Finset.card_pair (Ne.symm hkm)
        rw [hAx] at hcard
        simp at hcard
  have := hall a (huniv ▸ Finset.mem_univ a)
  rw [huniv] at this
  rw [← M.degreeIn_univ_eq_degree hpath hacyclic a]
  exact this


/-! ## A full molecule really does produce a `{4}` molecule -/

/-- **Proposition 12.2(2), the reverse implication.**  From a state in which
every surviving atom has degree 4, every complete execution of UP produces a
`{4}` molecule: Definition 12.1(1) and (2) cannot fire, and the first cut of
Definition 12.1(3) takes the anchor, which still has degree 4. -/
theorem one_le_upTrace_count_of_allDegreeFour (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular) {st fin : UpState M}
    {c : ℕ} (htrace : M.UpTrace st fin c) :
    M.UpInvariant st → M.AllDegreeFour st.remaining → st.remaining.Nonempty →
      fin.remaining = ∅ → 1 ≤ c := by
  induction htrace with
  | nil st =>
      intro _ _ hne hfin
      exact absurd hfin (Finset.nonempty_iff_ne_empty.mp hne)
  | consFour _ _ _ _ => intro _ _ _ _; omega
  | @consOther st st' fin A c hstep hnf _ ih =>
      intro hinv hall hne hfin
      cases hstep with
      | @degTwo n hfocus hn hdeg2 =>
          have := hall n hn
          omega
      | @chooseDegThree n hfocus hdeg2 hlow =>
          have hmem := Finset.mem_filter.mp hlow.1
          have := hall n hmem.1
          omega
      | @chooseAny n hfocus hdeg2 hdeg3 hlow =>
          exact ih ((UpStep.chooseAny hfocus hdeg2 hdeg3 hlow).upInvariant hinv)
            hall hne hfin
      | @cutSingle m hhigh hpair =>
          exfalso
          refine hnf ⟨m, rfl, ?_⟩
          rw [M.pieceDegree_eq_degreeIn hpath hreg
            (Finset.mem_singleton_self m)]
          exact hall m (hinv.focus_subset hhigh.1)
      | @cutPair m k hhigh hdegm hk hkm hdegk hov =>
          have := hall m (hinv.focus_subset hhigh.1)
          omega

/-- **Proposition 12.2(2).**  On an ov-connected molecule, a complete execution
of UP starting from a full molecule produces exactly one `{4}` molecule, and any
execution produces at most one. -/
theorem upTrace_count_eq_one_of_isFull (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hconn : M.IsOvConnected Finset.univ)
    (hfull : M.IsFull) (hne : (Finset.univ : Finset M.Atom).Nonempty)
    (hcTop : M.NoCTopFixedEnd) {fin : UpState M} {c : ℕ}
    (htrace : M.UpTrace (M.initialUpState) fin c)
    (hfin : fin.remaining = ∅) : c = 1 := by
  classical
  have hinv : M.UpInvariant (M.initialUpState) :=
    ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
      fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩
  have hall : M.AllDegreeFour (M.initialUpState).remaining := by
    intro a _
    show M.degreeIn Finset.univ a = 4
    rw [M.degreeIn_univ_eq_degree hpath hacyclic a]
    exact (M.forall_degree_eq_four_iff_isFull hpath hacyclic htop hbottom).mpr
      hfull a
  have hlow := M.one_le_upTrace_count_of_allDegreeFour hpath hreg htrace hinv
    hall hne hfin
  have hhigh := M.upTrace_count_le_one hpath hacyclic hreg htop hbottom hconn
    htrace hinv (M.monoProperty_initialUpState hcTop)
  omega


end RawIncidence

end Boltzmann.Molecule
