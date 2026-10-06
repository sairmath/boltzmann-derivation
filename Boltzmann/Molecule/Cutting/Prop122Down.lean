module

public import Boltzmann.Molecule.Cutting.MonoDown
public import Boltzmann.Molecule.Cutting.Prop123

/-!
# Proposition 12.2(2) and 12.2(3) for the dual algorithm DOWN

Locked source: arXiv:2408.07818v3, Definition 12.1, printed page 127:

> "We also define the dual algorithm DOWN, by reversing the notions of
> parent/child, lowest/highest, top/bottom etc. It applies to any molecule
> that has no C-bottom fixed end."

Locked source: arXiv:2408.07818v3, Proposition 12.2, printed page 127:

> "Proposition 12.2. Let M be any molecule as in Definition 12.1. We may
> assume M is connected (otherwise consider each component of M). Then after
> applying algorithm UP to M (and same for DOWN):
>     (2) We have `#{4} ≤ 1`, and `#{4} = 1` if and only if M is full.
> In (3)-(4) below we assume M has no deg 2 atoms.
>     (3) If M contains a cycle or contains at least two deg 3 atoms, then
>         `#{33A} ≥ 1`. If not (i.e. M is a tree and contains at most one deg
>         3 atom), then all the elementary molecules are `{3}` molecules with
>         at most one exception which might be a `{4}` molecule."

Locked source: arXiv:2408.07818v3, proof of Proposition 12.2(2), printed page
128:

> "If M has only deg 4 atoms, then the first cutting in M must create a `{4}`
> molecule; at any time thereafter, M will contain at least one non-deg-4
> atom (cf. Remark 10.6), and by Definition 12.1 (2)-(3), any subsequent
> cutting will not create any `{4}` molecule (the n chosen in Definition 12.1
> (2) must have deg 3; also any `m ∈ Sn\{n}` will have deg at most 3 when it
> is cut in Definition 12.1 (3), because m has an ov-parent in Sn that has
> already been cut before)."

Locked source: arXiv:2408.07818v3, proof of Proposition 12.2(3), printed pages
128 and 129:

> "We claim that if `#{33A} = 0`, then necessarily also `#{2} = 0`."

> "Next, define `σ := #bo/fr − 3|M|` and consider its increment under cutting
> operations ... It is straightforward to check that cutting a `{2}`, `{33}`,
> `{3}` and `{4}` molecule increases the value of `σ` by 1, 1, 0 and −1. ...
> In view of the initial and final values of `σ`, we then get
>    `#{4} − (#{2} + #{33A}) = σ_init = |M| − |M3| − #bond`,   (12.1)"

> "Since M is connected, we know `|M| − #bond ≤ 1`, with equality if and
> only if M is a tree. Now, if `#{33A} = 0` (thus `#{2} = 0`), then we have
> `#{4} + |M3| = |M| − #bond` by (12.1), which is only possible when
> `|M| − #bond = 1` (so M is a tree) and `|M3| ≤ 1`; conversely, if M is a
> tree and has at most one deg 3 atom, then `|M| − #bond = 1` and
> `|M3| + #{4} = 1` by (2), so we get `#{2} = #{33A} = 0`. This proves (3)."

This module is the mirror image, for the dual algorithm DOWN of
`Boltzmann.Molecule.Cutting.Down`, of the three modules
`Boltzmann.Molecule.Cutting.FourCount`,
`Boltzmann.Molecule.Cutting.NoDegTwo` and
`Boltzmann.Molecule.Cutting.Prop123`, obtained by the substitution of
Definition 12.1: ancestors for descendants, lowest for highest, ov-child for
ov-parent, bottom for top.  So the sentence quoted above for DOWN reads
"because m has an ov-child in Sn that has already been cut before", and the
admissible input is a molecule with no C-bottom fixed end.

Everything in the argument that does not mention the orientation is reused
verbatim: `degreeIn_le_three_of_broken`, `degreeIn_univ_eq_degree`,
`AllDegreeFour`, `eq_univ_of_allDegreeFour`, `AllDegreeAtLeastThree`, the
counting functional `sigmaCount` with its increments `sigmaCount_erase`,
`sigmaCount_erase_erase` and `sigmaCount_empty`, the count `degreeThreeAtoms`,
and the tree counts `card_le_bondCount_add_one` and
`bondCount_add_one_eq_card_iff_isTree`.  Only the order-sensitive steps are
redone here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## The degree input to Proposition 12.2(2) for DOWN -/

/-- **The structural half of Proposition 12.2(2), dualised.**  A `{4}`
molecule can only be cut out of a lowest remaining atom that is the anchor
itself: any other atom of the dual set `Sn` of Definition 12.1(2) has an
already cut ov-child, hence a fixed end.  This is the dual of
`degreeIn_le_three_of_ne_anchor`, with `ancestorsIn` in place of
`descendantsIn`. -/
theorem downDegreeIn_le_three_of_ne_anchor (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {S : Finset M.Atom} {n m : M.Atom}
    (hlow : M.IsLowestIn (M.ancestorsIn S n) m) (hne : m ≠ n) :
    M.degreeIn S m ≤ 3 := by
  classical
  have hmem := (M.mem_ancestorsIn S n m).mp hlow.1
  have hprec : M.Precedes n m := by
    rcases hmem.2 with hEq | h
    · exact absurd hEq hne
    · exact h
  -- the immediate child of `m` has already been cut
  obtain ⟨c, hmc, hcn⟩ := Relation.TransGen.head'_iff.mp hprec
  obtain ⟨e, hbond, hmbottom, hctop⟩ := hmc
  have hcnotmem : c ∉ S := by
    intro hc
    refine hlow.2 c ((M.mem_ancestorsIn S n c).mpr ⟨hc, ?_⟩) ?_
    · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hcn with hEq | htr
      · exact Or.inl hEq.symm
      · exact Or.inr htr
    · exact Relation.TransGen.single ⟨e, hbond, hmbottom, hctop⟩
  obtain ⟨r, hratom, _, hredge⟩ :=
    M.exists_port_of_edgeAtAtomOnSide hmbottom
  refine M.degreeIn_le_three_of_broken hpath htop hbottom hratom ?_
  intro hint
  refine hcnotmem (hint ?_)
  obtain ⟨rc, hrcatom, _, hrcedge⟩ :=
    M.exists_port_of_edgeAtAtomOnSide hctop
  refine (M.mem_segmentAtoms _ _).mpr ⟨rc, hrcatom, ?_⟩
  rw [hredge, hrcedge]
  exact M.sameMaximalOvSegment_refl e

/-! ## Legal steps of DOWN remove exactly the atoms they cut -/

/-- A legal step of DOWN never revives a cut atom. -/
theorem downStep_remaining_subset {st : DownState M} {A : Finset M.Atom}
    {st' : DownState M} (hstep : M.DownStep st A st') :
    st'.remaining ⊆ st.remaining := by
  cases hstep with
  | degTwo _ _ _ => exact Finset.erase_subset _ _
  | chooseDegThree _ _ _ => exact fun x hx => hx
  | chooseAny _ _ _ _ => exact fun x hx => hx
  | cutSingle _ _ => exact Finset.erase_subset _ _
  | cutPair _ _ _ _ _ _ => exact Finset.sdiff_subset

/-- An atom cut by a legal step of DOWN does not survive it. -/
theorem downStep_notMem_remaining_of_mem_cut {st : DownState M}
    {A : Finset M.Atom} {st' : DownState M} (hstep : M.DownStep st A st')
    {a : M.Atom} (ha : a ∈ A) : a ∉ st'.remaining := by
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

/-- Only surviving atoms are cut by DOWN. -/
theorem downMem_remaining_of_mem_cut (M : RawIncidence) {st : DownState M}
    {A : Finset M.Atom} {st' : DownState M} (hstep : M.DownStep st A st')
    (hinv : M.DownInvariant st) {a : M.Atom} (ha : a ∈ A) :
    a ∈ st.remaining := by
  classical
  cases hstep with
  | @degTwo n _ hn _ =>
      rw [Finset.mem_singleton] at ha; exact ha ▸ hn
  | chooseDegThree _ _ _ => exact absurd ha (Finset.notMem_empty a)
  | chooseAny _ _ _ _ => exact absurd ha (Finset.notMem_empty a)
  | @cutSingle m hlow _ =>
      rw [Finset.mem_singleton] at ha
      exact ha ▸ hinv.focus_subset hlow.1
  | @cutPair m k hlow _ hk _ _ _ =>
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · exact hinv.focus_subset hlow.1
      · rw [Finset.mem_singleton] at ha'; exact ha' ▸ hk

/-! ## A `{4}` molecule is cut only out of the initial state -/

/-- **Proposition 12.2(2) for DOWN, the structural step.**  A `{4}` molecule
can only be cut out of a state in which every surviving atom still has degree
4, which on an ov-connected molecule is the initial state. -/
theorem downRemaining_eq_univ_of_pieceIsFour (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hconn : M.IsOvConnected Finset.univ)
    {st : DownState M} {A : Finset M.Atom} {st' : DownState M}
    (hstep : M.DownStep st A st') (hinv : M.DownInvariant st)
    (hmono : M.MonoDownProperty st) (hfour : M.PieceIsFour st.remaining A) :
    st.remaining = Finset.univ := by
  classical
  obtain ⟨x, hAx, hdegx⟩ := hfour
  have hdeg : M.degreeIn st.remaining x = 4 := by
    rw [← hdegx, M.pieceDegree_eq_degreeIn hpath hreg (by rw [hAx]; simp)]
  cases hstep with
  | @degTwo n _ _ hdeg2 =>
      have hxn : x = n := by
        have := hAx
        rw [Finset.singleton_inj] at this
        exact this.symm
      subst hxn
      omega
  | chooseDegThree _ _ _ => exact absurd hAx.symm (Finset.singleton_ne_empty x)
  | chooseAny _ _ _ _ => exact absurd hAx.symm (Finset.singleton_ne_empty x)
  | @cutSingle m hlow _ =>
      have hxm : x = m := by
        have := hAx
        rw [Finset.singleton_inj] at this
        exact this.symm
      subst hxm
      obtain ⟨n, hanchor, hfocus⟩ : ∃ n : M.Atom, st.anchor = {n} ∧
          st.focus = M.ancestorsIn st.remaining n := by
        rcases hinv.anchor_spec with ⟨_, hfe⟩ | h
        · exact absurd (hfe ▸ hlow.1) (Finset.notMem_empty x)
        · exact h
      by_cases hn : n ∈ st.remaining
      · have hxn : x = n := M.eq_anchor_of_isLowestIn hinv hanchor hn hlow
        subst hxn
        rcases hinv.anchor_degree x hanchor hn with h3 | hall
        · omega
        · refine M.eq_univ_of_allDegreeFour hpath htop hbottom hconn
            ⟨x, hn⟩ ?_
          intro a ha
          have h2 := M.two_le_degreeIn_of_monoDownProperty hpath hacyclic hreg
            htop hbottom hmono ha
          have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom
            st.remaining a
          have := hall a ha
          omega
      · exfalso
        have hxrem : x ∈ st.remaining := hinv.focus_subset hlow.1
        have hle := M.downDegreeIn_le_three_of_ne_anchor hpath htop hbottom
          (hfocus ▸ hlow) (fun hEq => hn (by rw [← hEq]; exact hxrem))
        omega
  | @cutPair m k _ _ _ hkm _ _ =>
      exfalso
      have hcard : ({m, k} : Finset M.Atom).card = 2 :=
        Finset.card_pair (Ne.symm hkm)
      rw [hAx] at hcard
      simp at hcard

/-! ## Counting the `{4}` molecules of an execution of DOWN -/

/-- A legal execution of DOWN together with the number of `{4}` molecules it
produces. -/
inductive DownTrace (M : RawIncidence) :
    DownState M → DownState M → ℕ → Prop
  | nil (st : DownState M) : DownTrace M st st 0
  | consFour {st st' fin : DownState M} {A : Finset M.Atom} {c : ℕ} :
      M.DownStep st A st' → M.PieceIsFour st.remaining A →
      DownTrace M st' fin c → DownTrace M st fin (c + 1)
  | consOther {st st' fin : DownState M} {A : Finset M.Atom} {c : ℕ} :
      M.DownStep st A st' → ¬ M.PieceIsFour st.remaining A →
      DownTrace M st' fin c → DownTrace M st fin c

/-- Away from the initial state no execution of DOWN produces a `{4}`
molecule. -/
theorem downTrace_count_eq_zero (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hconn : M.IsOvConnected Finset.univ)
    {st fin : DownState M} {c : ℕ} (htrace : M.DownTrace st fin c)
    (hinv : M.DownInvariant st) (hmono : M.MonoDownProperty st)
    (hproper : st.remaining ≠ Finset.univ) : c = 0 := by
  induction htrace with
  | nil => rfl
  | consFour hstep hfour _ _ =>
      exact absurd (M.downRemaining_eq_univ_of_pieceIsFour hpath hacyclic hreg
        htop hbottom hconn hstep hinv hmono hfour) hproper
  | @consOther st st' fin A c hstep _ _ ih =>
      refine ih (hstep.downInvariant hinv)
        (M.monoDownProperty_step hpath hacyclic hreg htop hbottom hstep hinv
          hmono) ?_
      intro hEq
      refine hproper (Finset.eq_univ_iff_forall.mpr fun x => ?_)
      exact downStep_remaining_subset hstep (hEq ▸ Finset.mem_univ x)

/-- **Proposition 12.2(2) for DOWN, the inequality.**  Any execution of DOWN
on an ov-connected molecule produces at most one `{4}` molecule. -/
theorem downTrace_count_le_one (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hconn : M.IsOvConnected Finset.univ)
    {st fin : DownState M} {c : ℕ} (htrace : M.DownTrace st fin c)
    (hinv : M.DownInvariant st) (hmono : M.MonoDownProperty st) : c ≤ 1 := by
  induction htrace with
  | nil => omega
  | @consFour st st' fin A c hstep hfour htail _ =>
      obtain ⟨x, hAx, _⟩ := hfour
      have hxnot : x ∉ st'.remaining :=
        downStep_notMem_remaining_of_mem_cut hstep (by rw [hAx]; simp)
      have hzero : c = 0 :=
        M.downTrace_count_eq_zero hpath hacyclic hreg htop hbottom hconn htail
          (hstep.downInvariant hinv)
          (M.monoDownProperty_step hpath hacyclic hreg htop hbottom hstep hinv
            hmono)
          (fun hEq => hxnot (hEq ▸ Finset.mem_univ x))
      omega
  | @consOther st st' fin A c hstep _ _ ih =>
      exact ih (hstep.downInvariant hinv)
        (M.monoDownProperty_step hpath hacyclic hreg htop hbottom hstep hinv
          hmono)

/-- A Four cut in native DOWN forces all current degrees to be four.
This local conclusion does not require global connectedness. -/
theorem downStep_allDegreeFour_of_pieceIsFour (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {st : DownState M} {A : Finset M.Atom} {st' : DownState M}
    (hstep : M.DownStep st A st') (hinv : M.DownInvariant st)
    (hmono : M.MonoDownProperty st) (hfour : M.PieceIsFour st.remaining A) :
    M.AllDegreeFour st.remaining := by
  classical
  obtain ⟨x, hAx, hdegx⟩ := hfour
  have hdeg : M.degreeIn st.remaining x = 4 := by
    rw [← hdegx, M.pieceDegree_eq_degreeIn hpath hreg (by rw [hAx]; simp)]
  cases hstep with
  | @degTwo n _ _ hdeg2 =>
      exfalso
      have hxn : x = n := by
        have := hAx; rw [Finset.singleton_inj] at this; exact this.symm
      subst hxn
      omega
  | chooseDegThree _ _ _ =>
      exact absurd hAx.symm (Finset.singleton_ne_empty x)
  | chooseAny _ _ _ _ =>
      exact absurd hAx.symm (Finset.singleton_ne_empty x)
  | @cutSingle m hlow _ =>
      have hxm : x = m := by
        have := hAx; rw [Finset.singleton_inj] at this; exact this.symm
      subst hxm
      obtain ⟨n, hanchor, hfocus⟩ : ∃ n : M.Atom, st.anchor = {n} ∧
          st.focus = M.ancestorsIn st.remaining n := by
        rcases hinv.anchor_spec with ⟨_, hfe⟩ | h
        · exact absurd (hfe ▸ hlow.1) (Finset.notMem_empty x)
        · exact h
      by_cases hn : n ∈ st.remaining
      · have hxn : x = n := M.eq_anchor_of_isLowestIn hinv hanchor hn hlow
        subst hxn
        rcases hinv.anchor_degree x hanchor hn with h3 | hallne
        · exfalso; omega
        · intro a' ha'
          have h2 := M.two_le_degreeIn_of_monoDownProperty hpath hacyclic
            hreg htop hbottom hmono ha'
          have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom
            st.remaining a'
          have := hallne a' ha'
          omega
      · exfalso
        have hxrem : x ∈ st.remaining := hinv.focus_subset hlow.1
        have hle := M.downDegreeIn_le_three_of_ne_anchor hpath htop hbottom
          (hfocus ▸ hlow) (fun hEq => hn (by rw [← hEq]; exact hxrem))
        omega
  | @cutPair m k _ _ _ hkm _ _ =>
      exfalso
      have hcard : ({m, k} : Finset M.Atom).card = 2 :=
        Finset.card_pair (Ne.symm hkm)
      rw [hAx] at hcard
      simp at hcard

/-- **Proposition 12.2(2) for DOWN, the forward implication.**  If an
execution of DOWN produces a `{4}` molecule then the molecule is full. -/
theorem downIsFull_of_pieceIsFour (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hconn : M.IsOvConnected Finset.univ)
    {st : DownState M} {A : Finset M.Atom} {st' : DownState M}
    (hstep : M.DownStep st A st') (hinv : M.DownInvariant st)
    (hmono : M.MonoDownProperty st) (hfour : M.PieceIsFour st.remaining A) :
    M.IsFull := by
  classical
  have huniv := M.downRemaining_eq_univ_of_pieceIsFour hpath hacyclic hreg htop
    hbottom hconn hstep hinv hmono hfour
  refine (M.forall_degree_eq_four_iff_isFull hpath hacyclic htop hbottom).mp ?_
  intro a
  have hall := M.downStep_allDegreeFour_of_pieceIsFour hpath hacyclic hreg htop
    hbottom hstep hinv hmono hfour
  have hfinal := hall a (huniv ▸ Finset.mem_univ a)
  rw [huniv] at hfinal
  rw [← M.degreeIn_univ_eq_degree hpath hacyclic a]
  exact hfinal

/-! ## A full molecule really does produce a `{4}` molecule under DOWN -/

/-- **Proposition 12.2(2) for DOWN, the reverse implication.**  From a state
in which every surviving atom has degree 4, every complete execution of DOWN
produces a `{4}` molecule: Definition 12.1(1) and (2) cannot fire, and the
first cut of Definition 12.1(3) takes the anchor, which still has degree 4. -/
theorem downOne_le_trace_count_of_allDegreeFour (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    {st fin : DownState M} {c : ℕ} (htrace : M.DownTrace st fin c) :
    M.DownInvariant st → M.AllDegreeFour st.remaining →
      st.remaining.Nonempty → fin.remaining = ∅ → 1 ≤ c := by
  induction htrace with
  | nil st =>
      intro _ _ hne hfin
      exact absurd hfin (Finset.nonempty_iff_ne_empty.mp hne)
  | consFour _ _ _ _ => intro _ _ _ _; omega
  | @consOther st st' fin A c hstep hnf _ ih =>
      intro hinv hall hne hfin
      cases hstep with
      | @degTwo n _ hn _ =>
          have := hall n hn
          omega
      | @chooseDegThree n _ _ hhigh =>
          have hmem := Finset.mem_filter.mp hhigh.1
          have := hall n hmem.1
          omega
      | @chooseAny n hfocus hdeg2 hdeg3 hhigh =>
          exact ih ((DownStep.chooseAny hfocus hdeg2 hdeg3
            hhigh).downInvariant hinv) hall hne hfin
      | @cutSingle m hlow _ =>
          exfalso
          refine hnf ⟨m, rfl, ?_⟩
          rw [M.pieceDegree_eq_degreeIn hpath hreg
            (Finset.mem_singleton_self m)]
          exact hall m (hinv.focus_subset hlow.1)
      | @cutPair m k hlow _ _ _ _ _ =>
          have := hall m (hinv.focus_subset hlow.1)
          omega

/-- **Proposition 12.2(2) for DOWN.**  On an ov-connected molecule, a complete
execution of DOWN starting from a full molecule produces exactly one `{4}`
molecule, and any execution produces at most one. -/
theorem downTrace_count_eq_one_of_isFull (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hconn : M.IsOvConnected Finset.univ)
    (hfull : M.IsFull) (hne : (Finset.univ : Finset M.Atom).Nonempty)
    (hcBottom : M.NoCBottomFixedEnd) {fin : DownState M} {c : ℕ}
    (htrace : M.DownTrace (M.initialDownState) fin c)
    (hfin : fin.remaining = ∅) : c = 1 := by
  classical
  have hinv : M.DownInvariant (M.initialDownState) :=
    ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
      fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩
  have hall : M.AllDegreeFour (M.initialDownState).remaining := by
    intro a _
    show M.degreeIn Finset.univ a = 4
    rw [M.degreeIn_univ_eq_degree hpath hacyclic a]
    exact (M.forall_degree_eq_four_iff_isFull hpath hacyclic htop hbottom).mpr
      hfull a
  have hlow := M.downOne_le_trace_count_of_allDegreeFour hpath hreg htrace hinv
    hall hne hfin
  have hhigh := M.downTrace_count_le_one hpath hacyclic hreg htop hbottom hconn
    htrace hinv (M.monoDownProperty_initialDownState hcBottom)
  omega

/-! ## The increment of the counting functional along DOWN -/

/-- **Proposition 12.2(3), the increment of `σ` along DOWN.**  Every legal
step of DOWN changes `σ` by `3` minus the degree of the atom it cuts, with a
pair cut counting as `+1`.  The functional `σ` itself is orientation
independent, so this is the same computation as for UP. -/
theorem downSigmaCount_step (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (h104 : M.NoTwoOvSegments) {st : DownState M} {A : Finset M.Atom}
    {st' : DownState M} (hstep : M.DownStep st A st')
    (hinv : M.DownInvariant st) :
    (A = ∅ ∧ M.sigmaCount st'.remaining = M.sigmaCount st.remaining) ∨
      (∃ n : M.Atom, A = {n} ∧ n ∈ st.remaining ∧
        M.sigmaCount st'.remaining =
          M.sigmaCount st.remaining + 3 - (M.degreeIn st.remaining n : ℤ)) ∨
      (∃ m k : M.Atom, A = {m, k} ∧ m ≠ k ∧
        M.sigmaCount st'.remaining = M.sigmaCount st.remaining + 1) := by
  classical
  cases hstep with
  | @degTwo n _ hn _ =>
      exact Or.inr (Or.inl ⟨n, rfl, hn,
        M.sigmaCount_erase hpath hacyclic hreg h104 hn⟩)
  | chooseDegThree _ _ _ => exact Or.inl ⟨rfl, rfl⟩
  | chooseAny _ _ _ _ => exact Or.inl ⟨rfl, rfl⟩
  | @cutSingle m hlow _ =>
      exact Or.inr (Or.inl ⟨m, rfl, hinv.focus_subset hlow.1,
        M.sigmaCount_erase hpath hacyclic hreg h104
          (hinv.focus_subset hlow.1)⟩)
  | @cutPair m k hlow hdegm hk hkm hdegk hov =>
      refine Or.inr (Or.inr ⟨m, k, rfl, Ne.symm hkm, ?_⟩)
      have hm : m ∈ st.remaining := hinv.focus_subset hlow.1
      have hkerase : k ∈ st.remaining.erase m :=
        Finset.mem_erase.mpr ⟨hkm, hk⟩
      have hdrop := M.degreeIn_erase_of_ovAdjacentIn hpath hacyclic hreg h104
        hk hkm hov
      have hsdiff : st.remaining \ {m, k} = (st.remaining.erase m).erase k := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert,
          Finset.mem_singleton]
        tauto
      show M.sigmaCount (st.remaining \ {m, k}) = _
      rw [hsdiff]
      refine M.sigmaCount_erase_erase hpath hacyclic hreg h104 hm hkerase
        hdegm ?_
      omega

/-! ## Identity (12.1) for DOWN -/

/-- A legal execution of DOWN together with the numbers of `{2}`, `{4}` and
`{33}` molecules it produces.  `{3}` molecules are not counted because they do
not change `σ`. -/
inductive DownCountedRun (M : RawIncidence) :
    DownState M → DownState M → ℕ → ℕ → ℕ → Prop
  | nil (st : DownState M) : DownCountedRun M st st 0 0 0
  | bookkeeping {st st' fin : DownState M} {A : Finset M.Atom} {t f p : ℕ} :
      M.DownStep st A st' → A = ∅ →
      DownCountedRun M st' fin t f p → DownCountedRun M st fin t f p
  | cutTwo {st st' fin : DownState M} {A : Finset M.Atom} {t f p : ℕ}
      {n : M.Atom} :
      M.DownStep st A st' → A = {n} → M.degreeIn st.remaining n = 2 →
      DownCountedRun M st' fin t f p → DownCountedRun M st fin (t + 1) f p
  | cutThree {st st' fin : DownState M} {A : Finset M.Atom} {t f p : ℕ}
      {n : M.Atom} :
      M.DownStep st A st' → A = {n} → M.degreeIn st.remaining n = 3 →
      DownCountedRun M st' fin t f p → DownCountedRun M st fin t f p
  | cutFour {st st' fin : DownState M} {A : Finset M.Atom} {t f p : ℕ}
      {n : M.Atom} :
      M.DownStep st A st' → A = {n} → M.degreeIn st.remaining n = 4 →
      DownCountedRun M st' fin t f p → DownCountedRun M st fin t (f + 1) p
  | cutPair {st st' fin : DownState M} {A : Finset M.Atom} {t f p : ℕ}
      {m k : M.Atom} :
      M.DownStep st A st' → A = {m, k} → m ≠ k →
      DownCountedRun M st' fin t f p → DownCountedRun M st fin t f (p + 1)

/-- The `σ` balance of a counted execution of DOWN. -/
theorem downSigmaCount_of_countedRun (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (h104 : M.NoTwoOvSegments) {st fin : DownState M}
    {t f p : ℕ} (hrun : M.DownCountedRun st fin t f p)
    (hinv : M.DownInvariant st) :
    M.sigmaCount fin.remaining =
      M.sigmaCount st.remaining + (t : ℤ) + (p : ℤ) - (f : ℤ) := by
  classical
  induction hrun with
  | nil st => simp
  | @bookkeeping st st' fin A t f p hstep hA _ ih =>
      have hsig := M.downSigmaCount_step hpath hacyclic hreg h104 hstep hinv
      have hcardA : A.card = 0 := by rw [hA]; simp
      have hkeep : M.sigmaCount st'.remaining = M.sigmaCount st.remaining := by
        rcases hsig with ⟨_, h⟩ | ⟨n, hn, _, _⟩ |
          ⟨m, k, hmk, hne, _⟩
        · exact h
        · rw [hn, Finset.card_singleton] at hcardA; omega
        · rw [hmk, Finset.card_pair hne] at hcardA; omega
      rw [ih (hstep.downInvariant hinv), hkeep]
  | @cutTwo st st' fin A t f p n hstep hA hdeg _ ih =>
      have hsig := M.downSigmaCount_step hpath hacyclic hreg h104 hstep hinv
      have hstepEq : M.sigmaCount st'.remaining =
          M.sigmaCount st.remaining + 1 := by
        have hcardA : A.card = 1 := by rw [hA]; simp
        rcases hsig with ⟨hEmpty, _⟩ | ⟨n', hn', _, hval⟩ |
          ⟨m, k, hmk, hne, _⟩
        · rw [hEmpty] at hcardA; simp at hcardA
        · have hnn : n' = n :=
            Finset.singleton_inj.mp (hn'.symm.trans hA)
          rw [hval, hnn, hdeg]
          omega
        · rw [hmk, Finset.card_pair hne] at hcardA; omega
      rw [ih (hstep.downInvariant hinv), hstepEq]
      push_cast
      omega
  | @cutThree st st' fin A t f p n hstep hA hdeg _ ih =>
      have hsig := M.downSigmaCount_step hpath hacyclic hreg h104 hstep hinv
      have hstepEq : M.sigmaCount st'.remaining =
          M.sigmaCount st.remaining := by
        have hcardA : A.card = 1 := by rw [hA]; simp
        rcases hsig with ⟨hEmpty, _⟩ | ⟨n', hn', _, hval⟩ |
          ⟨m, k, hmk, hne, _⟩
        · rw [hEmpty] at hcardA; simp at hcardA
        · have hnn : n' = n :=
            Finset.singleton_inj.mp (hn'.symm.trans hA)
          rw [hval, hnn, hdeg]
          omega
        · rw [hmk, Finset.card_pair hne] at hcardA; omega
      rw [ih (hstep.downInvariant hinv), hstepEq]
  | @cutFour st st' fin A t f p n hstep hA hdeg _ ih =>
      have hsig := M.downSigmaCount_step hpath hacyclic hreg h104 hstep hinv
      have hstepEq : M.sigmaCount st'.remaining =
          M.sigmaCount st.remaining - 1 := by
        have hcardA : A.card = 1 := by rw [hA]; simp
        rcases hsig with ⟨hEmpty, _⟩ | ⟨n', hn', _, hval⟩ |
          ⟨m, k, hmk, hne, _⟩
        · rw [hEmpty] at hcardA; simp at hcardA
        · have hnn : n' = n :=
            Finset.singleton_inj.mp (hn'.symm.trans hA)
          rw [hval, hnn, hdeg]
          omega
        · rw [hmk, Finset.card_pair hne] at hcardA; omega
      rw [ih (hstep.downInvariant hinv), hstepEq]
      push_cast
      omega
  | @cutPair st st' fin A t f p m k hstep hA hmk _ ih =>
      have hsig := M.downSigmaCount_step hpath hacyclic hreg h104 hstep hinv
      have hstepEq : M.sigmaCount st'.remaining =
          M.sigmaCount st.remaining + 1 := by
        have hcardA : A.card = 2 := by rw [hA]; exact Finset.card_pair hmk
        rcases hsig with ⟨hEmpty, _⟩ | ⟨n', hn', _, _⟩ |
          ⟨m', k', _, _, hval⟩
        · rw [hEmpty] at hcardA; simp at hcardA
        · rw [hn', Finset.card_singleton] at hcardA; omega
        · exact hval
      rw [ih (hstep.downInvariant hinv), hstepEq]
      push_cast
      omega

/-- **Identity (12.1) for DOWN.**  For a complete execution of DOWN, the
number of `{4}` molecules minus the numbers of `{2}` and `{33}` molecules is
the initial value of the counting functional. -/
theorem downIdentity_twelve_one (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (h104 : M.NoTwoOvSegments) {st fin : DownState M}
    {t f p : ℕ} (hrun : M.DownCountedRun st fin t f p)
    (hinv : M.DownInvariant st) (hfin : fin.remaining = ∅) :
    (f : ℤ) - ((t : ℤ) + (p : ℤ)) = M.sigmaCount st.remaining := by
  have hbal := M.downSigmaCount_of_countedRun hpath hacyclic hreg h104 hrun
    hinv
  rw [hfin, M.sigmaCount_empty hpath] at hbal
  omega

/-- **Identity (12.1) for DOWN, in full.**  For a complete execution of DOWN
on a molecule all of whose atoms have degree 3 or 4, the number of `{4}`
molecules minus the numbers of `{2}` and `{33}` molecules equals
`|M| − |M3| − #bond`. -/
theorem downIdentity_twelve_one_initial (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (h104 : M.NoTwoOvSegments) {fin : DownState M}
    {t f p : ℕ} (hrun : M.DownCountedRun (M.initialDownState) fin t f p)
    (hfin : fin.remaining = ∅)
    (hdeg : ∀ a : M.Atom, M.degreeIn Finset.univ a = 3 ∨
      M.degreeIn Finset.univ a = 4) :
    (f : ℤ) - ((t : ℤ) + (p : ℤ)) =
      (((Finset.univ : Finset M.Atom).card : ℤ)) -
        ((M.degreeThreeAtoms (Finset.univ : Finset M.Atom)).card : ℤ) -
        (M.stateBondCount (Finset.univ : Finset M.Atom) : ℤ) := by
  classical
  have hinv : M.DownInvariant (M.initialDownState) :=
    ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
      fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩
  have hbal := M.downIdentity_twelve_one hpath hacyclic hreg h104 hrun hinv
    hfin
  have hsum := M.degreeSum_of_degree_three_or_four
    (S := (Finset.univ : Finset M.Atom)) (fun a _ => hdeg a)
  have hsig : M.sigmaCount (M.initialDownState).remaining =
      (M.degreeSum (Finset.univ : Finset M.Atom) : ℤ) -
        (M.stateBondCount (Finset.univ : Finset M.Atom) : ℤ) -
        3 * ((Finset.univ : Finset M.Atom).card : ℤ) := rfl
  rw [hbal, hsig]
  have hsum' : (M.degreeSum (Finset.univ : Finset M.Atom) : ℤ) +
      ((M.degreeThreeAtoms (Finset.univ : Finset M.Atom)).card : ℤ) =
        4 * (((Finset.univ : Finset M.Atom).card : ℤ)) := by
    exact_mod_cast hsum
  omega

/-! ## No `{33A}` molecule forces no `{2}` molecule, for DOWN -/

/-- **The heart of Proposition 12.2(3) for DOWN.**  A legal step of DOWN that
cuts at most one atom keeps every surviving degree at least 3: a step creating
a degree-2 atom would have had an ov-neighbour of degree 3, so Definition
12.1(3) would have cut a pair instead. -/
theorem downAllDegreeAtLeastThree_of_step (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    {st : DownState M} {A : Finset M.Atom} {st' : DownState M}
    (hstep : M.DownStep st A st') (hinv : M.DownInvariant st)
    (hall : M.AllDegreeAtLeastThree st.remaining) (hcard : A.card ≤ 1) :
    M.AllDegreeAtLeastThree st'.remaining := by
  classical
  cases hstep with
  | @degTwo n _ hn hdeg =>
      have := hall n hn
      omega
  | chooseDegThree _ _ _ => exact hall
  | chooseAny _ _ _ _ => exact hall
  | @cutSingle m hlow hpair =>
      intro a ha
      show 3 ≤ M.degreeIn (st.remaining.erase m) a
      obtain ⟨hane, harem⟩ := Finset.mem_erase.mp ha
      have hm : m ∈ st.remaining := hinv.focus_subset hlow.1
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
      have hratom : M.portAtom r = a :=
        ((M.mem_newlyFixedPortsAt _ _ _ _).mp hr).1
      have hamem : a ∈ M.segmentAtoms (M.portEdge r) := by
        rw [← hratom]; exact M.portAtom_mem_segmentAtoms r
      have hov := M.ovParentIn_or_of_common_segment hpath hintact hamem hmmem
        hane
      have hneighbour : M.HasDegThreeOvNeighbour st.remaining m :=
        ⟨a, harem, hane, hdeg3, hov⟩
      -- so the step was legal only if `m` does not have degree 3
      have hmdeg : M.degreeIn st.remaining m ≠ 3 :=
        fun h => hpair ⟨h, hneighbour⟩
      have hmsum := M.degreeIn_add_card_fixedPortsIn htop hbottom st.remaining m
      have hmlow := hall m hm
      have hmfour : M.degreeIn st.remaining m = 4 := by omega
      -- a degree-4 cut forces every surviving atom to have degree 4
      obtain ⟨n, hanchor, hfocus⟩ : ∃ n : M.Atom, st.anchor = {n} ∧
          st.focus = M.ancestorsIn st.remaining n := by
        rcases hinv.anchor_spec with ⟨_, hfe⟩ | h
        · exact absurd (hfe ▸ hlow.1) (Finset.notMem_empty m)
        · exact h
      by_cases hnrem : n ∈ st.remaining
      · have hmn : m = n := M.eq_anchor_of_isLowestIn hinv hanchor hnrem hlow
        rcases hinv.anchor_degree n hanchor hnrem with h3 | hne3
        · rw [hmn] at hmfour; omega
        · exact (hne3 a harem).2 hdeg3
      · have hle := M.downDegreeIn_le_three_of_ne_anchor hpath htop hbottom
          (hfocus ▸ hlow) (fun hEq => hnrem (by rw [← hEq]; exact hm))
        omega
  | @cutPair m k _ _ _ hkm _ _ =>
      exfalso
      rw [Finset.card_pair (Ne.symm hkm)] at hcard
      omega

/-- **Proposition 12.2(3) for DOWN, first claim.**  An execution of DOWN that
produces no `{33}` molecule produces no `{2}` molecule either, provided it
starts from a state whose atoms all have degree at least 3. -/
theorem downCountTwo_eq_zero_of_countPair_eq_zero (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    {st fin : DownState M} {t f p : ℕ}
    (hrun : M.DownCountedRun st fin t f p) :
    M.DownInvariant st → M.AllDegreeAtLeastThree st.remaining → p = 0 →
      t = 0 := by
  classical
  induction hrun with
  | nil _ => intro _ _ _; rfl
  | @bookkeeping st st' fin A t f p hstep hA _ ih =>
      intro hinv hall hp
      refine ih (hstep.downInvariant hinv) ?_ hp
      exact M.downAllDegreeAtLeastThree_of_step hpath hacyclic hreg htop
        hbottom h104 hstep hinv hall (by rw [hA]; simp)
  | @cutTwo st st' fin A t f p n hstep hA hdeg _ _ =>
      intro hinv hall _
      exfalso
      have hn : n ∈ st.remaining :=
        M.downMem_remaining_of_mem_cut hstep hinv (by rw [hA]; simp)
      have := hall n hn
      omega
  | @cutThree st st' fin A t f p n hstep hA _ _ ih =>
      intro hinv hall hp
      refine ih (hstep.downInvariant hinv) ?_ hp
      exact M.downAllDegreeAtLeastThree_of_step hpath hacyclic hreg htop
        hbottom h104 hstep hinv hall (by rw [hA]; simp)
  | @cutFour st st' fin A t f p n hstep hA _ _ ih =>
      intro hinv hall hp
      refine ih (hstep.downInvariant hinv) ?_ hp
      exact M.downAllDegreeAtLeastThree_of_step hpath hacyclic hreg htop
        hbottom h104 hstep hinv hall (by rw [hA]; simp)
  | @cutPair st st' fin A t f p m k _ _ _ _ _ =>
      intro _ _ hp
      exact absurd hp (by omega)

/-! ## Every execution of DOWN can be counted -/

/-- A legal step of DOWN cuts nothing, one atom, or two distinct atoms. -/
theorem downStep_cut_shape (M : RawIncidence) {st : DownState M}
    {A : Finset M.Atom} {st' : DownState M} (hstep : M.DownStep st A st') :
    A = ∅ ∨ (∃ n : M.Atom, A = {n}) ∨
      (∃ m k : M.Atom, A = {m, k} ∧ m ≠ k) := by
  cases hstep with
  | @degTwo n _ _ _ => exact Or.inr (Or.inl ⟨n, rfl⟩)
  | chooseDegThree _ _ _ => exact Or.inl rfl
  | chooseAny _ _ _ _ => exact Or.inl rfl
  | @cutSingle m _ _ => exact Or.inr (Or.inl ⟨m, rfl⟩)
  | @cutPair m k _ _ _ hkm _ _ =>
      exact Or.inr (Or.inr ⟨m, k, rfl, Ne.symm hkm⟩)

/-- **A counted execution of DOWN exists.**  DOWN has a legal execution that
cuts the whole molecule, and every piece it cuts is recorded with its
elementary type, because (MONO) for DOWN forces every cut atom to have degree
2, 3 or 4. -/
theorem downExists_countedRun (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (st : DownState M)
    (hinv : M.DownInvariant st) (hmono : M.MonoDownProperty st) :
    ∃ (fin : DownState M) (t f p : ℕ),
      M.DownCountedRun st fin t f p ∧ fin.remaining = ∅ := by
  classical
  generalize hmeasure : M.downMeasure st = fuel
  induction fuel using Nat.strong_induction_on generalizing st with
  | _ fuel ih =>
      by_cases hempty : st.remaining = ∅
      · exact ⟨st, 0, 0, 0, DownCountedRun.nil st, hempty⟩
      · obtain ⟨A, st', hstep⟩ := M.exists_downStep hacyclic st
          (Finset.nonempty_iff_ne_empty.mpr hempty)
        have hlt : M.downMeasure st' < fuel := by
          rw [← hmeasure]; exact hstep.downMeasure_lt hinv.focus_subset
        obtain ⟨fin, t, f, p, hrun, hfin⟩ :=
          ih (M.downMeasure st') hlt st' (hstep.downInvariant hinv)
            (M.monoDownProperty_step hpath hacyclic hreg htop hbottom hstep
              hinv hmono) rfl
        rcases M.downStep_cut_shape hstep with hA | ⟨n, hA⟩ |
          ⟨m, k, hA, hmk⟩
        · exact ⟨fin, t, f, p,
            DownCountedRun.bookkeeping hstep hA hrun, hfin⟩
        · have hn : n ∈ st.remaining :=
            M.downMem_remaining_of_mem_cut hstep hinv (by rw [hA]; simp)
          have hlow := M.two_le_degreeIn_of_monoDownProperty hpath hacyclic
            hreg htop hbottom hmono hn
          have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom
            st.remaining n
          rcases Nat.lt_or_ge (M.degreeIn st.remaining n) 3 with h3 | h3
          · have hdeg : M.degreeIn st.remaining n = 2 := by omega
            exact ⟨fin, t + 1, f, p,
              DownCountedRun.cutTwo hstep hA hdeg hrun, hfin⟩
          · rcases Nat.lt_or_ge (M.degreeIn st.remaining n) 4 with h4 | h4
            · have hdeg : M.degreeIn st.remaining n = 3 := by omega
              exact ⟨fin, t, f, p,
                DownCountedRun.cutThree hstep hA hdeg hrun, hfin⟩
            · have hdeg : M.degreeIn st.remaining n = 4 := by omega
              exact ⟨fin, t, f + 1, p,
                DownCountedRun.cutFour hstep hA hdeg hrun, hfin⟩
        · exact ⟨fin, t, f, p + 1,
            DownCountedRun.cutPair hstep hA hmk hrun, hfin⟩

/-! ## Proposition 12.2(3) for DOWN -/

/-- A counted execution of DOWN is in particular an execution counting its
`{4}` molecules. -/
theorem downTrace_of_countedRun (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    {st fin : DownState M} {t f p : ℕ}
    (hrun : M.DownCountedRun st fin t f p) : M.DownTrace st fin f := by
  classical
  induction hrun with
  | nil st => exact DownTrace.nil st
  | @bookkeeping st st' fin A t f p hstep hA _ ih =>
      refine DownTrace.consOther hstep ?_ ih
      rintro ⟨x, hx, _⟩
      rw [hA] at hx
      exact absurd hx.symm (Finset.singleton_ne_empty x)
  | @cutTwo st st' fin A t f p n hstep hA hdeg _ ih =>
      refine DownTrace.consOther hstep ?_ ih
      rintro ⟨x, hx, hdegx⟩
      have hxn : x = n := Finset.singleton_inj.mp (hx.symm.trans hA)
      rw [M.pieceDegree_eq_degreeIn hpath hreg (by rw [hx]; simp), hxn,
        hdeg] at hdegx
      omega
  | @cutThree st st' fin A t f p n hstep hA hdeg _ ih =>
      refine DownTrace.consOther hstep ?_ ih
      rintro ⟨x, hx, hdegx⟩
      have hxn : x = n := Finset.singleton_inj.mp (hx.symm.trans hA)
      rw [M.pieceDegree_eq_degreeIn hpath hreg (by rw [hx]; simp), hxn,
        hdeg] at hdegx
      omega
  | @cutFour st st' fin A t f p n hstep hA hdeg _ ih =>
      refine DownTrace.consFour hstep ⟨n, hA, ?_⟩ ih
      rw [M.pieceDegree_eq_degreeIn hpath hreg (by rw [hA]; simp)]
      exact hdeg
  | @cutPair st st' fin A t f p m k hstep hA hmk _ ih =>
      refine DownTrace.consOther hstep ?_ ih
      rintro ⟨x, hx, _⟩
      have hcard : A.card = 2 := by rw [hA]; exact Finset.card_pair hmk
      rw [hx, Finset.card_singleton] at hcard
      omega

/-- **Proposition 12.2(2) for a counted execution of DOWN.**  At most one
`{4}` molecule is produced. -/
theorem downCountFour_le_one (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hconn : M.IsOvConnected Finset.univ)
    {st fin : DownState M} {t f p : ℕ}
    (hrun : M.DownCountedRun st fin t f p) (hinv : M.DownInvariant st)
    (hmono : M.MonoDownProperty st) : f ≤ 1 :=
  M.downTrace_count_le_one hpath hacyclic hreg htop hbottom hconn
    (M.downTrace_of_countedRun hpath hreg hrun) hinv hmono

/-- **Proposition 12.2(2) for a counted execution of DOWN.**  A `{4}` molecule
is produced only from a full molecule. -/
theorem downIsFull_of_countFour_pos (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hconn : M.IsOvConnected Finset.univ)
    {st fin : DownState M} {t f p : ℕ}
    (hrun : M.DownCountedRun st fin t f p) :
    M.DownInvariant st → M.MonoDownProperty st → 0 < f → M.IsFull := by
  classical
  induction hrun with
  | nil _ => intro _ _ hf; omega
  | @bookkeeping st st' fin A t f p hstep _ _ ih =>
      intro hinv hmono hf
      exact ih (hstep.downInvariant hinv)
        (M.monoDownProperty_step hpath hacyclic hreg htop hbottom hstep hinv
          hmono) hf
  | @cutTwo st st' fin A t f p n hstep _ _ _ ih =>
      intro hinv hmono hf
      exact ih (hstep.downInvariant hinv)
        (M.monoDownProperty_step hpath hacyclic hreg htop hbottom hstep hinv
          hmono) hf
  | @cutThree st st' fin A t f p n hstep _ _ _ ih =>
      intro hinv hmono hf
      exact ih (hstep.downInvariant hinv)
        (M.monoDownProperty_step hpath hacyclic hreg htop hbottom hstep hinv
          hmono) hf
  | @cutFour st st' fin A t f p n hstep hA hdeg _ _ =>
      intro hinv hmono _
      refine M.downIsFull_of_pieceIsFour hpath hacyclic hreg htop hbottom hconn
        hstep hinv hmono ⟨n, hA, ?_⟩
      rw [M.pieceDegree_eq_degreeIn hpath hreg (by rw [hA]; simp)]
      exact hdeg
  | @cutPair st st' fin A t f p m k hstep _ _ _ ih =>
      intro hinv hmono hf
      exact ih (hstep.downInvariant hinv)
        (M.monoDownProperty_step hpath hacyclic hreg htop hbottom hstep hinv
          hmono) hf

/-- **Proposition 12.2(3) for DOWN, second half, in counting form.**  On a
tree with at most one degree-3 atom, every piece DOWN cuts is a `{3}` molecule
except for at most one `{4}` molecule: no `{2}` and no `{33}` molecule is
produced.

The hypothesis `htree` is the paper's "`|M| − #bond = 1`, with equality if and
only if `M` is a tree" for a connected molecule. -/
theorem downCounts_of_tree (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (h104 : M.NoTwoOvSegments) (hconn : M.IsOvConnected Finset.univ)
    (hcBottom : M.NoCBottomFixedEnd)
    (hne : (Finset.univ : Finset M.Atom).Nonempty) {fin : DownState M}
    {t f p : ℕ} (hrun : M.DownCountedRun (M.initialDownState) fin t f p)
    (hfin : fin.remaining = ∅)
    (hdeg : ∀ a : M.Atom, M.degreeIn Finset.univ a = 3 ∨
      M.degreeIn Finset.univ a = 4)
    (htree : ((Finset.univ : Finset M.Atom).card : ℤ) =
      (M.stateBondCount (Finset.univ : Finset M.Atom) : ℤ) + 1)
    (hthree : (M.degreeThreeAtoms (Finset.univ : Finset M.Atom)).card ≤ 1) :
    t = 0 ∧ p = 0 ∧ f ≤ 1 := by
  classical
  have hinv : M.DownInvariant (M.initialDownState) :=
    ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
      fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩
  have hmono := M.monoDownProperty_initialDownState hcBottom
  have hid := M.downIdentity_twelve_one_initial hpath hacyclic hreg h104 hrun
    hfin hdeg
  have hfle := M.downCountFour_le_one hpath hacyclic hreg htop hbottom hconn
    hrun hinv hmono
  rcases Nat.eq_zero_or_pos
    (M.degreeThreeAtoms (Finset.univ : Finset M.Atom)).card with hz | hpos
  · -- no degree-3 atom: the molecule is full and the run produces one {4}
    have hfull : M.IsFull :=
      (M.forall_degree_eq_four_iff_isFull hpath hacyclic htop hbottom).mp
        (fun a => by
          rw [← M.degreeIn_univ_eq_degree hpath hacyclic a]
          exact M.allDegreeFour_of_degreeThreeAtoms_empty hdeg hz a)
    have hone := M.downTrace_count_eq_one_of_isFull hpath hacyclic hreg htop
      hbottom hconn hfull hne hcBottom
      (M.downTrace_of_countedRun hpath hreg hrun) hfin
    rw [hz] at hid
    refine ⟨?_, ?_, by omega⟩ <;> omega
  · -- exactly one degree-3 atom: no {4} molecule is produced
    have hcard : (M.degreeThreeAtoms (Finset.univ : Finset M.Atom)).card = 1 :=
      by omega
    have hfzero : f = 0 := by
      by_contra hfne
      have hfull := M.downIsFull_of_countFour_pos hpath hacyclic hreg htop
        hbottom hconn hrun hinv hmono (Nat.pos_of_ne_zero hfne)
      obtain ⟨a, ha⟩ :=
        Finset.card_pos.mp (by rw [hcard]; omega :
          0 < (M.degreeThreeAtoms (Finset.univ : Finset M.Atom)).card)
      have h3 : M.degreeIn Finset.univ a = 3 := by
        unfold degreeThreeAtoms at ha
        exact (Finset.mem_filter.mp ha).2
      have h4 : M.degree a = 4 :=
        (M.forall_degree_eq_four_iff_isFull hpath hacyclic htop hbottom).mpr
          hfull a
      rw [M.degreeIn_univ_eq_degree hpath hacyclic a, h4] at h3
      omega
    rw [hcard, hfzero] at hid
    refine ⟨?_, ?_, by omega⟩ <;> omega

/-- **Proposition 12.2(3) for DOWN, first half, in counting form.**  If the
molecule carries a cycle, or at least two degree-3 atoms, then DOWN produces a
`{33}` molecule.

The hypotheses `hle` and `hcycle` are the paper's "`|M| − #bond ≤ 1`, with
equality if and only if `M` is a tree" for a connected molecule. -/
theorem downCountPair_pos (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (h104 : M.NoTwoOvSegments) (hconn : M.IsOvConnected Finset.univ)
    (hcBottom : M.NoCBottomFixedEnd)
    (hne : (Finset.univ : Finset M.Atom).Nonempty) {fin : DownState M}
    {t f p : ℕ} (hrun : M.DownCountedRun (M.initialDownState) fin t f p)
    (hfin : fin.remaining = ∅)
    (hdeg : ∀ a : M.Atom, M.degreeIn Finset.univ a = 3 ∨
      M.degreeIn Finset.univ a = 4)
    (hle : ((Finset.univ : Finset M.Atom).card : ℤ) ≤
      (M.stateBondCount (Finset.univ : Finset M.Atom) : ℤ) + 1)
    (hcycle : ((Finset.univ : Finset M.Atom).card : ℤ) ≤
        (M.stateBondCount (Finset.univ : Finset M.Atom) : ℤ) ∨
      2 ≤ (M.degreeThreeAtoms (Finset.univ : Finset M.Atom)).card) :
    1 ≤ p := by
  classical
  by_contra hp
  have hp0 : p = 0 := by omega
  have hinv : M.DownInvariant (M.initialDownState) :=
    ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
      fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩
  have hmono := M.monoDownProperty_initialDownState hcBottom
  have hall : M.AllDegreeAtLeastThree (M.initialDownState).remaining := by
    intro a _
    rcases hdeg a with h3 | h4
    · exact le_of_eq h3.symm
    · exact h4 ▸ (by omega)
  have ht0 : t = 0 := M.downCountTwo_eq_zero_of_countPair_eq_zero hpath
    hacyclic hreg htop hbottom h104 hrun hinv hall hp0
  have hid := M.downIdentity_twelve_one_initial hpath hacyclic hreg h104 hrun
    hfin hdeg
  rcases hcycle with hcyc | htwo
  · -- a cycle forces no degree-3 atom and no {4} molecule, contradicting (2)
    have hzero : (M.degreeThreeAtoms (Finset.univ : Finset M.Atom)).card = 0 ∧
        f = 0 := by
      constructor <;> omega
    have hfull : M.IsFull :=
      (M.forall_degree_eq_four_iff_isFull hpath hacyclic htop hbottom).mp
        (fun a => by
          rw [← M.degreeIn_univ_eq_degree hpath hacyclic a]
          exact M.allDegreeFour_of_degreeThreeAtoms_empty hdeg hzero.1 a)
    have hone := M.downTrace_count_eq_one_of_isFull hpath hacyclic hreg htop
      hbottom hconn hfull hne hcBottom
      (M.downTrace_of_countedRun hpath hreg hrun) hfin
    omega
  · omega

/-! ## Proposition 12.2(3) for DOWN, with the tree count discharged -/

/-- **Proposition 12.2(3) for DOWN, first half.**  If the molecule carries a
cycle, or at least two degree-3 atoms, then DOWN produces a `{33}`
molecule. -/
theorem downProposition1223_first (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hconn : M.IsOvConnected Finset.univ) (hcBottom : M.NoCBottomFixedEnd)
    (hne : (Finset.univ : Finset M.Atom).Nonempty) {fin : DownState M}
    {t f p : ℕ} (hrun : M.DownCountedRun (M.initialDownState) fin t f p)
    (hfin : fin.remaining = ∅)
    (hdeg : ∀ a : M.Atom, M.degreeIn Finset.univ a = 3 ∨
      M.degreeIn Finset.univ a = 4)
    (hcycle : ¬ M.IsTreeMolecule ∨
      2 ≤ (M.degreeThreeAtoms (Finset.univ : Finset M.Atom)).card) :
    1 ≤ p := by
  classical
  have hle := M.card_le_bondCount_add_one hpath hconn
  have hle' : ((Finset.univ : Finset M.Atom).card : ℤ) ≤
      (M.stateBondCount (Finset.univ : Finset M.Atom) : ℤ) + 1 := by
    exact_mod_cast hle
  refine M.downCountPair_pos hpath hacyclic hreg htop hbottom h104 hconn
    hcBottom hne hrun hfin hdeg hle' ?_
  rcases hcycle with hnotree | htwo
  · left
    have hiff := M.bondCount_add_one_eq_card_iff_isTree hpath hconn
    have hnEq : M.stateBondCount (Finset.univ : Finset M.Atom) + 1 ≠
        (Finset.univ : Finset M.Atom).card := fun hEq => hnotree (hiff.mp hEq)
    have hge : (Finset.univ : Finset M.Atom).card ≤
        M.stateBondCount (Finset.univ : Finset M.Atom) := by omega
    exact_mod_cast hge
  · exact Or.inr htwo

/-- **Proposition 12.2(3) for DOWN, second half.**  On a tree with at most one
degree-3 atom every piece DOWN cuts is a `{3}` molecule, except for at most one
`{4}` molecule. -/
theorem downProposition1223_second (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hconn : M.IsOvConnected Finset.univ) (hcBottom : M.NoCBottomFixedEnd)
    (hne : (Finset.univ : Finset M.Atom).Nonempty) {fin : DownState M}
    {t f p : ℕ} (hrun : M.DownCountedRun (M.initialDownState) fin t f p)
    (hfin : fin.remaining = ∅)
    (hdeg : ∀ a : M.Atom, M.degreeIn Finset.univ a = 3 ∨
      M.degreeIn Finset.univ a = 4)
    (htree : M.IsTreeMolecule)
    (hthree : (M.degreeThreeAtoms (Finset.univ : Finset M.Atom)).card ≤ 1) :
    t = 0 ∧ p = 0 ∧ f ≤ 1 := by
  classical
  have hEq := (M.bondCount_add_one_eq_card_iff_isTree hpath hconn).mpr htree
  have hEq' : ((Finset.univ : Finset M.Atom).card : ℤ) =
      (M.stateBondCount (Finset.univ : Finset M.Atom) : ℤ) + 1 := by
    exact_mod_cast hEq.symm
  exact M.downCounts_of_tree hpath hacyclic hreg htop hbottom h104 hconn
    hcBottom hne hrun hfin hdeg hEq' hthree

end RawIncidence

end Boltzmann.Molecule
