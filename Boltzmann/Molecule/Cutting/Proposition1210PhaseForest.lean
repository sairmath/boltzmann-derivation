module

public import Boltzmann.Molecule.Cutting.Proposition1210
public import Boltzmann.Molecule.Cutting.ToyRelativeSelection
public import Boltzmann.Molecule.Cutting.MultigraphCycle
public import Boltzmann.Combinatorics.FiniteMultigraphForestEmbedding
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Original UP phase carrier for Proposition 12.10

`UpState.focus` is the surviving part of the chosen descendant set.  The
history invariant below additionally retains the *original* set `Sq` at the
choice step.  Its run-indexed constructor is proved from legal UP steps; no
phase record is added as a hypothesis to Proposition 12.10.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Boltzmann.Combinatorics
noncomputable section
attribute [local instance] Classical.propDecidable

variable {M : RawIncidence}

universe u

/-- The two root-to-parent chains avoid a chosen parent-child edge.  This is
the local version of `ActualForestRootedBlocks`' bridge argument, used here on
the *induced up graph* rather than on an assumed global forest. -/
private theorem p1210_reachable_delete_edge_of_oriented_chain
    {V : Type u} (G : SimpleGraph V) (relation : V → V → Prop)
    (adjacent : ∀ {first last}, relation first last → G.Adj first last)
    (blocked other : V) {first last : V}
    (chain : Relation.ReflTransGen relation first last)
    (avoids : ¬ Relation.ReflTransGen relation blocked last) :
    (G.deleteEdges {s(other, blocked)}).Reachable first last := by
  induction chain using Relation.ReflTransGen.head_induction_on with
  | refl => exact SimpleGraph.Reachable.refl _
  | @head first next step suffix inductionHypothesis =>
      have notDeleted : s(first, next) ∉ ({s(other, blocked)} : Set (Sym2 V)) := by
        simp only [Set.mem_singleton_iff]
        intro equal
        rcases Sym2.eq_iff.mp equal with equal | equal
        · exact avoids (equal.2 ▸ suffix)
        · exact avoids (equal.1 ▸ Relation.ReflTransGen.head step suffix)
      exact (SimpleGraph.deleteEdges_adj.mpr ⟨adjacent step, notDeleted⟩).reachable.trans
        inductionHypothesis

private theorem p1210_parent_unique_of_common_oriented_root
    {V : Type u} (G : SimpleGraph V) (relation : V → V → Prop)
    (acyclic : ∀ vertex, ¬ Relation.TransGen relation vertex vertex)
    (adjacent : ∀ {first last}, relation first last → G.Adj first last)
    (forest : G.IsAcyclic) {root child first second : V}
    (firstPath : Relation.ReflTransGen relation root first)
    (secondPath : Relation.ReflTransGen relation root second)
    (firstParent : relation first child) (secondParent : relation second child) :
    first = second := by
  by_contra different
  have avoidsFirst : ¬ Relation.ReflTransGen relation child first := by
    intro back
    exact acyclic child (Relation.TransGen.tail' back firstParent)
  have avoidsSecond : ¬ Relation.ReflTransGen relation child second := by
    intro back
    exact acyclic child (Relation.TransGen.tail' back secondParent)
  have firstWalk := p1210_reachable_delete_edge_of_oriented_chain
    G relation adjacent child first firstPath avoidsFirst
  have secondWalk := p1210_reachable_delete_edge_of_oriented_chain
    G relation adjacent child first secondPath avoidsSecond
  have notDeleted : s(second, child) ∉ ({s(first, child)} : Set (Sym2 V)) := by
    simp only [Set.mem_singleton_iff]
    intro equal
    rcases Sym2.eq_iff.mp equal with equal | equal
    · exact different equal.1.symm
    · exact (adjacent firstParent).ne equal.2.symm
  have bridge := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp forest
    (adjacent firstParent)
  exact bridge ((firstWalk.symm.trans secondWalk).trans
    (SimpleGraph.deleteEdges_adj.mpr ⟨adjacent secondParent, notDeleted⟩).reachable)

/-- An induced multigraph forest excludes parallel bond *identities*. -/
private theorem p1210_forest_parallel_eq
    {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]
    {G : FiniteUndirectedMultigraph Vertex Edge} (hforest : G.IsForest)
    {e f : Edge} {x y : Vertex}
    (he : G.Connects e x y) (hf : G.Connects f x y) : e = f := by
  rcases mgcDepth_cases hforest he with ⟨heChild, heDepth⟩ | ⟨heChild, heDepth⟩
  · rcases mgcDepth_cases hforest hf with ⟨hfChild, hfDepth⟩ | ⟨_, hfDepth⟩
    · exact mgcForestChild_injective hforest (heChild.symm.trans hfChild)
    · omega
  · rcases mgcDepth_cases hforest hf with ⟨_, hfDepth⟩ | ⟨hfChild, hfDepth⟩
    · omega
    · exact mgcForestChild_injective hforest (heChild.symm.trans hfChild)

/-- Local copy of the ranked-cycle bridge used in
`Section15MaintrSelectedStateForest`: a literal multigraph forest has no
cycle in its auxiliary simple graph.  Keeping the copy here avoids importing
Section 15 back into Proposition 12.10. -/
private theorem p1210_simpleGraph_acyclic_of_ranked
    {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    (certificate : graph.RankedForestCertificate) :
    graph.simpleGraph.IsAcyclic := by
  classical
  intro start cycle hcycle
  have support : cycle.support.toFinset.Nonempty := by
    refine ⟨start, ?_⟩
    simp
  obtain ⟨highest, member, maximal⟩ :=
    cycle.support.toFinset.exists_max_image certificate.rank support
  have inSupport : highest ∈ cycle.support := by simpa using member
  let rotated := cycle.rotate highest inSupport
  have cyclic : rotated.IsCycle := hcycle.rotate inSupport
  have nonempty : ¬ rotated.Nil := cyclic.not_nil
  have firstAdjacent : graph.simpleGraph.Adj highest rotated.snd :=
    rotated.adj_snd nonempty
  have lastAdjacent : graph.simpleGraph.Adj rotated.penultimate highest :=
    rotated.adj_penultimate nonempty
  obtain ⟨_, firstEdge, firstConnects⟩ :=
    (graph.simpleGraph_adj highest rotated.snd).mp firstAdjacent
  obtain ⟨_, lastEdge, lastConnects⟩ :=
    (graph.simpleGraph_adj rotated.penultimate highest).mp lastAdjacent
  have secondSupport : rotated.snd ∈ cycle.support := by
    rw [← cycle.mem_support_rotate_iff highest inSupport]
    exact List.mem_of_mem_tail (rotated.snd_mem_tail_support nonempty)
  have lastSupport : rotated.penultimate ∈ cycle.support := by
    rw [← cycle.mem_support_rotate_iff highest inSupport]
    exact List.mem_of_mem_dropLast (rotated.penultimate_mem_dropLast_support nonempty)
  have secondMax : certificate.rank rotated.snd ≤ certificate.rank highest :=
    maximal _ (by simpa using secondSupport)
  have lastMax : certificate.rank rotated.penultimate ≤ certificate.rank highest :=
    maximal _ (by simpa using lastSupport)
  have firstChild : certificate.edgeChild firstEdge = highest := by
    rcases firstConnects.order_eq_or_swap (certificate.connects firstEdge) with
      same | swapped
    · have smaller := certificate.rank_decreases firstEdge
      rw [← same.1, ← same.2] at smaller
      exact False.elim ((not_lt_of_ge secondMax) smaller)
    · exact swapped.1.symm
  have lastChild : certificate.edgeChild lastEdge = highest := by
    rcases lastConnects.order_eq_or_swap (certificate.connects lastEdge) with
      same | swapped
    · exact same.2.symm
    · have smaller := certificate.rank_decreases lastEdge
      rw [← swapped.2, ← swapped.1] at smaller
      exact False.elim ((not_lt_of_ge lastMax) smaller)
  have sameEdge : firstEdge = lastEdge :=
    certificate.edgeChild_injective (firstChild.trans lastChild.symm)
  have endpoints : Sym2.mk highest rotated.snd =
      Sym2.mk rotated.penultimate highest :=
    firstConnects.symm.trans (sameEdge ▸ lastConnects)
  rcases Sym2.eq_iff.mp endpoints with same | swapped
  · exact lastAdjacent.ne same.1.symm
  · exact cyclic.snd_ne_penultimate swapped.2

/-- The *actual* Proposition 12.10 forest hypothesis gives an acyclic simple
bond graph on `up`; no new forest premise is introduced. -/
theorem p1210_up_multigraph_forest
    {hbond : M.BondOrientationWellFormed} {up down : Finset M.Atom}
    (h : M.p1210Hypotheses hbond up down) :
    (M.inducedBondMultigraph hbond up).IsForest := by
  let graph := M.inducedBondMultigraph hbond up
  apply graph.circuitRank_eq_zero_iff_isForest.mp
  rw [M.inducedBondMultigraph_circuitRank_eq_recollisionNumber]
  exact h.split.upIsForest

theorem p1210_up_simpleGraph_acyclic
    {hbond : M.BondOrientationWellFormed} {up down : Finset M.Atom}
    (h : M.p1210Hypotheses hbond up down) :
    (M.bondSimpleGraph up).IsAcyclic := by
  let graph := M.inducedBondMultigraph hbond up
  have hforest : graph.IsForest := M.p1210_up_multigraph_forest h
  have same : graph.simpleGraph = M.bondSimpleGraph up := by
    ext a b
    simp only [graph, FiniteUndirectedMultigraph.simpleGraph_adj,
      M.inducedBondMultigraph_adjacent_iff, M.bondSimpleGraph_adj]
  rw [← same]
  exact p1210_simpleGraph_acyclic_of_ranked graph
    (graph.rankedForestCertificateOfForest hforest)

/-- The actual UP history remembers the original `Sq`, including atoms cut
during this phase.  The final focus is exactly its surviving intersection. -/
structure p1210PhaseHistory (M : RawIncidence)
    (initial current : UpState M) : Prop where
  reach : M.UpRun initial current
  phase : current.focus = ∅ ∨
    ∃ (choice : UpState M) (q : M.Atom) (Sq : Finset M.Atom),
      M.UpRun initial choice ∧
      choice.focus = ∅ ∧
      Sq = M.descendantsIn choice.remaining q ∧
      M.UpStep choice ∅ ⟨choice.remaining, Sq, {q}⟩ ∧
      M.UpRun ⟨choice.remaining, Sq, {q}⟩ current ∧
      current.anchor = {q} ∧
      current.focus = Sq ∩ current.remaining

/-- A legal UP step transports the original phase set.  A choice creates a
new `Sq`; a cut intersects the remembered `Sq` with its new remaining set. -/
theorem p1210PhaseHistory.step {initial st st' : UpState M}
    {A : Finset M.Atom} (hist : M.p1210PhaseHistory initial st)
    (hstep : M.UpStep st A st') : M.p1210PhaseHistory initial st' := by
  classical
  have hreach' : M.UpRun initial st' :=
    M.p1210_upRun_trans hist.reach (M.p1210_upRun_of_step hstep)
  refine ⟨hreach', ?_⟩
  cases hstep with
  | degTwo _ _ _ =>
      exact Or.inl rfl
  | @chooseDegThree n hfocus hnoTwo hlow =>
      refine Or.inr ⟨st, n, M.descendantsIn st.remaining n,
        hist.reach, hfocus, rfl,
        UpStep.chooseDegThree hfocus hnoTwo hlow, UpRun.nil _, rfl, ?_⟩
      exact (Finset.inter_eq_left.mpr (M.descendantsIn_subset st.remaining n)).symm
  | @chooseAny n hfocus hnoTwo hnoThree hlow =>
      refine Or.inr ⟨st, n, M.descendantsIn st.remaining n,
        hist.reach, hfocus, rfl,
        UpStep.chooseAny hfocus hnoTwo hnoThree hlow, UpRun.nil _, rfl, ?_⟩
      exact (Finset.inter_eq_left.mpr (M.descendantsIn_subset st.remaining n)).symm
  | @cutSingle m hhigh hnoPair =>
      rcases hist.phase with hempty |
        ⟨choice, q, Sq, hprefix, hchoiceEmpty, hSq, hselect, hsuffix,
          hanchor, hfocus⟩
      · exact False.elim (Finset.notMem_empty m (hempty ▸ hhigh.1))
      · refine Or.inr ⟨choice, q, Sq, hprefix, hchoiceEmpty, hSq, hselect,
          M.p1210_upRun_trans hsuffix
            (M.p1210_upRun_of_step (UpStep.cutSingle hhigh hnoPair)),
          hanchor, ?_⟩
        rw [hfocus]
        ext x
        simp only [Finset.mem_erase, Finset.mem_inter]
        tauto
  | @cutPair m k hhigh hdeg hk hne hkdeg hov =>
      rcases hist.phase with hempty |
        ⟨choice, q, Sq, hprefix, hchoiceEmpty, hSq, hselect, hsuffix,
          hanchor, hfocus⟩
      · exact False.elim (Finset.notMem_empty m (hempty ▸ hhigh.1))
      · refine Or.inr ⟨choice, q, Sq, hprefix, hchoiceEmpty, hSq, hselect,
          M.p1210_upRun_trans hsuffix
            (M.p1210_upRun_of_step
              (UpStep.cutPair hhigh hdeg hk hne hkdeg hov)),
          hanchor, ?_⟩
        rw [hfocus]
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_inter]
        tauto

/-- The phase history above is produced at every state of the actual
numbered UP run.  In particular no additional `Sq` assumption is needed. -/
theorem p1210Run.phaseHistory (R : M.p1210Run) {i : ℕ}
    (hi : i ≤ R.length) :
    M.p1210PhaseHistory (M.initialUpState) (R.state i) := by
  have aux : ∀ j : ℕ, j ≤ R.length →
      M.p1210PhaseHistory (M.initialUpState) (R.state j) := by
    intro j
    induction j with
    | zero =>
        intro _
        rw [R.start]
        exact ⟨UpRun.nil _, Or.inl rfl⟩
    | succ j ih =>
        intro hj
        exact p1210PhaseHistory.step (ih (by omega))
          (R.isStep j (by omega))
  exact aux i hi

/-- Extract the genuine choice state and original `Sq` when a run is inside
a phase. -/
theorem p1210Run.exists_original_phase_Sq (R : M.p1210Run) {i : ℕ}
    (hi : i ≤ R.length) (hfocus : (R.state i).focus.Nonempty) :
    ∃ (choice : UpState M) (q : M.Atom) (Sq : Finset M.Atom),
      M.UpRun (M.initialUpState) choice ∧
      choice.focus = ∅ ∧
      Sq = M.descendantsIn choice.remaining q ∧
      M.UpStep choice ∅ ⟨choice.remaining, Sq, {q}⟩ ∧
      M.UpRun ⟨choice.remaining, Sq, {q}⟩ (R.state i) ∧
      (R.state i).anchor = {q} ∧
      (R.state i).focus = Sq ∩ (R.state i).remaining := by
  rcases (R.phaseHistory hi).phase with hempty | hphase
  · exact False.elim (Finset.nonempty_iff_ne_empty.mp hfocus hempty)
  · exact hphase

/-- A surviving atom of the original `Sq` prevents the run from leaving its
phase.  Hence the original carrier continues to satisfy
`focus = Sq ∩ remaining` at every intermediate state, not just the final
one.  A choice or degree-two step would require empty focus and is excluded
by that surviving atom. -/
theorem p1210_phase_focus_eq_inter_of_survivor
    (Sq : Finset M.Atom) {p : M.Atom} (hpSq : p ∈ Sq)
    {start fin : UpState M} (hrun : M.UpRun start fin) :
    start.focus = Sq ∩ start.remaining → p ∈ fin.remaining →
      fin.focus = Sq ∩ fin.remaining := by
  classical
  induction hrun with
  | nil _ =>
      intro hstart _
      exact hstart
  | @cons st st' fin A hstep hrest ih =>
      intro hfocus hpFinal
      have hpState : p ∈ st.remaining :=
        M.upRun_remaining_subset (UpRun.cons hstep hrest) hpFinal
      have hpFocus : p ∈ st.focus := by
        rw [hfocus]
        exact Finset.mem_inter.mpr ⟨hpSq, hpState⟩
      have hfocus' : st'.focus = Sq ∩ st'.remaining := by
        cases hstep with
        | degTwo hempty _ _ =>
            exact False.elim (Finset.notMem_empty p (hempty ▸ hpFocus))
        | chooseDegThree hempty _ _ =>
            exact False.elim (Finset.notMem_empty p (hempty ▸ hpFocus))
        | chooseAny hempty _ _ _ =>
            exact False.elim (Finset.notMem_empty p (hempty ▸ hpFocus))
        | cutSingle _ _ =>
            rw [hfocus]
            ext x
            simp only [Finset.mem_erase, Finset.mem_inter]
            tauto
        | cutPair _ _ _ _ _ _ =>
            rw [hfocus]
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_inter]
            tauto
      exact ih hfocus' hpFinal

/-- The existing `exists_creating_step` also has a useful prefix: the step
creating a fixed end lies *inside* the specified execution. -/
theorem p1210_exists_creating_step_between {start fin : UpState M}
    (hrun : M.UpRun start fin) {r : M.Port}
    : M.portForm start.remaining r ≠ .nonemptyEnd .fixed →
      M.portForm fin.remaining r = .nonemptyEnd .fixed →
    ∃ (before : UpState M) (A : Finset M.Atom) (after : UpState M)
        (b : M.Atom),
      M.UpRun start before ∧ M.UpStep before A after ∧ b ∈ A ∧
      M.portForm before.remaining r ≠ .nonemptyEnd .fixed ∧
      M.portForm after.remaining r = .nonemptyEnd .fixed ∧
      b ∈ M.segmentAtoms (M.portEdge r) ∧
      M.SegmentIntact before.remaining (M.portEdge r) ∧
      M.UpRun after fin := by
  classical
  induction hrun with
  | nil state =>
      intro hstart hfinal
      exact False.elim (hstart hfinal)
  | @cons state next fin A hstep hrest ih =>
      intro hstart hfinal
      by_cases hnow : M.portForm next.remaining r = .nonemptyEnd .fixed
      · have hmem : r ∈ M.newlyFixedPortsAt state.remaining next.remaining
            (M.portAtom r) :=
          (M.mem_newlyFixedPortsAt _ _ _ _).mpr ⟨rfl, hstart, hnow⟩
        obtain ⟨hintact, _, b, hbSegment, hbState, hbNext⟩ :=
          M.exists_cut_atom_of_mem_newlyFixedPortsAt hstep.remaining_subset hmem
        exact ⟨state, A, next, b, UpRun.nil _, hstep,
          M.mem_cut_of_mem_sdiff hstep hbState hbNext,
          hstart, hnow, hbSegment, hintact, hrest⟩
      · obtain ⟨before, B, after, b, hprefix, hcreating, hbB, hbefore,
          hafter, hbSegment, hintact, hsuffix⟩ := ih hnow hfinal
        exact ⟨before, B, after, b, UpRun.cons hstep hprefix,
          hcreating, hbB, hbefore, hafter, hbSegment, hintact, hsuffix⟩

/-- At a creating cut within a phase, the top segment meets an atom of the
*original* `Sq` that is cut by that step and lies above the surviving C-atom.
For a pair cut whose second atom is outside `Sq`, Remark 8.7(ii) puts the
highest focus atom of the pair on the same segment. -/
theorem p1210_phase_cut_top_segment_hits_original_Sq
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    (S₀ Sq : Finset M.Atom) (q : M.Atom)
    (hSq : Sq = M.descendantsIn S₀ q)
    {st st' : UpState M} {A : Finset M.Atom}
    (hstep : M.UpStep st A st') (hmono : M.MonoProperty st)
    (hremain : st.remaining ⊆ S₀)
    (hfocus : st.focus = Sq ∩ st.remaining)
    {p b : M.Atom} {r : M.Port}
    (hpSq : p ∈ Sq) (hpAfter : p ∈ st'.remaining)
    (hrAtom : M.portAtom r = p) (hrSide : M.portSide r = .top)
    (hC : M.atomKind p = .C)
    (hbA : b ∈ A) (hovb : M.OvParentIn st.remaining b p)
    (hbSegment : b ∈ M.segmentAtoms (M.portEdge r))
    (hintact : M.SegmentIntact st.remaining (M.portEdge r))
    (hsees : M.SeesAtom r b) :
    ∃ a : M.Atom, a ∈ Sq ∧ a ∈ A ∧
      a ∈ M.segmentAtoms (M.portEdge r) ∧ M.Precedes p a := by
  classical
  have hpBefore : p ∈ st.remaining := hstep.remaining_subset hpAfter
  have hpFocus : p ∈ st.focus := by
    rw [hfocus]
    exact Finset.mem_inter.mpr ⟨hpSq, hpBefore⟩
  have hCport : M.atomKind (M.portAtom r) = .C := by
    simpa only [hrAtom] using hC
  cases hstep with
  | degTwo hempty _ _ =>
      exact False.elim (Finset.notMem_empty p (hempty ▸ hpFocus))
  | chooseDegThree hempty _ _ =>
      exact False.elim (Finset.notMem_empty p (hempty ▸ hpFocus))
  | chooseAny hempty _ _ _ =>
      exact False.elim (Finset.notMem_empty p (hempty ▸ hpFocus))
  | @cutSingle m hhigh _ =>
      have hbm : b = m := by simpa only [Finset.mem_singleton] using hbA
      subst b
      have hmSq : m ∈ Sq :=
        (Finset.mem_inter.mp (hfocus ▸ hhigh.1)).1
      exact ⟨m, hmSq, by simp, hbSegment,
        M.precedes_of_ovParent hpath (M.ovParent_of_ovParentIn hovb)⟩
  | @cutPair m k hhigh _ hk _ hkdeg hov =>
      have hmSq : m ∈ Sq :=
        (Finset.mem_inter.mp (hfocus ▸ hhigh.1)).1
      have hbmk : b = m ∨ b = k := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hbA
      rcases hbmk with hbm | hbk
      · subst b
        exact ⟨m, hmSq, by simp, hbSegment,
          M.precedes_of_ovParent hpath (M.ovParent_of_ovParentIn hovb)⟩
      · subst b
        rcases hov with hkm | hmk
        · have hkNotFocus : k ∉ st.focus := by
            intro hkFocus
            exact hhigh.2 k hkFocus
              (M.precedes_of_ovParent hpath (M.ovParent_of_ovParentIn hkm))
          have hkOutside : k ∈ st.remaining \ (st.focus \ st.anchor) :=
            Finset.mem_sdiff.mpr ⟨hk, fun hmem =>
              hkNotFocus (Finset.mem_sdiff.mp hmem).1⟩
          have hCk : M.atomKind k = .C → ∀ port : M.Port,
              M.portAtom port = k → M.portSide port = .top →
              M.portForm st.remaining port ≠ .nonemptyEnd .fixed := by
            intro hkind port hpAtom hpSide
            exact hmono.2 port (hpAtom ▸ hkOutside)
              (hpAtom ▸ hkind) hpSide
          have hpNeK : k ≠ p := by
            intro heq
            exact (Finset.mem_sdiff.mp hpAfter).2 (by simp [heq])
          have hpNeM : m ≠ p := by
            intro heq
            exact (Finset.mem_sdiff.mp hpAfter).2 (by simp [heq])
          have hmSegment : m ∈ M.segmentAtoms (M.portEdge r) :=
            M.mem_segmentAtoms_of_two_ovChildIn hpath hreg htop hbottom
              hk hkdeg hCk hrAtom hrSide hintact hsees hpNeK hkm
          have hmprec : M.Precedes p m := by
            have hseen := M.seesAtom_of_cAtom_top hpath hrSide hCport
              hmSegment (by simpa only [hrAtom] using hpNeM)
            simpa only [hrAtom] using
              M.precedes_of_ovParent hpath
                (M.ovParent_of_seesAtom_top hrSide hseen)
          exact ⟨m, hmSq, by simp, hmSegment, hmprec⟩
        · have hmDesc : m ∈ M.descendantsIn S₀ q := hSq ▸ hmSq
          have hkDesc : k ∈ M.descendantsIn S₀ q :=
            (M.mem_descendantsIn_of_ovParent hpath hacyclic hmDesc
              (M.ovParent_of_ovParentIn hmk) (hremain hk)).1
          have hkSq : k ∈ Sq := by rw [hSq]; exact hkDesc
          exact ⟨k, hkSq, by simp, hbSegment,
            M.precedes_of_ovParent hpath (M.ovParent_of_ovParentIn hovb)⟩

/-- A choice-time `Sq` atom above `p` on one top maximal segment forces the
*direct* bond parent at `p` on that same port to lie in `Sq`.  The zero-serial
case uses that atom itself; the positive-serial case uses the first O-atom.
The creating step's intactness places the direct parent in the original
choice-time remaining set. -/
theorem p1210_direct_parent_in_original_Sq_of_segment_ancestor
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (S₀ Sq S : Finset M.Atom) (q : M.Atom)
    (hSq : Sq = M.descendantsIn S₀ q)
    (hsub : S ⊆ S₀)
    {p a : M.Atom} {r : M.Port}
    (haSq : a ∈ Sq) (haSegment : a ∈ M.segmentAtoms (M.portEdge r))
    (haPrec : M.Precedes p a)
    (hintact : M.SegmentIntact S (M.portEdge r))
    (hrAtom : M.portAtom r = p) (hrSide : M.portSide r = .top)
    (hC : M.atomKind p = .C) :
    ∃ b : M.Atom, b ∈ Sq ∧ M.ParentVia (M.portEdge r) b p := by
  have haNe : a ≠ p := by
    intro heq
    subst a
    exact hacyclic p haPrec
  have hCport : M.atomKind (M.portAtom r) = .C := by
    simpa only [hrAtom] using hC
  have hseen : M.SeesAtom r a :=
    M.seesAtom_of_cAtom_top hpath hrSide hCport haSegment
      (by simpa only [hrAtom] using haNe)
  have hpEdge : M.EdgeAtAtomOnSide p .top (M.portEdge r) :=
    (M.edgeAtAtomOnSide_iff p .top (M.portEdge r)).mpr
      ⟨r, hrAtom, hrSide, rfl⟩
  rcases hseen with ⟨hbottom, _⟩ | ⟨_, upper, hupper, hchain⟩
  · exact False.elim (by rw [hrSide] at hbottom; cases hbottom)
  rcases Relation.ReflTransGen.cases_head hchain with heq |
    ⟨next, hstep, hsuffix⟩
  · have hupperAt : M.EdgeAtAtomOnSide a .bottom (M.portEdge r) := by
      simpa only [heq] using hupper
    exact ⟨a, haSq,
      M.parentVia_of_edgeAtAtomOnSide hpath hupperAt hpEdge⟩
  · obtain ⟨o, _hO, hserial⟩ := hstep
    have hparentVia : M.ParentVia (M.portEdge r) o p :=
      M.parentVia_of_edgeAtAtomOnSide hpath hserial.1 hpEdge
    obtain ⟨s, hsAtom, _, hsEdge⟩ :=
      M.exists_port_of_edgeAtAtomOnSide hserial.1
    have hoSegment : o ∈ M.segmentAtoms (M.portEdge r) := by
      simpa only [hsAtom, hsEdge] using M.portAtom_mem_segmentAtoms s
    have hoS₀ : o ∈ S₀ := hsub (hintact hoSegment)
    have haDesc : a ∈ M.descendantsIn S₀ q := hSq ▸ haSq
    have hoPrec : M.Precedes o a :=
      M.precedes_of_chain hpath hserial.2.1 hsuffix hupper
    have hoDesc : o ∈ M.descendantsIn S₀ q :=
      (M.mem_descendantsIn_of_precedes hacyclic haDesc hoPrec hoS₀).1
    have hoSq : o ∈ Sq := by rw [hSq]; exact hoDesc
    exact ⟨o, hoSq, hparentVia⟩

/-- Parent-closedness of `up` restricts every original parent chain whose
endpoint lies in `up` to the induced up graph. -/
theorem p1210_reflTransGen_parent_within_up
    {hbond : M.BondOrientationWellFormed} {up down : Finset M.Atom}
    (hsplit : M.UpDownSplit hbond up down)
    {a b : M.Atom} (chain : Relation.ReflTransGen M.Parent a b) :
    ∀ (ha : a ∈ up) (hb : b ∈ up),
      Relation.ReflTransGen
        (fun x y : M.AtomIn up => M.Parent x.1 y.1)
        ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction chain with
  | refl =>
      intro ha hb
      exact Relation.ReflTransGen.refl
  | @tail c b chain step ih =>
      intro ha hb
      have hc : c ∈ up := hsplit.parent_mem_up hb step
      exact (ih ha hc).tail step

/-- The original phase `Sq`, including atoms already cut in that phase, has
at most one direct parent bond at an up-atom.  The root-to-parent paths lie in
`up`, and the literal induced multigraph forest also rules out parallel bond
identities after the parents are identified. -/
theorem p1210_oneParentBondIn_original_Sq
    {hbond : M.BondOrientationWellFormed} {up down : Finset M.Atom}
    (h : M.p1210Hypotheses hbond up down)
    (S₀ Sq : Finset M.Atom) (q : M.Atom)
    (hSq : Sq = M.descendantsIn S₀ q)
    {p b c : M.Atom} {e f : M.Edge}
    (hpUp : p ∈ up) (hpSq : p ∈ Sq)
    (hbSq : b ∈ Sq) (hcSq : c ∈ Sq)
    (he : M.ParentVia e b p) (hf : M.ParentVia f c p) : e = f := by
  classical
  have hbUp : b ∈ up := h.split.parent_mem_up hpUp ⟨e, he⟩
  have hcUp : c ∈ up := h.split.parent_mem_up hpUp ⟨f, hf⟩
  have hqUp : q ∈ up := by
    rcases ((M.mem_descendantsIn S₀ q p).mp (hSq ▸ hpSq)).2 with hpq | hpq
    · exact hpq ▸ hpUp
    · exact h.split.mem_up_of_precedes hpq hpUp
  have hbPath : Relation.ReflTransGen M.Parent q b :=
    ((M.toy_mem_descendantsIn_iff S₀ q b).mp (hSq ▸ hbSq)).2
  have hcPath : Relation.ReflTransGen M.Parent q c :=
    ((M.toy_mem_descendantsIn_iff S₀ q c).mp (hSq ▸ hcSq)).2
  have hacyclicUp : ∀ atom : M.AtomIn up,
      ¬ Relation.TransGen
        (fun x y : M.AtomIn up => M.Parent x.1 y.1) atom atom := by
    intro atom cycle
    exact h.acyclic atom.1
      (cycle.lift Subtype.val (fun _ _ parent => parent))
  have hadjacent : ∀ {x y : M.AtomIn up}, M.Parent x.1 y.1 →
      (M.bondSimpleGraph up).Adj x y := by
    intro x y hparent
    exact (M.bondSimpleGraph_adj up x y).mpr
      ⟨fun equal => h.acyclic.parent_ne hparent (congrArg Subtype.val equal),
        Or.inl hparent⟩
  have hbc : b = c := congrArg Subtype.val
    (p1210_parent_unique_of_common_oriented_root
      (M.bondSimpleGraph up)
      (fun x y : M.AtomIn up => M.Parent x.1 y.1)
      hacyclicUp hadjacent (M.p1210_up_simpleGraph_acyclic h)
      (root := ⟨q, hqUp⟩) (child := ⟨p, hpUp⟩)
      (first := ⟨b, hbUp⟩) (second := ⟨c, hcUp⟩)
      (M.p1210_reflTransGen_parent_within_up h.split hbPath hqUp hbUp)
      (M.p1210_reflTransGen_parent_within_up h.split hcPath hqUp hcUp)
      ⟨e, he⟩ ⟨f, hf⟩)
  subst c
  let firstBond : M.BondEdge := ⟨e, he.1⟩
  let secondBond : M.BondEdge := ⟨f, hf.1⟩
  have hfirstMem : firstBond ∈ M.bondsWithin hbond up := by
    rw [M.mem_bondsWithin]
    exact ⟨(hbond.eq_parentAtom_of_parentVia he) ▸ hbUp,
      (hbond.eq_childAtom_of_parentVia he) ▸ hpUp⟩
  have hsecondMem : secondBond ∈ M.bondsWithin hbond up := by
    rw [M.mem_bondsWithin]
    exact ⟨(hbond.eq_parentAtom_of_parentVia hf) ▸ hbUp,
      (hbond.eq_childAtom_of_parentVia hf) ▸ hpUp⟩
  let first : M.BondIn hbond up := ⟨firstBond, hfirstMem⟩
  let second : M.BondIn hbond up := ⟨secondBond, hsecondMem⟩
  let parent : M.AtomIn up := ⟨b, hbUp⟩
  let child : M.AtomIn up := ⟨p, hpUp⟩
  have hfirstConnects :
      (M.inducedBondMultigraph hbond up).Connects first parent child :=
    (M.inducedBondMultigraph_connects_iff hbond up first parent child).mpr
      (Or.inl ⟨(hbond.eq_parentAtom_of_parentVia he).symm,
        (hbond.eq_childAtom_of_parentVia he).symm⟩)
  have hsecondConnects :
      (M.inducedBondMultigraph hbond up).Connects second parent child :=
    (M.inducedBondMultigraph_connects_iff hbond up second parent child).mpr
      (Or.inl ⟨(hbond.eq_parentAtom_of_parentVia hf).symm,
        (hbond.eq_childAtom_of_parentVia hf).symm⟩)
  have hsame := p1210_forest_parallel_eq (M.p1210_up_multigraph_forest h)
    hfirstConnects hsecondConnects
  exact congrArg (fun bond : M.BondIn hbond up => bond.1.1) hsame

/-- Every fixed top port at a surviving C-atom in a real UP phase has an
actual creating cut inside that phase, on the port's maximal ov-segment.
The original `Sq` is the one chosen by UP, not an added hypothesis. -/
theorem p1210Run.fixed_top_has_phase_creating_step
    {hbond : M.BondOrientationWellFormed} {up down : Finset M.Atom}
    (h : M.p1210Hypotheses hbond up down) (R : M.p1210Run)
    {i : ℕ} (hi : i ≤ R.length) {p : M.Atom} {r : M.Port}
    (hpFocus : p ∈ (R.state i).focus) (hC : M.atomKind p = .C)
    (hrTop : r ∈ M.topPortsAt p)
    (hrFixed : r ∈ M.fixedPortsIn (R.state i).remaining p) :
    ∃ (choice : UpState M) (q : M.Atom) (Sq : Finset M.Atom),
      M.UpRun (M.initialUpState) choice ∧
      choice.focus = ∅ ∧
      Sq = M.descendantsIn choice.remaining q ∧
      M.UpStep choice ∅ ⟨choice.remaining, Sq, {q}⟩ ∧
      p ∈ Sq ∧
      ∃ (before : UpState M) (A : Finset M.Atom) (after : UpState M)
          (b : M.Atom),
        M.UpRun ⟨choice.remaining, Sq, {q}⟩ before ∧
        before.focus = Sq ∩ before.remaining ∧
        M.UpStep before A after ∧ b ∈ A ∧
        M.OvParentIn before.remaining b p ∧
        b ∈ M.segmentAtoms (M.portEdge r) ∧
        M.SegmentIntact before.remaining (M.portEdge r) ∧
        M.SeesAtom r b ∧
        M.UpRun after (R.state i) := by
  classical
  obtain ⟨choice, q, Sq, hprefix, hchoiceEmpty, hSq, hselect, hsuffix,
    _hanchor, hfocusEq⟩ := R.exists_original_phase_Sq hi ⟨p, hpFocus⟩
  have hpSq : p ∈ Sq := (Finset.mem_inter.mp (hfocusEq ▸ hpFocus)).1
  have hpChoiceRem : p ∈ choice.remaining := by
    apply M.descendantsIn_subset choice.remaining q
    exact hSq ▸ hpSq
  have hrAtom : M.portAtom r = p := (M.mem_topPortsAt p r).mp hrTop |>.1
  have hrSide : M.portSide r = .top := (M.mem_topPortsAt p r).mp hrTop |>.2
  have hmonoChoice : M.MonoProperty choice :=
    (M.upRun_invariants h.linePath h.acyclic h.regular h.topPorts
      h.bottomPorts hprefix (M.p1210_upInvariant_initialUpState)
      (M.monoProperty_initialUpState
        (M.p1210_noCTopFixedEnd_of_isFull h.split.full))).2
  have hpOutside : M.portAtom r ∈
      choice.remaining \ (choice.focus \ choice.anchor) := by
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · simpa only [hrAtom] using hpChoiceRem
    · simp [hchoiceEmpty]
  have hnotFixed :
      M.portForm choice.remaining r ≠ .nonemptyEnd .fixed :=
    hmonoChoice.2 r hpOutside (by simpa only [hrAtom] using hC) hrSide
  have hfinalFixed :
      M.portForm (R.state i).remaining r = .nonemptyEnd .fixed :=
    ((M.mem_fixedPortsIn (R.state i).remaining p r).mp hrFixed).2
  obtain ⟨before, A, after, _b, hbefore, hstep, _hbA, hbeforeNoFixed,
    hafterFixed, _hbSegment, _hintact, hafter⟩ :=
    M.p1210_exists_creating_step_between hsuffix hnotFixed hfinalFixed
  have hpFinalRem : p ∈ (R.state i).remaining :=
    (R.invariants h.linePath h.acyclic h.regular h.topPorts h.bottomPorts
      (M.p1210_noCTopFixedEnd_of_isFull h.split.full) hi).1.focus_subset hpFocus
  have hpAfterRem : M.portAtom r ∈ after.remaining := by
    simpa only [hrAtom] using M.upRun_remaining_subset hafter hpFinalRem
  have hpBeforeRem : p ∈ before.remaining := by
    apply hstep.remaining_subset
    simpa only [hrAtom] using hpAfterRem
  have hstartFocus : Sq = Sq ∩ choice.remaining := by
    rw [hSq]
    exact (Finset.inter_eq_left.mpr
      (M.descendantsIn_subset choice.remaining q)).symm
  have hbeforeFocus : before.focus = Sq ∩ before.remaining :=
    M.p1210_phase_focus_eq_inter_of_survivor Sq hpSq hbefore
      hstartFocus hpBeforeRem
  obtain ⟨b, hbBefore, hbNotAfter, hov, hintact, hbSegment, hsees⟩ :=
    M.exists_cut_ovParent_of_newlyFixed_top h.linePath
      hstep.remaining_subset (by simpa only [hrAtom] using hC) hrSide
      hpAfterRem hbeforeNoFixed hafterFixed
  have hbA : b ∈ A := M.mem_cut_of_mem_sdiff hstep hbBefore hbNotAfter
  have hovp : M.OvParentIn before.remaining b p := by
    simpa only [hrAtom] using hov
  exact ⟨choice, q, Sq, hprefix, hchoiceEmpty, hSq, hselect, hpSq,
    before, A, after, b, hbefore, hbeforeFocus, hstep, hbA, hovp, hbSegment,
    hintact, hsees, hafter⟩

/-- One *common* original phase set works for every currently fixed top port
of a surviving C-atom.  Each port has an actual creating UP cut with an
ancestor in that original `Sq` on its maximal ov-segment.  This is the
history/geometry input for the remaining up-forest uniqueness argument. -/
theorem p1210Run.exists_phase_with_fixed_top_Sq_ancestors
    {hbond : M.BondOrientationWellFormed} {up down : Finset M.Atom}
    (h : M.p1210Hypotheses hbond up down) (R : M.p1210Run)
    {i : ℕ} (hi : i ≤ R.length) {p : M.Atom}
    (hpFocus : p ∈ (R.state i).focus) (hC : M.atomKind p = .C) :
    ∃ (choice : UpState M) (q : M.Atom) (Sq : Finset M.Atom),
      M.UpRun (M.initialUpState) choice ∧
      Sq = M.descendantsIn choice.remaining q ∧
      M.UpStep choice ∅ ⟨choice.remaining, Sq, {q}⟩ ∧
      p ∈ Sq ∧
      ∀ r ∈ M.fixedPortsIn (R.state i).remaining p ∩ M.topPortsAt p,
        ∃ (before : UpState M) (A : Finset M.Atom) (after : UpState M)
            (a : M.Atom),
          M.UpRun ⟨choice.remaining, Sq, {q}⟩ before ∧
          M.UpStep before A after ∧
          M.UpRun after (R.state i) ∧
          before.remaining ⊆ choice.remaining ∧
          M.SegmentIntact before.remaining (M.portEdge r) ∧
          a ∈ Sq ∧ a ∈ A ∧
          a ∈ M.segmentAtoms (M.portEdge r) ∧ M.Precedes p a := by
  classical
  obtain ⟨choice, q, Sq, hprefix, hchoiceEmpty, hSq, hselect, hsuffix,
    _hanchor, hfocusEq⟩ := R.exists_original_phase_Sq hi ⟨p, hpFocus⟩
  have hpSq : p ∈ Sq := (Finset.mem_inter.mp (hfocusEq ▸ hpFocus)).1
  have hpChoiceRem : p ∈ choice.remaining := by
    apply M.descendantsIn_subset choice.remaining q
    exact hSq ▸ hpSq
  have hpFinalRem : p ∈ (R.state i).remaining :=
    (R.invariants h.linePath h.acyclic h.regular h.topPorts h.bottomPorts
      (M.p1210_noCTopFixedEnd_of_isFull h.split.full) hi).1.focus_subset hpFocus
  have hmonoChoice : M.MonoProperty choice :=
    (M.upRun_invariants h.linePath h.acyclic h.regular h.topPorts
      h.bottomPorts hprefix (M.p1210_upInvariant_initialUpState)
      (M.monoProperty_initialUpState
        (M.p1210_noCTopFixedEnd_of_isFull h.split.full))).2
  have hstartFocus : Sq = Sq ∩ choice.remaining := by
    rw [hSq]
    exact (Finset.inter_eq_left.mpr
      (M.descendantsIn_subset choice.remaining q)).symm
  refine ⟨choice, q, Sq, hprefix, hSq, hselect, hpSq, ?_⟩
  intro r hr
  obtain ⟨hrFixed, hrTop⟩ := Finset.mem_inter.mp hr
  have hrAtom : M.portAtom r = p := (M.mem_topPortsAt p r).mp hrTop |>.1
  have hrSide : M.portSide r = .top := (M.mem_topPortsAt p r).mp hrTop |>.2
  have hpOutside : M.portAtom r ∈
      choice.remaining \ (choice.focus \ choice.anchor) := by
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · simpa only [hrAtom] using hpChoiceRem
    · simp [hchoiceEmpty]
  have hnotFixed :
      M.portForm choice.remaining r ≠ .nonemptyEnd .fixed :=
    hmonoChoice.2 r hpOutside (by simpa only [hrAtom] using hC) hrSide
  have hfinalFixed :
      M.portForm (R.state i).remaining r = .nonemptyEnd .fixed :=
    ((M.mem_fixedPortsIn (R.state i).remaining p r).mp hrFixed).2
  obtain ⟨before, A, after, _b, hbefore, hstep, _hbA, hbeforeNoFixed,
    hafterFixed, _hbSegment, _hintact, hafter⟩ :=
    M.p1210_exists_creating_step_between hsuffix hnotFixed hfinalFixed
  have hpAfterRem : M.portAtom r ∈ after.remaining := by
    simpa only [hrAtom] using M.upRun_remaining_subset hafter hpFinalRem
  have hpBeforeRem : p ∈ before.remaining := by
    apply hstep.remaining_subset
    simpa only [hrAtom] using hpAfterRem
  have hbeforeFocus : before.focus = Sq ∩ before.remaining :=
    M.p1210_phase_focus_eq_inter_of_survivor Sq hpSq hbefore
      hstartFocus hpBeforeRem
  have hrunBefore : M.UpRun (M.initialUpState) before :=
    M.p1210_upRun_trans hprefix
      (M.p1210_upRun_trans (M.p1210_upRun_of_step hselect) hbefore)
  have hmonoBefore : M.MonoProperty before :=
    (M.upRun_invariants h.linePath h.acyclic h.regular h.topPorts
      h.bottomPorts hrunBefore (M.p1210_upInvariant_initialUpState)
      (M.monoProperty_initialUpState
        (M.p1210_noCTopFixedEnd_of_isFull h.split.full))).2
  obtain ⟨b, hbBefore, hbNotAfter, hov, hintact, hbSegment, hsees⟩ :=
    M.exists_cut_ovParent_of_newlyFixed_top h.linePath
      hstep.remaining_subset (by simpa only [hrAtom] using hC) hrSide
      hpAfterRem hbeforeNoFixed hafterFixed
  have hbA : b ∈ A := M.mem_cut_of_mem_sdiff hstep hbBefore hbNotAfter
  have hovp : M.OvParentIn before.remaining b p := by
    simpa only [hrAtom] using hov
  have hremain : before.remaining ⊆ choice.remaining := by
    have result := M.upRun_remaining_subset hbefore
    exact result
  obtain ⟨a, haSq, haA, haSegment, haPrec⟩ :=
    M.p1210_phase_cut_top_segment_hits_original_Sq
      h.linePath h.acyclic h.regular h.topPorts h.bottomPorts
      choice.remaining Sq q hSq hstep hmonoBefore hremain hbeforeFocus
      hpSq (by simpa only [hrAtom] using hpAfterRem)
      hrAtom hrSide hC hbA hovp hbSegment hintact hsees
  exact ⟨before, A, after, a, hbefore, hstep, hafter,
    hremain, hintact, haSq, haA, haSegment, haPrec⟩

/-- The actual UP phase history turns each currently fixed top port into a
direct parent bond at `p` whose parent lies in the one common original `Sq`.
The parent may already have been deleted from the current surviving focus. -/
theorem p1210Run.exists_phase_with_fixed_top_Sq_parents
    {hbond : M.BondOrientationWellFormed} {up down : Finset M.Atom}
    (h : M.p1210Hypotheses hbond up down) (R : M.p1210Run)
    {i : ℕ} (hi : i ≤ R.length) {p : M.Atom}
    (hpFocus : p ∈ (R.state i).focus) (hC : M.atomKind p = .C) :
    ∃ (choice : UpState M) (q : M.Atom) (Sq : Finset M.Atom),
      Sq = M.descendantsIn choice.remaining q ∧ p ∈ Sq ∧
      ∀ r ∈ M.fixedPortsIn (R.state i).remaining p ∩ M.topPortsAt p,
        ∃ b : M.Atom, b ∈ Sq ∧ M.ParentVia (M.portEdge r) b p := by
  obtain ⟨choice, q, Sq, _hprefix, hSq, _hselect, hpSq, hports⟩ :=
    R.exists_phase_with_fixed_top_Sq_ancestors h hi hpFocus hC
  refine ⟨choice, q, Sq, hSq, hpSq, ?_⟩
  intro r hr
  obtain ⟨before, A, after, a, _hbefore, _hstep, _hafter, hsub, hintact,
    haSq, _haA, haSegment, haPrec⟩ := hports r hr
  have hrTop := (Finset.mem_inter.mp hr).2
  have hrAtom : M.portAtom r = p := (M.mem_topPortsAt p r).mp hrTop |>.1
  have hrSide : M.portSide r = .top := (M.mem_topPortsAt p r).mp hrTop |>.2
  exact M.p1210_direct_parent_in_original_Sq_of_segment_ancestor
    h.linePath h.acyclic choice.remaining Sq before.remaining q hSq hsub
    haSq haSegment haPrec hintact hrAtom hrSide hC

/-- The exact fixed-top-port bound needed by the C/focus branch of
`p1210_degreeIn_ne_two_of_mem_up`, proved at a state of an actual numbered UP
run from the original phase `Sq` and the forest on `up`. -/
theorem p1210Run.card_fixedTopPortsIn_le_one
    {hbond : M.BondOrientationWellFormed} {up down : Finset M.Atom}
    (h : M.p1210Hypotheses hbond up down) (R : M.p1210Run)
    {i : ℕ} (hi : i ≤ R.length) {p : M.Atom}
    (hpUp : p ∈ up) (hpFocus : p ∈ (R.state i).focus)
    (hC : M.atomKind p = .C) :
    (M.fixedPortsIn (R.state i).remaining p ∩ M.topPortsAt p).card ≤ 1 := by
  classical
  obtain ⟨choice, q, Sq, hSq, hpSq, hports⟩ :=
    R.exists_phase_with_fixed_top_Sq_parents h hi hpFocus hC
  refine Finset.card_le_one.mpr ?_
  intro r₁ h₁ r₂ h₂
  obtain ⟨b₁, hb₁, hvia₁⟩ := hports r₁ h₁
  obtain ⟨b₂, hb₂, hvia₂⟩ := hports r₂ h₂
  have hedge : M.portEdge r₁ = M.portEdge r₂ :=
    M.p1210_oneParentBondIn_original_Sq h choice.remaining Sq q hSq
      hpUp hpSq hb₁ hb₂ hvia₁ hvia₂
  have hcard := hbond.topPort_card (M.portEdge r₁) hvia₁.1
  refine Finset.card_le_one.mp (le_of_eq hcard) r₁ ?_ r₂ ?_
  · exact (M.mem_portsOfEdgeOnSide _ _ _).mpr
      ⟨rfl, ((M.mem_topPortsAt p r₁).mp (Finset.mem_inter.mp h₁).2).2⟩
  · exact (M.mem_portsOfEdgeOnSide _ _ _).mpr
      ⟨hedge.symm, ((M.mem_topPortsAt p r₂).mp (Finset.mem_inter.mp h₂).2).2⟩

/-- The degree-two exclusion consumes only the fixed-top-port bound in its
C/focus branch; it does not require the stronger surviving-focus witness
structure.  This is the local replacement for Proposition 12.10:1425. -/
theorem p1210_degreeIn_ne_two_of_mem_up_with_fixed_top_bound (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {up down : Finset M.Atom}
    (hsplit : M.UpDownSplit hbond up down) {st : UpState M}
    (hmono : M.MonoProperty st)
    (hfixed : ∀ p ∈ up, p ∈ st.focus \ st.anchor →
      M.atomKind p = .C →
      (M.fixedPortsIn st.remaining p ∩ M.topPortsAt p).card ≤ 1)
    {n p : M.Atom} (hn : n ∈ down) (hp : p ∈ up) (hnp : n ≠ p)
    (hov : M.OvParentIn st.remaining n p ∨ M.OvParentIn st.remaining p n) :
    M.degreeIn st.remaining p ≠ 2 := by
  classical
  have hov2 : M.OvParentIn st.remaining p n :=
    M.p1210_ovParentIn_of_mem_up hpath hsplit hn hp hov
  have hprem : p ∈ st.remaining := (M.mem_of_ovParentIn hov2).1
  obtain ⟨r, hratom, hrside, hrintact, -, hrsees⟩ := hov2
  have hnseg : n ∈ M.segmentAtoms (M.portEdge r) :=
    M.mem_segmentAtoms_of_seesAtom hrsees
  have hpseg : p ∈ M.segmentAtoms (M.portEdge r) := by
    rw [← hratom]
    exact M.portAtom_mem_segmentAtoms r
  have hseg : ∀ q : M.Port,
      M.SameMaximalOvSegment (M.portEdge r) (M.portEdge q) →
        M.portForm st.remaining q ≠ .nonemptyEnd .fixed :=
    fun q hq => M.portForm_ne_fixed_on_segment hpath hreg hrintact hpseg hnseg
      (Ne.symm hnp) hq
  have hrfree : M.portForm st.remaining r ≠ .nonemptyEnd .fixed :=
    hseg r (M.sameMaximalOvSegment_refl _)
  intro hdeg2
  have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom st.remaining p
  have hfix : (M.fixedPortsIn st.remaining p).card = 2 := by omega
  cases hkind : M.atomKind p with
  | C =>
      have hle : (M.fixedPortsIn st.remaining p).card ≤ 1 := by
        by_cases hD : p ∈ st.focus \ st.anchor
        · have hsub : M.fixedPortsIn st.remaining p ⊆ M.topPortsAt p := by
            intro x hx
            rw [mem_fixedPortsIn] at hx
            refine (M.mem_topPortsAt p x).mpr ⟨hx.1, ?_⟩
            cases hsx : M.portSide x with
            | top => rfl
            | bottom =>
                exact absurd hx.2 (hmono.1 x (hx.1 ▸ hD) (hx.1 ▸ hkind) hsx)
          have hone := hfixed p hp hD hkind
          rwa [Finset.inter_eq_left.mpr hsub] at hone
        · have hmemU : p ∈ st.remaining \ (st.focus \ st.anchor) :=
            Finset.mem_sdiff.mpr ⟨hprem, hD⟩
          have hsub : M.fixedPortsIn st.remaining p ⊆
              (M.bottomPortsAt p).erase r := by
            intro x hx
            rw [mem_fixedPortsIn] at hx
            refine Finset.mem_erase.mpr ⟨?_, ?_⟩
            · intro hEq
              exact hrfree (hEq ▸ hx.2)
            · refine (M.mem_bottomPortsAt p x).mpr ⟨hx.1, ?_⟩
              cases hsx : M.portSide x with
              | bottom => rfl
              | top =>
                  exact absurd hx.2
                    (hmono.2 x (hx.1 ▸ hmemU) (hx.1 ▸ hkind) hsx)
          have hrbot : r ∈ M.bottomPortsAt p :=
            (M.mem_bottomPortsAt p r).mpr ⟨hratom, hrside⟩
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hrbot,
            M.card_bottomPortsAt hbottom p] at hcard
          exact hcard
      omega
  | O =>
      have himage :
          (M.fixedPortsIn st.remaining p).image (M.serialPartner hpath) ⊆
            M.nonFixedPortsIn st.remaining p := by
        intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        rw [mem_fixedPortsIn] at hy
        rw [mem_nonFixedPortsIn]
        refine ⟨(M.serialPortsAt_serialPartner hpath y).1.symm.trans hy.1, ?_⟩
        exact M.portForm_serialPartner_ne_fixed hpath hacyclic hreg
          (hy.1 ▸ hprem) (hy.1 ▸ hkind) hy.2
      have hcardimage :
          ((M.fixedPortsIn st.remaining p).image (M.serialPartner hpath)).card =
            (M.fixedPortsIn st.remaining p).card :=
        Finset.card_image_of_injOn fun x _ y _ hEq =>
          M.serialPartner_injective hpath hacyclic hEq
      have hnf : (M.nonFixedPortsIn st.remaining p).card = 2 := hdeg2
      have heq : (M.fixedPortsIn st.remaining p).image
          (M.serialPartner hpath) = M.nonFixedPortsIn st.remaining p :=
        Finset.eq_of_subset_of_card_le himage (by omega)
      have hrmem : r ∈ M.nonFixedPortsIn st.remaining p :=
        (M.mem_nonFixedPortsIn _ _ _).mpr ⟨hratom, hrfree⟩
      rw [← heq, Finset.mem_image] at hrmem
      obtain ⟨y, hy, hyr⟩ := hrmem
      rw [mem_fixedPortsIn] at hy
      have hserial : M.SerialPortsAt y r := by
        rw [← hyr]
        exact M.serialPortsAt_serialPartner hpath y
      have hsame : M.SameMaximalOvSegment (M.portEdge y) (M.portEdge r) :=
        M.sameMaximalOvSegment_of_serialPortsAt (by rw [hy.1]; exact hkind)
          hserial
      exact hseg y (M.sameMaximalOvSegment_symm hsame) hy.2

/-- Run-indexed degree-two exclusion with every premise produced by the
original Proposition 12.10 hypotheses and legal numbered UP history. -/
theorem p1210Run.degreeIn_ne_two_of_mem_up
    {hbond : M.BondOrientationWellFormed} {up down : Finset M.Atom}
    (h : M.p1210Hypotheses hbond up down) (R : M.p1210Run)
    {i : ℕ} (hi : i ≤ R.length) {n p : M.Atom}
    (hn : n ∈ down) (hp : p ∈ up) (hnp : n ≠ p)
    (hov : M.OvParentIn (R.state i).remaining n p ∨
      M.OvParentIn (R.state i).remaining p n) :
    M.degreeIn (R.state i).remaining p ≠ 2 := by
  have hmono : M.MonoProperty (R.state i) :=
    (R.invariants h.linePath h.acyclic h.regular h.topPorts h.bottomPorts
      (M.p1210_noCTopFixedEnd_of_isFull h.split.full) hi).2
  apply M.p1210_degreeIn_ne_two_of_mem_up_with_fixed_top_bound
    h.linePath h.acyclic h.regular h.topPorts h.bottomPorts h.split hmono
  · intro atom hatom hfocus hC
    exact R.card_fixedTopPortsIn_le_one h hi hatom
      (Finset.mem_sdiff.mp hfocus).1 hC
  · exact hn
  · exact hp
  · exact hnp
  · exact hov

/-- The actual turning-step consumer now has no forest-top interface
assumption: the only former use of that interface is discharged by the
run-indexed fixed-top bound above. -/
theorem p1210_exists_thirtyThreeA_of_turning_step_on_actual
    {hbond : M.BondOrientationWellFormed} {up down : Finset M.Atom}
    (h : M.p1210Hypotheses hbond up down)
    (R : M.p1210Run) {i k : ℕ} (hik : i < k) (hk : k ≤ R.length)
    {n : M.Atom} (hn : n ∈ down)
    (hno33A : R.NoThirtyThreeA (M.componentOfAtomIn down ⟨n, hn⟩))
    (hfirst : R.FirstDegTwoCut k (M.componentOfAtomIn down ⟨n, hn⟩))
    (hnrem : n ∈ (R.state (i + 1)).remaining)
    (hbefore : M.degreeIn (R.state i).remaining n ≠ 2)
    (hafterDeg : M.degreeIn (R.state (i + 1)).remaining n = 2) :
    ∃ p ∈ R.piece i, p ∈ up ∧
      M.PieceIsThirtyThreeA (R.state i).remaining (R.piece i) := by
  classical
  have hi : i < R.length := by omega
  obtain ⟨hinv₀, hmono₀⟩ := R.invariants h.linePath h.acyclic h.regular
    h.topPorts h.bottomPorts (M.p1210_noCTopFixedEnd_of_isFull h.split.full)
    (by omega : i ≤ R.length)
  have hnrem₀ : n ∈ (R.state i).remaining :=
    (R.isStep i hi).remaining_subset hnrem
  have hge : 2 ≤ M.degreeIn (R.state i).remaining n :=
    M.two_le_degreeIn_of_monoProperty h.linePath h.acyclic h.regular
      h.topPorts h.bottomPorts hmono₀ hnrem₀
  obtain ⟨p, hp, hnp, hov⟩ :=
    M.p1210_exists_ovAdjacent_cut_atom h.linePath h.regular
      (R.isStep i hi) hnrem (by omega)
  have hadj : M.OvAdjacent n p := by
    rcases hov with hp | hp
    · exact Or.inl (M.ovParent_of_ovParentIn hp)
    · exact Or.inr (M.ovParent_of_ovParentIn hp)
  rcases M.p1210_pieceIsThirtyThreeA_or_degreeIn_eq_three h.linePath
    h.acyclic h.regular h.topPorts h.bottomPorts h.prop104Two
    (R.isStep i hi) hinv₀ hmono₀ hnrem hbefore hafterDeg with h33A | hdeg3
  · exact ⟨p, hp, M.p1210_mem_up_of_ovAdjacent h.linePath h.split hn hadj
      (hno33A i hi h33A p hp), h33A⟩
  · have hnotcomp : p ∉ M.componentOfAtomIn down ⟨n, hn⟩ :=
      p1210_ovNeighbour_notMem_component_on h.linePath h.acyclic h.regular
        h.topPorts h.bottomPorts h.prop104Two
        (M.p1210_noCTopFixedEnd_of_isFull h.split.full)
        R hik hk hno33A hfirst hp hnp hnrem₀ hdeg3 hov
    have hpup : p ∈ up :=
      M.p1210_mem_up_of_ovAdjacent h.linePath h.split hn hadj hnotcomp
    refine ⟨p, hp, hpup, ?_⟩
    rcases M.p1210_pieceIsThirtyThreeA_or_degreeIn_eq_two h.linePath
      h.acyclic h.regular h.topPorts h.bottomPorts h.prop104Two
      (R.isStep i hi) hinv₀ hmono₀ hp hnp hnrem₀ hdeg3 hov with h33A | hdeg2
    · exact h33A
    · exact absurd hdeg2
        (R.degreeIn_ne_two_of_mem_up h (by omega : i ≤ R.length)
          hn hpup hnp hov)

/-- The indexed turning-step search feeds the actual consumer directly. -/
theorem p1210_exists_thirtyThreeA_of_degreeIn_eq_two_on_actual
    {hbond : M.BondOrientationWellFormed} {up down : Finset M.Atom}
    (h : M.p1210Hypotheses hbond up down) (R : M.p1210Run) {k : ℕ}
    (hk : k ≤ R.length) {n : M.Atom} (hn : n ∈ down)
    (hnrem : n ∈ (R.state k).remaining)
    (hdeg : M.degreeIn (R.state k).remaining n = 2)
    (hno33A : R.NoThirtyThreeA (M.componentOfAtomIn down ⟨n, hn⟩))
    (hfirst : R.FirstDegTwoCut k (M.componentOfAtomIn down ⟨n, hn⟩)) :
    ∃ i, i < k ∧ ∃ p ∈ R.piece i, p ∈ up ∧
      M.PieceIsThirtyThreeA (R.state i).remaining (R.piece i) := by
  obtain ⟨i, hik, hnrem', hbefore, hafterDeg⟩ :=
    p1210_exists_turning_step_on_of_isFull h.split.full h.topPorts h.bottomPorts
      R hk hnrem hdeg
  exact ⟨i, hik,
    M.p1210_exists_thirtyThreeA_of_turning_step_on_actual h R hik hk hn
      hno33A hfirst hnrem' hbefore hafterDeg⟩

end
end Boltzmann.Molecule.RawIncidence
