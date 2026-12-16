module

public import Boltzmann.Molecule.Cutting.Prop123Count
public import Boltzmann.Molecule.Cutting.Prop122FourTree

/-!
# Proposition 12.3: the execution cutting the cyclic components first, and
the good molecules it produces

Locked source: arXiv:2408.07818v3, Part 3 of the proof of Proposition 12.3,
printed page 131:

> "In fact, each empty end must belong to a link by Proposition 10.4 (9), so
> it must be good.  In the process of UP we may choose to first cut the
> components with cycles; by Proposition 12.2 (4), each of these components
> contributes at least one good molecule under UP (possibly after splitting
> into 2 sub-cases ...), so we get at least `Y` good molecules.  After this,
> we are left with a forest without fixed end ... each of the `Z` initial links
> provides one good molecule in the process of cutting forests, leading to
> `Z/2` good molecules (each good molecule is counted at most twice as each
> particle line is involved in at most 2 initial links)."

The execution is the one of `exists_orderedRun` on the list of components
with the cyclic ones first (`CyclicFirstRun`).  The good molecules are
counted through their positions in the final molecule (`goodIndices`).  The
`Z` links give `Z/8` good molecules here rather than the printed `Z/2`: the
good molecule of a link is the first atom cut on one of its two segments, an
atom lies on at most four maximal ov-segments (one per port), a maximal
ov-segment has one bottom end, and a bottom end is involved in at most two
initial links (Proposition 10.4 (8)).  The printed count only accounts for
the last factor; the weaker constant does not affect (12.2).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

attribute [local instance] Classical.propDecidable

/-! ## Positions of good molecules -/

/-- The positions of the good components of a current molecule. -/
noncomputable def GoodnessContext.goodIndices {d : ℕ} (ctx : GoodnessContext d M)
    (mol : M.CutMolecule) : Finset ℕ :=
  (Finset.range mol.length).filter fun i =>
    ∃ X, mol[i]? = some X ∧ ctx.IsGood (mol.take i) X

theorem GoodnessContext.goodCount_eq_card_goodIndices {d : ℕ} (ctx : GoodnessContext d M)
    (mol : M.CutMolecule) : ctx.goodCount mol = (ctx.goodIndices mol).card := by
  classical
  unfold GoodnessContext.goodCount GoodnessContext.goodIndices
  rw [Finset.card_def, Finset.filter_val, Finset.range_val, Multiset.range, Multiset.filter_coe,
    Multiset.coe_card]
  congr 1
  exact List.filter_congr fun i _ => by simp only [decide_eq_decide]

theorem GoodnessContext.mem_goodIndices_of_decomposition {d : ℕ} (ctx : GoodnessContext d M)
    {mol l₁ l₂ : M.CutMolecule} {X : M.CutComponent} (hmol : mol = l₁ ++ X :: l₂)
    (hgood : ctx.IsGood l₁ X) :
    l₁.length ∈ ctx.goodIndices mol ∧ mol[l₁.length]? = some X := by
  classical
  have hget : mol[l₁.length]? = some X := by
    rw [hmol, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
  refine ⟨?_, hget⟩
  rw [GoodnessContext.goodIndices, Finset.mem_filter, Finset.mem_range]
  refine ⟨by rw [hmol]; simp, X, hget, ?_⟩
  rw [hmol, List.take_left]
  exact hgood

/-- An elementary component has atoms. -/
theorem CutComponent.IsElementary.atoms_nonempty {X : M.CutComponent} (h : X.IsElementary) :
    X.atoms.Nonempty := by
  rcases h with ⟨n, hn, _⟩ | ⟨n, hn, _⟩ | ⟨n, hn, _⟩ | ⟨m, n, _, hmn, _⟩ | ⟨m, n, _, hmn, _⟩
  · exact ⟨n, by rw [hn]; simp⟩
  · exact ⟨n, by rw [hn]; simp⟩
  · exact ⟨n, by rw [hn]; simp⟩
  · exact ⟨m, by rw [hmn]; simp⟩
  · exact ⟨m, by rw [hmn]; simp⟩

theorem GoodnessContext.atoms_nonempty_of_mem_goodIndices {d : ℕ} (ctx : GoodnessContext d M)
    {mol : M.CutMolecule} {i : ℕ} (hi : i ∈ ctx.goodIndices mol) {X : M.CutComponent}
    (hX : mol[i]? = some X) : X.atoms.Nonempty := by
  rw [GoodnessContext.goodIndices, Finset.mem_filter] at hi
  obtain ⟨_, X', hX', hgood⟩ := hi
  rw [hX] at hX'
  obtain rfl := Option.some.inj hX'
  exact (GoodnessContext.IsGood.isElementary ctx hgood).atoms_nonempty

/-! ## The number of `{4}` pieces of an execution -/

theorem fourCount_upRunPieces_le (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) :
    ∀ steps : List (UpState M × Finset M.Atom),
      GoodnessContext.fourCount (M.upRunPieces steps) ≤ M.toyUpCount M.PieceIsFour steps := by
  classical
  intro steps
  induction steps with
  | nil => simp [upRunPieces, GoodnessContext.fourCount, toyUpCount]
  | cons e rest ih =>
      obtain ⟨st, A⟩ := e
      rw [M.toyUpCount_cons]
      by_cases hA : A = ∅
      · simp only [upRunPieces, hA, ite_true]
        omega
      · rw [M.upRunPieces_cons_of_ne st hA]
        unfold GoodnessContext.fourCount at ih ⊢
        by_cases hf : ((CutComponent.remainderOf M st.remaining).piece A).IsFour
        · rw [List.filter_cons_of_pos (by simpa using hf), List.length_cons]
          have hP : M.PieceIsFour st.remaining A :=
            (CutComponent.piece_remainderOf_isFour_iff M hpath hacyclic hreg _ _).mp hf
          rw [ite_eq_left hP]
          omega
        · rw [List.filter_cons_of_neg (by simpa using hf)]
          split_ifs <;> omega

end RawIncidence

namespace MoleculeData

variable (data : MoleculeData)

attribute [local instance] Classical.propDecidable

/-! ## Components as atom sets -/

theorem segmentClosed_atomsOf (hpath : data.incidence.LinePathWellFormed)
    (hacyclic : data.incidence.ParentAcyclic) (W : data.incidence.BondComponent Finset.univ) :
    data.incidence.SegmentClosed (data.atomsOf W) :=
  data.incidence.segmentClosed_connectedComponentAtomsAt hpath hacyclic _

theorem isOvConnected_atomsOf (W : data.incidence.BondComponent Finset.univ) :
    data.incidence.IsOvConnected (data.atomsOf W) := by
  intro a ha b hb
  rw [data.mem_atomsOf_iff] at ha hb
  exact data.incidence.ovConnected_of_sameBondComponent_univ
    ((data.incidence.bondComponentMk_eq_iff Finset.univ _ _).mp (ha.trans hb.symm))

theorem atomsOf_disjoint {W W' : data.incidence.BondComponent Finset.univ} (h : W ≠ W') :
    Disjoint (data.atomsOf W) (data.atomsOf W') := by
  rw [Finset.disjoint_left]
  intro a ha ha'
  rw [data.mem_atomsOf_iff] at ha ha'
  exact h (ha.symm.trans ha')

theorem mem_atomsOf_compOf (a : data.incidence.Atom) : a ∈ data.atomsOf (data.compOf a) :=
  (data.mem_atomsOf_iff _ _).mpr rfl

theorem segmentAtoms_subset_atomsOf (hpath : data.incidence.LinePathWellFormed)
    (hacyclic : data.incidence.ParentAcyclic) {e : data.incidence.Edge} {a : data.incidence.Atom}
    (ha : a ∈ data.incidence.segmentAtoms e) :
    data.incidence.segmentAtoms e ⊆ data.atomsOf (data.compOf a) :=
  data.segmentClosed_atomsOf hpath hacyclic _ e a ha (data.mem_atomsOf_compOf a)

theorem compOf_eq_of_mem_segmentAtoms (hpath : data.incidence.LinePathWellFormed)
    (hacyclic : data.incidence.ParentAcyclic) {e : data.incidence.Edge}
    {a b : data.incidence.Atom} (ha : a ∈ data.incidence.segmentAtoms e)
    (hb : b ∈ data.incidence.segmentAtoms e) : data.compOf b = data.compOf a :=
  (data.mem_atomsOf_iff _ _).mp (data.segmentAtoms_subset_atomsOf hpath hacyclic ha hb)

/-! ## The list of components, cyclic ones first -/

/-- The atom sets of the components, the cyclic components first. -/
noncomputable def componentList (hpath : data.incidence.LinePathWellFormed) :
    List (Finset data.incidence.Atom) :=
  (data.cyclicComponents hpath).toList.map data.atomsOf ++
    (Finset.univ.filter fun W => ¬ data.Cyclic hpath W).toList.map data.atomsOf

theorem mem_unionList {l : List (Finset data.incidence.Atom)} {a : data.incidence.Atom} :
    a ∈ RawIncidence.unionList l ↔ ∃ V ∈ l, a ∈ V := by
  induction l with
  | nil => simp [RawIncidence.unionList_nil]
  | cons V l ih =>
      rw [RawIncidence.unionList_cons, Finset.mem_union, ih]
      simp

theorem mem_componentList_iff (hpath : data.incidence.LinePathWellFormed)
    (V : Finset data.incidence.Atom) :
    V ∈ data.componentList hpath ↔ ∃ W, V = data.atomsOf W := by
  unfold componentList
  rw [List.mem_append, List.mem_map, List.mem_map]
  constructor
  · rintro (⟨W, _, rfl⟩ | ⟨W, _, rfl⟩) <;> exact ⟨W, rfl⟩
  · rintro ⟨W, rfl⟩
    by_cases hW : data.Cyclic hpath W
    · refine Or.inl ⟨W, ?_, rfl⟩
      rw [Finset.mem_toList, cyclicComponents, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hW⟩
    · refine Or.inr ⟨W, ?_, rfl⟩
      rw [Finset.mem_toList, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hW⟩

theorem unionList_componentList (hpath : data.incidence.LinePathWellFormed) :
    RawIncidence.unionList (data.componentList hpath) = Finset.univ := by
  ext a
  simp only [Finset.mem_univ, iff_true]
  rw [data.mem_unionList]
  exact ⟨data.atomsOf (data.compOf a), (data.mem_componentList_iff hpath _).mpr ⟨_, rfl⟩,
    data.mem_atomsOf_compOf a⟩

theorem componentList_pairwise (hpath : data.incidence.LinePathWellFormed) :
    (data.componentList hpath).Pairwise Disjoint := by
  unfold componentList
  rw [List.pairwise_append, List.pairwise_map, List.pairwise_map]
  refine ⟨?_, ?_, ?_⟩
  · exact (Finset.nodup_toList _).imp fun hne => data.atomsOf_disjoint hne
  · exact (Finset.nodup_toList _).imp fun hne => data.atomsOf_disjoint hne
  · intro V hV V' hV'
    rw [List.mem_map] at hV hV'
    obtain ⟨W, hW, rfl⟩ := hV
    obtain ⟨W', hW', rfl⟩ := hV'
    rw [Finset.mem_toList, cyclicComponents, Finset.mem_filter] at hW
    rw [Finset.mem_toList, Finset.mem_filter] at hW'
    exact data.atomsOf_disjoint fun h => hW'.2 (h ▸ hW.2)

theorem componentList_closed (hpath : data.incidence.LinePathWellFormed)
    (hacyclic : data.incidence.ParentAcyclic) :
    ∀ V ∈ data.componentList hpath,
      data.incidence.SegmentClosed V ∧ data.incidence.IsOvConnected V := by
  intro V hV
  obtain ⟨W, rfl⟩ := (data.mem_componentList_iff hpath V).mp hV
  exact ⟨data.segmentClosed_atomsOf hpath hacyclic W, data.isOvConnected_atomsOf W⟩

/-- **An execution of UP cutting the cyclic components first.**  Whenever an
atom of an acyclic component is cut, every atom of every cyclic component has
already been cut. -/
structure CyclicFirstRun (hpath : data.incidence.LinePathWellFormed) where
  /-- The recorded steps. -/
  steps : List (data.incidence.UpState × Finset data.incidence.Atom)
  /-- The final state. -/
  fin : data.incidence.UpState
  /-- The execution starts from the whole molecule. -/
  run : data.incidence.ToyUpRun data.incidence.initialUpState steps fin
  /-- The execution is complete. -/
  fin_empty : fin.remaining = ∅
  /-- Cyclic components are cut first. -/
  cyclic_first : ∀ (st : data.incidence.UpState) (A : Finset data.incidence.Atom),
    (st, A) ∈ steps → ∀ a ∈ A, ¬ data.Cyclic hpath (data.compOf a) →
    ∀ q : data.incidence.Atom, data.Cyclic hpath (data.compOf q) → q ∉ st.remaining

/-- **The execution cutting the cyclic components first exists.** -/
theorem exists_cyclicFirstRun (hpath : data.incidence.LinePathWellFormed)
    (hacyclic : data.incidence.ParentAcyclic) (hreg : data.incidence.IsRegular)
    (htop : data.incidence.AtomsHaveTwoTopPorts) (hbottom : data.incidence.AtomsHaveTwoBottomPorts)
    (hfull : data.incidence.IsFull) (hnoTop : data.incidence.NoCTopFixedEnd) :
    Nonempty (data.CyclicFirstRun hpath) := by
  classical
  set M := data.incidence with hM
  have hdeg4 : ∀ a : M.Atom, M.degreeIn Finset.univ a = 4 := by
    intro a
    rw [M.degreeIn_univ_eq_degree hpath hacyclic]
    exact (M.forall_degree_eq_four_iff_isFull hpath hacyclic htop hbottom).mpr hfull a
  obtain ⟨blocks, fin, hlen, hrun, hfin, hblocks⟩ :=
    M.exists_orderedRun hpath hacyclic hreg htop hbottom (data.componentList hpath)
      M.initialUpState M.toyUp_initial_invariant (M.monoProperty_initialUpState hnoTop) rfl
      (data.componentList_closed hpath hacyclic) (data.componentList_pairwise hpath)
      (data.unionList_componentList hpath).symm (fun a _ => hdeg4 a)
  refine ⟨⟨blocks.flatten, fin, hrun, hfin, ?_⟩⟩
  intro st A hmem a haA hacyc q hqcyc hqst
  obtain ⟨block, hblock, hmemblock⟩ := List.mem_flatten.mp hmem
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hblock
  have hilt : i < (data.componentList hpath).length := by
    rw [← hlen]
    exact (List.getElem?_eq_some_iff.mp hi).1
  obtain ⟨hAV, hrem⟩ := hblocks i _ block (List.getElem?_eq_getElem hilt) hi (st, A) hmemblock
  simp only at hAV hrem
  -- the cut set lies in an acyclic component, so the block is an acyclic one
  have hVmem : (data.componentList hpath)[i] ∈ data.componentList hpath := List.getElem_mem hilt
  obtain ⟨W, hW⟩ := (data.mem_componentList_iff hpath _).mp hVmem
  have haW : data.compOf a = W := by
    rw [← data.mem_atomsOf_iff, ← hW]; exact hAV haA
  have hWacyc : ¬ data.Cyclic hpath W := haW ▸ hacyc
  set cyc := (data.cyclicComponents hpath).toList.map data.atomsOf with hcyc
  have hige : cyc.length ≤ i := by
    by_contra hlt
    push Not at hlt
    have hget : (data.componentList hpath)[i]? = cyc[i]? := by
      unfold componentList
      exact List.getElem?_append_left hlt
    rw [List.getElem?_eq_getElem hilt] at hget
    have hVcyc : (data.componentList hpath)[i] ∈ cyc := List.mem_of_getElem? hget.symm
    rw [hcyc, List.mem_map] at hVcyc
    obtain ⟨W₁, hW₁, hW₁eq⟩ := hVcyc
    rw [Finset.mem_toList, cyclicComponents, Finset.mem_filter] at hW₁
    have : W = W₁ := by
      have h1 : a ∈ data.atomsOf W₁ := by rw [hW₁eq]; exact hAV haA
      rw [data.mem_atomsOf_iff] at h1
      exact haW.symm.trans h1
    exact hWacyc (this ▸ hW₁.2)
  -- the surviving atoms of the state lie in acyclic components
  have hq := hrem hqst
  rw [data.mem_unionList] at hq
  obtain ⟨V', hV', hqV'⟩ := hq
  have hV'acyc : V' ∈ (Finset.univ.filter fun W => ¬ data.Cyclic hpath W).toList.map data.atomsOf := by
    have hsuffix := (List.drop_suffix_drop_left (data.componentList hpath) hige).subset hV'
    unfold componentList at hsuffix
    rw [List.drop_left] at hsuffix
    exact hsuffix
  have hV'mem := hV'acyc
  rw [List.mem_map] at hV'mem
  obtain ⟨W₂, hW₂, rfl⟩ := hV'mem
  rw [Finset.mem_toList, Finset.mem_filter] at hW₂
  rw [data.mem_atomsOf_iff] at hqV'
  exact hW₂.2 (hqV' ▸ hqcyc)

/-! ## The good molecules of the cyclic components -/

/-- The positions of good molecules inside cyclic components. -/
noncomputable def cyclicGoodIndices (hpath : data.incidence.LinePathWellFormed) {d : ℕ}
    (ctx : RawIncidence.GoodnessContext d data.incidence) (mol : data.incidence.CutMolecule) :
    Finset ℕ :=
  (ctx.goodIndices mol).filter fun i =>
    ∃ X, mol[i]? = some X ∧ ∀ a ∈ X.atoms, data.Cyclic hpath (data.compOf a)

/-- The positions of good molecules inside acyclic components. -/
noncomputable def acyclicGoodIndices (hpath : data.incidence.LinePathWellFormed) {d : ℕ}
    (ctx : RawIncidence.GoodnessContext d data.incidence) (mol : data.incidence.CutMolecule) :
    Finset ℕ :=
  (ctx.goodIndices mol).filter fun i =>
    ∃ X, mol[i]? = some X ∧ ∃ a ∈ X.atoms, ¬ data.Cyclic hpath (data.compOf a)

theorem card_cyclicGoodIndices_add_card_acyclicGoodIndices_le
    (hpath : data.incidence.LinePathWellFormed) {d : ℕ}
    (ctx : RawIncidence.GoodnessContext d data.incidence) (mol : data.incidence.CutMolecule) :
    (data.cyclicGoodIndices hpath ctx mol).card + (data.acyclicGoodIndices hpath ctx mol).card ≤
      ctx.goodCount mol := by
  classical
  rw [ctx.goodCount_eq_card_goodIndices]
  rw [← Finset.card_union_of_disjoint]
  · exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))
  · rw [Finset.disjoint_left]
    intro i hi hi'
    obtain ⟨_, X, hX, hall⟩ := Finset.mem_filter.mp hi
    obtain ⟨_, X', hX', a, ha, hnot⟩ := Finset.mem_filter.mp hi'
    rw [hX] at hX'
    obtain rfl := Option.some.inj hX'
    exact hnot (hall a ha)

/-- **`Y` good molecules from the cyclic components.** -/
theorem yCount_le_card_cyclicGoodIndices (hpath : data.incidence.LinePathWellFormed) {d : ℕ}
    (ctx : RawIncidence.GoodnessContext d data.incidence)
    (steps : List (data.incidence.UpState × Finset data.incidence.Atom))
    (hgood : ∀ W ∈ data.cyclicComponents hpath,
      RawIncidence.GoodPieceExistsIn ctx (data.atomsOf W) steps) :
    data.yCount hpath ≤
      (data.cyclicGoodIndices hpath ctx (data.incidence.upRunPieces steps)).card := by
  classical
  unfold yCount
  refine Finset.card_le_card_of_forall_subsingleton
    (fun W i => ∃ X, (data.incidence.upRunPieces steps)[i]? = some X ∧
      X.atoms ⊆ data.atomsOf W) ?_ ?_
  · intro W hW
    obtain ⟨l₁, X, l₂, hmol, hXW, hgoodX⟩ := hgood W hW
    obtain ⟨hi, hget⟩ := ctx.mem_goodIndices_of_decomposition hmol hgoodX
    refine ⟨l₁.length, ?_, X, hget, hXW⟩
    rw [cyclicGoodIndices, Finset.mem_filter]
    refine ⟨hi, X, hget, fun a ha => ?_⟩
    have := hXW ha
    rw [data.mem_atomsOf_iff] at this
    rw [this]
    exact (Finset.mem_filter.mp hW).2
  · intro i hi W hW W' hW'
    obtain ⟨_, X, hX, hXW⟩ := hW
    obtain ⟨_, X', hX', hXW'⟩ := hW'
    rw [hX] at hX'
    obtain rfl := Option.some.inj hX'
    have hi' := (Finset.mem_filter.mp hi).1
    obtain ⟨a, ha⟩ := ctx.atoms_nonempty_of_mem_goodIndices hi' hX
    have h1 := (data.mem_atomsOf_iff _ _).mp (hXW ha)
    have h2 := (data.mem_atomsOf_iff _ _).mp (hXW' ha)
    exact h1.symm.trans h2

/-! ## The good molecules of the `Z` links -/

/-- The good molecule provided by a link at a bottom end of an acyclic
component whose partner segment is broken no later. -/
theorem good_of_acyclic_end (hpath : data.incidence.LinePathWellFormed)
    (hacyclic : data.incidence.ParentAcyclic) (hreg : data.incidence.IsRegular)
    (htop : data.incidence.AtomsHaveTwoTopPorts) (hbottom : data.incidence.AtomsHaveTwoBottomPorts)
    (h104 : data.incidence.NoTwoOvSegments) (hfull : data.incidence.IsFull)
    (hnoTop : data.incidence.NoCTopFixedEnd) (R : data.CyclicFirstRun hpath) {d : ℕ}
    (ctx : RawIncidence.GoodnessContext d data.incidence) {b b' : data.incidence.BottomEnd}
    (hb : data.EndInAcyclic hpath b) (hlink : RawIncidence.LinksEdges ctx.links b.1 b'.1)
    (hne : ¬ data.incidence.SameMaximalOvSegment b.1 b'.1)
    (hlater : data.incidence.BrokenNoLater R.steps b.1 b'.1) :
    ∃ i ∈ ctx.goodIndices (data.incidence.upRunPieces R.steps),
      ∃ (X : data.incidence.CutComponent) (p : data.incidence.Atom),
        (data.incidence.upRunPieces R.steps)[i]? = some X ∧ X.atoms = {p} ∧
        p ∈ data.incidence.segmentAtoms b.1 ∧ ¬ data.Cyclic hpath (data.compOf p) := by
  classical
  obtain ⟨a, ha, hacyc⟩ := hb
  have hsub := data.segmentAtoms_subset_atomsOf hpath hacyclic ha
  obtain ⟨l₁, X, l₂, p, hmol, hgood, hXp, hp⟩ :=
    data.incidence.exists_good_of_link hpath hacyclic hreg htop hbottom h104 hfull hnoTop ctx
      (data.incidence.bondComponentRepresentative Finset.univ (data.compOf a)) hacyc hlink hne
      hsub R.run R.fin_empty hlater
  obtain ⟨hi, hget⟩ := ctx.mem_goodIndices_of_decomposition hmol hgood
  refine ⟨l₁.length, hi, X, p, hget, hXp, hp, ?_⟩
  rw [data.compOf_eq_of_mem_segmentAtoms hpath hacyclic ha hp]
  exact hacyc

/-- A partner segment all of whose atoms lie in cyclic components is broken
before the first cut on a segment of an acyclic component. -/
theorem brokenNoLater_of_cyclic_partner (hpath : data.incidence.LinePathWellFormed)
    (hacyclic : data.incidence.ParentAcyclic) (R : data.CyclicFirstRun hpath)
    {b b' : data.incidence.BottomEnd} (hb : data.EndInAcyclic hpath b)
    (hb' : (data.incidence.segmentAtoms b'.1).Nonempty)
    (hcyc : ∀ q ∈ data.incidence.segmentAtoms b'.1, data.Cyclic hpath (data.compOf q)) :
    data.incidence.BrokenNoLater R.steps b.1 b'.1 := by
  obtain ⟨a, ha, hacyc⟩ := hb
  refine data.incidence.brokenNoLater_of_absent R.run R.fin_empty ⟨a, ha⟩ hb' ?_
  intro pre st A post hsteps hmeet q hq
  obtain ⟨a₀, ha₀⟩ := hmeet
  rw [Finset.mem_inter] at ha₀
  have hmem : (st, A) ∈ R.steps := by
    rw [hsteps]; exact List.mem_append_right _ List.mem_cons_self
  refine R.cyclic_first st A hmem a₀ ha₀.1 ?_ q (hcyc q hq)
  rw [data.compOf_eq_of_mem_segmentAtoms hpath hacyclic ha ha₀.2]
  exact hacyc

/-- Two distinct bottom ends lie on different maximal ov-segments. -/
theorem not_sameMaximalOvSegment_of_ne (hpath : data.incidence.LinePathWellFormed)
    {b b' : data.incidence.BottomEnd} (hne : b ≠ b') :
    ¬ data.incidence.SameMaximalOvSegment b.1 b'.1 := by
  intro hsame
  apply hne
  have hline := data.incidence.lineOfEdge_eq_of_sameMaximalOvSegment hsame
  have h1 := hpath.lineEnds.bottomEndOf_lineOfEdge b
  have h2 := hpath.lineEnds.bottomEndOf_lineOfEdge b'
  rw [← h1, ← h2, hline]

/-- **Each `Z` link provides a good molecule** on one of its two segments. -/
theorem zLink_good (hpath : data.incidence.LinePathWellFormed)
    (hacyclic : data.incidence.ParentAcyclic) (hreg : data.incidence.IsRegular)
    (htop : data.incidence.AtomsHaveTwoTopPorts) (hbottom : data.incidence.AtomsHaveTwoBottomPorts)
    (h104 : data.incidence.NoTwoOvSegments) (hfull : data.incidence.IsFull)
    (hnoTop : data.incidence.NoCTopFixedEnd) (hloop : data.LinksLoopless)
    (R : data.CyclicFirstRun hpath) {d : ℕ}
    (ctx : RawIncidence.GoodnessContext d data.incidence) (hctx : ctx.links = data.links)
    {L : data.incidence.Link} (hL : L ∈ data.zLinks hpath) :
    ∃ i ∈ ctx.goodIndices (data.incidence.upRunPieces R.steps),
      ∃ (X : data.incidence.CutComponent) (p : data.incidence.Atom),
        (data.incidence.upRunPieces R.steps)[i]? = some X ∧ X.atoms = {p} ∧
        ¬ data.Cyclic hpath (data.compOf p) ∧
        ∃ c ∈ data.links.linkEnds L, p ∈ data.incidence.segmentAtoms c.1 := by
  classical
  obtain ⟨_, b, b', hLb, hb1, hb2, hac⟩ := Finset.mem_filter.mp hL
  have hbne : b ≠ b' := by
    intro h
    apply hloop L
    rw [hLb, h]
    exact Sym2.mk_isDiag_iff.mpr rfl
  have hlink : RawIncidence.LinksEdges ctx.links b.1 b'.1 :=
    ⟨b.1, b'.1, L, b.2, b'.2, by rw [hctx, hLb], data.incidence.sameMaximalOvSegment_refl _,
      data.incidence.sameMaximalOvSegment_refl _⟩
  have hne := data.not_sameMaximalOvSegment_of_ne hpath hbne
  have hne' := data.not_sameMaximalOvSegment_of_ne hpath (Ne.symm hbne)
  have hbmem : b ∈ data.links.linkEnds L := by rw [hLb]; simp
  have hb'mem : b' ∈ data.links.linkEnds L := by rw [hLb]; simp
  have hne1 := data.segmentAtoms_nonempty_of_bottomEnd_ne_emptyEnd b hb1
  have hne2 := data.segmentAtoms_nonempty_of_bottomEnd_ne_emptyEnd b' hb2
  -- the good molecule on the segment of `b`
  have fromB : data.EndInAcyclic hpath b → data.incidence.BrokenNoLater R.steps b.1 b'.1 →
      ∃ i ∈ ctx.goodIndices (data.incidence.upRunPieces R.steps),
        ∃ (X : data.incidence.CutComponent) (p : data.incidence.Atom),
          (data.incidence.upRunPieces R.steps)[i]? = some X ∧ X.atoms = {p} ∧
          ¬ data.Cyclic hpath (data.compOf p) ∧
          ∃ c ∈ data.links.linkEnds L, p ∈ data.incidence.segmentAtoms c.1 := by
    intro hb hlater
    obtain ⟨i, hi, X, p, hX, hXp, hp, hpacyc⟩ := data.good_of_acyclic_end hpath hacyclic hreg htop
      hbottom h104 hfull hnoTop R ctx hb hlink hne hlater
    exact ⟨i, hi, X, p, hX, hXp, hpacyc, b, hbmem, hp⟩
  have fromB' : data.EndInAcyclic hpath b' → data.incidence.BrokenNoLater R.steps b'.1 b.1 →
      ∃ i ∈ ctx.goodIndices (data.incidence.upRunPieces R.steps),
        ∃ (X : data.incidence.CutComponent) (p : data.incidence.Atom),
          (data.incidence.upRunPieces R.steps)[i]? = some X ∧ X.atoms = {p} ∧
          ¬ data.Cyclic hpath (data.compOf p) ∧
          ∃ c ∈ data.links.linkEnds L, p ∈ data.incidence.segmentAtoms c.1 := by
    intro hb' hlater
    obtain ⟨i, hi, X, p, hX, hXp, hp, hpacyc⟩ := data.good_of_acyclic_end hpath hacyclic hreg htop
      hbottom h104 hfull hnoTop R ctx hb' hlink.symm hne' hlater
    exact ⟨i, hi, X, p, hX, hXp, hpacyc, b', hb'mem, hp⟩
  by_cases hB : data.EndInAcyclic hpath b <;> by_cases hB' : data.EndInAcyclic hpath b'
  · rcases data.incidence.brokenNoLater_or R.run R.fin_empty hne1 hne2 with h | h
    · exact fromB hB h
    · exact fromB' hB' h
  · have hcyc : ∀ q ∈ data.incidence.segmentAtoms b'.1, data.Cyclic hpath (data.compOf q) := by
      intro q hq
      by_contra hnot
      exact hB' ⟨q, hq, hnot⟩
    exact fromB hB (data.brokenNoLater_of_cyclic_partner hpath hacyclic R hB hne2 hcyc)
  · have hcyc : ∀ q ∈ data.incidence.segmentAtoms b.1, data.Cyclic hpath (data.compOf q) := by
      intro q hq
      by_contra hnot
      exact hB ⟨q, hq, hnot⟩
    exact fromB' hB' (data.brokenNoLater_of_cyclic_partner hpath hacyclic R hB' hne1 hcyc)
  · rcases hac with hac | hac
    · exact absurd hac hB
    · exact absurd hac hB'

/-- **`Z/8` good molecules from the links.** -/
theorem zCount_le_card_acyclicGoodIndices (hpath : data.incidence.LinePathWellFormed)
    (hacyclic : data.incidence.ParentAcyclic) (hreg : data.incidence.IsRegular)
    (htop : data.incidence.AtomsHaveTwoTopPorts) (hbottom : data.incidence.AtomsHaveTwoBottomPorts)
    (h104 : data.incidence.NoTwoOvSegments) (hfull : data.incidence.IsFull)
    (hnoTop : data.incidence.NoCTopFixedEnd) (h108 : data.AtMostTwoLinksPerEnd)
    (hloop : data.LinksLoopless) (R : data.CyclicFirstRun hpath) {d : ℕ}
    (ctx : RawIncidence.GoodnessContext d data.incidence) (hctx : ctx.links = data.links) :
    data.zCount hpath ≤
      8 * (data.acyclicGoodIndices hpath ctx (data.incidence.upRunPieces R.steps)).card := by
  classical
  set mol := data.incidence.upRunPieces R.steps with hmol
  -- the good molecule chosen for a link
  let P : data.incidence.Link → Prop := fun L =>
    ∃ i ∈ ctx.goodIndices mol, ∃ (X : data.incidence.CutComponent) (p : data.incidence.Atom),
      mol[i]? = some X ∧ X.atoms = {p} ∧ ¬ data.Cyclic hpath (data.compOf p) ∧
      ∃ c ∈ data.links.linkEnds L, p ∈ data.incidence.segmentAtoms c.1
  have hP : ∀ L ∈ data.zLinks hpath, P L := fun L hL =>
    data.zLink_good hpath hacyclic hreg htop hbottom h104 hfull hnoTop hloop R ctx hctx hL
  let φ : data.incidence.Link → ℕ := fun L => if h : P L then Classical.choose h else 0
  have hφ : ∀ L, P L → ∃ (X : data.incidence.CutComponent) (p : data.incidence.Atom),
      φ L ∈ data.acyclicGoodIndices hpath ctx mol ∧ mol[φ L]? = some X ∧ X.atoms = {p} ∧
      ∃ c ∈ data.links.linkEnds L, p ∈ data.incidence.segmentAtoms c.1 := by
    intro L h
    obtain ⟨hi, X, p, hX, hXp, hpacyc, c, hc, hp⟩ := Classical.choose_spec h
    have hφL : φ L = Classical.choose h := by simp only [φ, dite_eq_left h]
    refine ⟨X, p, ?_, by rw [hφL]; exact hX, hXp, c, hc, hp⟩
    rw [hφL, acyclicGoodIndices, Finset.mem_filter]
    exact ⟨hi, X, hX, p, by rw [hXp]; simp, hpacyc⟩
  unfold zCount
  refine Finset.card_le_mul_card_image_of_maps_to (f := φ) (fun L hL => ?_) 8 ?_
  · obtain ⟨_, _, hmem, _⟩ := hφ L (hP L hL)
    exact hmem
  intro i hi
  by_cases hfib : ((data.zLinks hpath).filter fun L => φ L = i).Nonempty
  · obtain ⟨L₀, hL₀⟩ := hfib
    obtain ⟨hL₀z, hφ₀⟩ := Finset.mem_filter.mp hL₀
    obtain ⟨X, p, _, hX, hXp, _⟩ := hφ L₀ (hP L₀ hL₀z)
    rw [hφ₀] at hX
    -- the fibre lies in the links at the bottom ends of the segments through `p`
    have hsub : ((data.zLinks hpath).filter fun L => φ L = i) ⊆
        (data.incidence.portsAtAtom p).biUnion fun r =>
          data.linksAt (hpath.lineEnds.bottomEndOf
            (data.incidence.lineOfEdge (data.incidence.portEdge r))) := by
      intro L hL
      obtain ⟨hLz, hφL⟩ := Finset.mem_filter.mp hL
      obtain ⟨X', p', _, hX', hXp', c, hc, hp'⟩ := hφ L (hP L hLz)
      rw [hφL, hX] at hX'
      obtain rfl := Option.some.inj hX'
      rw [hXp] at hXp'
      have hpp : p' = p := (Finset.singleton_inj.mp hXp').symm
      subst hpp
      obtain ⟨r, hratom, hrsame⟩ := (data.incidence.mem_segmentAtoms _ _).mp hp'
      rw [Finset.mem_biUnion]
      refine ⟨r, (data.incidence.mem_portsAtAtom _ _).mpr hratom, ?_⟩
      have hline := data.incidence.lineOfEdge_eq_of_sameMaximalOvSegment hrsame
      have hc' : hpath.lineEnds.bottomEndOf
          (data.incidence.lineOfEdge (data.incidence.portEdge r)) = c := by
        rw [← hline]; exact hpath.lineEnds.bottomEndOf_lineOfEdge c
      rw [linksAt, Finset.mem_filter, hc']
      exact ⟨Finset.mem_univ _, hc⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    calc ∑ r ∈ data.incidence.portsAtAtom p, (data.linksAt (hpath.lineEnds.bottomEndOf
            (data.incidence.lineOfEdge (data.incidence.portEdge r)))).card
        ≤ ∑ _r ∈ data.incidence.portsAtAtom p, 2 := Finset.sum_le_sum fun r _ => h108 _
      _ = 4 * 2 := by
          rw [Finset.sum_const, smul_eq_mul, data.incidence.card_portsAtAtom_eq_four htop hbottom]
  · rw [Finset.not_nonempty_iff_eq_empty] at hfib
    rw [hfib, Finset.card_empty]
    omega

/-! ## Empty ends are good -/

/-- The number of good empty ends, Definition 9.4(3f). -/
noncomputable def goodEmptyEndCount {d : ℕ} (ctx : RawIncidence.GoodnessContext d data.incidence) :
    ℕ :=
  (data.incidence.edgeFinset.filter ctx.IsGoodEmptyEnd).card

/-- **Every empty end is good** (Proposition 10.4 (9) applied to its root
particle line). -/
theorem goodEmptyEndCount_eq (h : data.WellFormed)
    (hB : ∀ layer, data.Definition320ClauseBAt h layer)
    (hspan : data.layers.AllParticleLinesHaveNonemptyLifespan)
    (h109 : data.Prop104NineTop h.linePathWellFormed) {d : ℕ}
    (ctx : RawIncidence.GoodnessContext d data.incidence) (hctx : ctx.links = data.links) :
    data.goodEmptyEndCount ctx = RawIncidence.GoodnessContext.emptyEndCount data.incidence := by
  classical
  unfold goodEmptyEndCount RawIncidence.GoodnessContext.emptyEndCount
  congr 1
  apply Finset.filter_congr
  intro e _
  refine ⟨fun hg => hg.1, fun he => ⟨he, ?_⟩⟩
  -- the line of the empty end is a root line meeting no component
  have hatoms := data.atomsOnLine_lineOfEdge_eq_empty_of_emptyEnd h he
  have hroot : data.incidence.lineOfEdge e ∈ data.rootLines :=
    (data.layers.mem_rootLines _).mpr (data.isRootLine_of_atomsOnLine_eq_empty h hB hspan hatoms)
  have hnomeet : ∀ W, ¬ data.LineMeetsUnivComponent W (data.incidence.lineOfEdge e) := by
    rintro W ⟨a, _, ha⟩
    have := (data.incidence.mem_atomsOnLine _ a).mpr ha
    rw [hatoms] at this
    exact Finset.notMem_empty a this
  rcases h109 _ hroot with ⟨_, _, _, W, hW, _⟩ | ⟨W, hW, _⟩ | ⟨p', hp', L, hL⟩
  · exact absurd hW (hnomeet W)
  · exact absurd hW (hnomeet W)
  · have hp'eq : p' = data.incidence.lineOfEdge e := by
      rcases hp' with h' | ⟨W, hW, _⟩
      · exact h'
      · exact absurd hW (hnomeet W)
    subst hp'eq
    set b : data.incidence.BottomEnd := ⟨e, data.incidence.emptyEnd_mem_bottomEndEdges he⟩ with hbdef
    have hbe : h.linePathWellFormed.lineEnds.bottomEndOf (data.incidence.lineOfEdge e) = b := by
      rw [hbdef]
      exact h.linePathWellFormed.lineEnds.bottomEndOf_lineOfEdge b
    rw [hbe] at hL
    obtain ⟨b'', hLb⟩ : ∃ b'' : data.incidence.BottomEnd,
        data.links.linkEnds L = Sym2.mk b b'' := by
      induction hLE : data.links.linkEnds L using Sym2.inductionOn with
      | hf x y =>
          rw [hLE, Sym2.mem_iff] at hL
          rcases hL with rfl | rfl
          · exact ⟨y, rfl⟩
          · exact ⟨x, Sym2.eq_swap⟩
    exact ⟨b''.1, e, b''.1, L, b.2, b''.2, by rw [hctx, hLb],
      data.incidence.sameMaximalOvSegment_refl _, data.incidence.sameMaximalOvSegment_refl _⟩

end MoleculeData

end Boltzmann.Molecule
