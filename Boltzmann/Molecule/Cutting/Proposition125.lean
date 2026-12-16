module

public import Boltzmann.Molecule.Cutting.Mono
public import Boltzmann.Molecule.Cutting.GainBranches
public import Boltzmann.Molecule.Cutting.Identity121
public import Boltzmann.Molecule.Cutting.Prop124Run
public import Boltzmann.Molecule.Cutting.PLExceptions
public import Boltzmann.Molecule.Cutting.ForestUnion

/-!
# Proposition 12.5: the three cutting Choices

Locked source: arXiv:2408.07818v3, proof of Proposition 12.5, printed pages
132-134.

The setting, printed page 132, verbatim:

> "Define `Q` to be the union of all connected omponents of `M_l'` that
> contain at least one strongly degenerate primitive pair `{n_j, n_j'}`. [...]
> Now we only need to cut `Q` into elementary molecules.  For each connected
> component `Q'` of `Q`, consider the clusters in `Q'` as defined in
> Proposition 10.4 (4) (i.e. ov-components of the set of C-atoms in `Q'`);
> denote these clusters by `Q_j`, then `Q'` is formed by joining these `Q_j`
> with O-atoms.  Denote by `X` the number of components of `Q`, and by `Y` the
> total number of `Q_j` that are cyclic (i.e. `rho(Q_j) > 0` or `Q_j` contains
> a cycle)."

## Choice 1, printed page 133, verbatim

> "Choice 1: in this choice we will gain from `X`.  For each component `Q'` of
> `Q`, choose one pair `{n_j, n_j'}` in it, then cut `{n_j, n_j'}` as free
> (Figure 45), which is a good `{44}` molecule due to the restrictions
> `|x_ej - x_e'j| <= eps^(1-v)` and `|v_ej - v_e'j| <= eps^(1-v)`.  Recall that
> `S_nj` is the set of descendants of `n_j`.  We next prove that `n_j'` has no
> ov-parent `q != n_j` that is a C-atom in `S_nj`.  In fact, if such a `q`
> exists, then `q` is a descendant of `n_j`, so there exist a path from `n_j`
> to `q` by iteratively taking children.  This path forms a cycle together with
> the ov-segments from `q` to `n_j'` and from `n_j'` to `n_j`.  As the cycle
> belongs to a single layer `M_l'`, by Proposition 10.4 (3) it must be formed
> by ov-segments connecting C-atoms; in particular, by considering the path
> between `n_j` and `q`, we see that the `q_j` must exist as in Definition
> 12.4, so `{n_j, n_j'}` is not primitive, contradicting our assumption that
> `{n_j, n_j'}` is a strongly degenerate primitive pair.
>   Now, we have proved that the above `q` does not exist; this implies that,
> after cutting `{n_j, n_j'}` as free, there is no C-top fixed end in
> `Q'\S_nj` (recall that `n_j' in S_nj`), and no C-bottom fixed end in `S_nj`,
> in particular the monotonicity property (MONO) in Proposition 12.2 is true.
> Since this property is preserved under UP, we can then repeat the steps in
> Definition 12.1 (3) and subsequently apply UP to the rest of `Q'` to cut it
> into elementary molecules.  By applying this to each component `Q'` of `Q`,
> we obtain `#good >= X` and `#{4} = 0`."

## Choice 2, printed pages 133-134, verbatim

> "Choice 2: in this choice we will gain from `Y`.  For each component `Q'` of
> `Q`, let `Q_j` be the clusters in `Q'` defined as above, which are joined by
> O-atoms to form the full component `Q'`.  For convenience, we allow some
> `Q_j` to be empty ends (where joining an edge with an empty end simply means
> creating an O-atom in the interior of this edge, and drawing two serial free
> ends at this O-atom).  We may reorder them as follows: first choose `Q_1`
> arbitrarily, and each time choose one remaining cluster `Q_j` that is joined
> with some `Q_j'` (`j' < j`) by some O-atom (such `Q_j` must exist because
> `Q'` is connected).
>   In this case, suppose (for the sake of contradiction) that `Q_j` is joined
> with the clusters `Q_j'` (`j' < j`) by two different O-atoms `p_1` and `p_2`,
> then we get a cycle by collecting (i) the two non-serial ov-segments
> connecting `p_1` to C-atoms `n_1 in Q_j` and `m_1 in Q_j1` (`j_1 < j`), and
> the same for `p_2` (with `n_2 in Q_j` and `m_2 in Q_j2` (`j_2 < j`)), (ii)
> the ov-segments connecting `n_1` to `n_2` via O-atoms and C-atoms in `Q_j`,
> and (iii) the ov-segments `m_1` to `m_2` via O-atoms and C-atoms in `Q_j'`
> (`j' < j`) (note that `Q_j1` is indirectly joined to `Q_j2` by a sequence of
> O-atoms due to our construction).  In this way we get a cycle in `Q'` with an
> O-atom `p_1` such that the two bonds of this cycle at `p_1` are not serial,
> contradicting Proposition 10.4 (3).
>   By the above arguments, we have reordered the `Q_j` such that each `Q_j` is
> joined with exactly one `Q_j'` (`j' < j`) by exactly one O-atom, say `p_j`.
> We then cut `Q_1` as free, which creates the unique deg 3 atom `p_2` in an
> ov-segment connecting two C-atoms in `Q_2` (as `p_2` is the only atom joining
> `Q_2` with `Q_1`); then we cut `Q_2 u {p_2}` as free, after which we have the
> unique deg 3 atom `p_3` in an ov-segment connecting two C-atoms in `Q_3` (as
> `p_3` is the only atom joining `Q_3` with `Q_1 u Q_2`), and so on, see Figure
> 46.  Note that when we cut each `Q_j u {p_j}`, it always contains at most one
> deg 3 atom (i.e. `p_j` if `j >= 2` and none if `j = 1`), so by Proposition
> 12.2 (4), we can subsequently cut it into elementary molecules using UP or
> DOWN depending on whether the unique fixed end is bottom or top, and get a
> good molecule for each `Q_j` that is cyclic.
>   By applying the above process to each component `Q'` of `Q`, we obtain
> `#good >= Y` (number of cyclic `Q_j`) and `#{4} <= X` (total number of
> components).  We note that strongly degenerate and primitive is not used in
> this part."

## Choice 3, printed page 134, verbatim

> "Choice 3: in this choice we will gain from `A`.  For each component `Q'` of
> `Q`, we cut it as free using UP.  To analyze this choice, for each `Q'`, we
> define the quantity `sigma = #bo/fr - 3|Q'|` as in the proof of Proposition
> 12.2 (3).  By the same arguments there, we get
>
>       `#{4} - (#{2} + #{33A}) = sigma_init = |Q'| - #bond`             (12.8)
>
> (note that initially `Q'` has no deg 3 atom), where `#bond` is the number of
> bonds in `Q'`.  To calculate `sigma_init`, assume `Q'` is formed by joining
> `q` C-molecules with `q - 1` O-atoms as discussed in Choice 2, then we have
>
>   `sigma_init = |Q'| - #bond = sum_j (1 - rho(Q_j)) - (q - 1)
>                              = 1 - sum_j rho(Q_j)`,                    (12.9)
>
> where `rho(Q_j)` is the circuit rank of the C-molecule `Q_j` (to see this,
> just note that joining two C-molecules by an O-atom decreases the value of
> `|Q'| - #bond` by 1 as it increases `|Q'|` by 1 and increases `-#bond` by 2,
> while value of `|Q'| - #bond` before introducing any O-atom equals
> `sum_j (1 - rho(Q_j))` by definition).
>   Now by adding up (12.8) and (12.9) for each component `Q'`, and note that
> `0 <= rho(Q_j) <= Gamma` with `rho(Q_j) > 0` if and only if `Q_j` is cyclic,
> we conclude that
>
>       `#{4} - (#{2} + #{33A}) >= X - Gamma . Y`
>
> (recall `X` is the number of components `Q'`, and `Y` is the number of cyclic
> `Q_j`); since also `#{4} <= X`, we then have
>
>   `(number of molecules that are not {3}) = #{4} + (#{2} + #{33A})
>                                           <= X + Gamma . Y`.
>
> In particular, by excluding this many exceptions, we see that the number of
> pairs `{n_j, n_j'}` such that both `n_j` and `n_j'` are cut as `{3}`
> molecules is at least `L^(-1) . A - 2(X + Gamma Y)`. [...]  In this way we
> get `#good >= L^(-1) . A - 2(X + Gamma Y)` and `#{4} <= X`."

## What this module proves, and what it carries

Choice 1: the printed argument that the C-atom `q` cannot exist
(`p125_not_cAtom_ovParent_of_primitive`); the goodness of the `{44}` molecule
in the state of Choice 1 (`p125_goodFortyFour_of_cut_free`); its consequence
that (MONO) holds after the `{44}` cut (`p125_monoProperty_after_pair`) and
persists along the subsequent execution of UP
(`p125_monoProperty_of_upReaches_after_pair`, through `monoProperty_step`);
and the count `#good >= X`, `#{4} = 0` (`p125_choiceOne_counts`).

Choice 2: the reordering of the clusters, as a legal-step relation with a
strictly decreasing measure and a terminating execution
(`P125OrderStep`, `p125_orderStep_card_lt`, `p125_exists_orderStep`,
`p125_exists_terminal_orderRun`, `p125_exists_joinOrder`); the printed
contradiction showing that the joining O-atom and the earlier cluster it
reaches are unique (`p125_joiner_unique`, `p125_exactly_one_joinerBelow`,
`p125_no_joinerBelow_of_rank_eq_zero`, which is "`p_j` if `j >= 2` and none if
`j = 1`"); the good molecule of a cyclic cluster through Proposition 12.2(4)
(`p125_choiceTwo_goodPiece_of_prop124`); and the counts `#good >= Y`,
`#{4} <= X` (`p125_choiceTwo_counts`).

Choice 3: identity (12.8) (`p125_identity_twelve_eight`); identity (12.9) as
an induction over the `q` clusters (`p125_sigma_assemble`,
`p125_identity_twelve_nine`, `p125_twelve_nine_first_form`); and the
consequences `#{4} - (#{2} + #{33A}) >= X - Gamma . Y`,
`#{4} + (#{2} + #{33A}) <= X + Gamma . Y` (`p125_choiceThree_counts`) and
`#good >= L^(-1) . A - 2(X + Gamma Y)` (`p125_choiceThree_good_count`).

Carried as named hypotheses, never proved here:

* Proposition 10.4(3) in the two forms the printed proof uses, namely
  `p125Prop104Three` for Choice 1 (the two bonds at each O-atom on the specified in-layer return walk are serial) and `p125NoCycleThrough` for Choice 2 (no cycle of the cluster graph
  passes through a joining O-atom; the transport of a cluster cycle back into
  the printed cycle of `Q'` through the ov-segments (i)-(iii) is not
  formalized);
* Definition 3.11's cluster decomposition, as the data `P125Joining`: which
  clusters a component has, which O-atoms join them, and that a joining O-atom
  joins exactly two distinct clusters;
* Proposition 12.2(2) in the counting form `#{4} <= 1` per component, with
  `#{4} = 1` only for a component all of whose atoms still have degree 4;
* the estimate half of Proposition 12.5, which is analytic and lives in
  `GainBranches.lean` as `proposition125Estimate`.

Not formalized, and not needed by anything proved here: the identification of
the deg 3 atoms of the piece `Q_j u {p_j}` with the joining O-atoms reaching
the already cut part (Choice 2 proves the count of those joining O-atoms, not
the degrees), and the identification of `stateBondCount` of `SigmaCount.lean` with
`bondNumberWithin` of Definition 3.13, so that (12.8) and (12.9) are proved
separately rather than chained at the level of one molecule.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## Choice 1, printed page 133: the C-atom `q` does not exist -/

/-- **The printed descent from `n_j` to `q`, with the seriality Proposition
10.4(3) supplies at its O-atoms.**

Printed page 133:

> "there exist a path from `n_j` to `q` by iteratively taking children."

`M.P125SerialPath a b e` says that `b` is reached from `a` by bond steps, that
`e` is the last of those bonds, so that `e` sits at the top of `b`, and that
at every atom strictly between `a` and `b` that is an O-atom the two bonds of
the path there are serial.  The seriality is not part of the printed descent
itself: it is what the "in particular" clause of Proposition 10.4(3) adds,
once the descent is closed into a cycle inside one layer. -/
inductive P125SerialPath (M : RawIncidence) :
    M.Atom → M.Atom → M.Edge → Prop
  /-- A descent of a single bond. -/
  | single {a b : M.Atom} {e : M.Edge} :
      M.ParentVia e a b → P125SerialPath M a b e
  /-- One further bond, serial with the previous one at an O-atom. -/
  | cons {a b c : M.Atom} {e f : M.Edge} :
      P125SerialPath M a b e → M.ParentVia f b c →
      (M.atomKind b = .O → M.OSerialNext f e) →
      P125SerialPath M a c f

/-- The last bond of such a descent sits at the top of its endpoint, and the
atom above it is reached from the start of the descent. -/
theorem p125_serialPath_last (M : RawIncidence) {a b : M.Atom} {e : M.Edge}
    (h : M.P125SerialPath a b e) :
    ∃ x : M.Atom, M.ParentVia e x b ∧
      Relation.ReflTransGen M.Parent a x := by
  induction h with
  | @single _ _ hvia => exact ⟨a, hvia, Relation.ReflTransGen.refl⟩
  | @cons b _ e _ _ hvia _ ih =>
      obtain ⟨x, hx, hax⟩ := ih
      exact ⟨b, hvia, hax.tail ⟨e, hx⟩⟩

/-- **The collapse of the printed descent into ov-segments**, which is the
content of Proposition 10.4(3) that Choice 1 uses:

> "it must be formed by ov-segments connecting C-atoms."

Along a descent whose O-atoms are serial, the C-atoms are consecutive
ov-children: the descent runs from `a` to its last C-atom `c` by a chain of
ov-child steps through C-atoms, and the bonds after `c` all lie on one maximal
ov-segment, so that `c` is an ov-parent of the endpoint.  No atom of the
descent is claimed to be a C-atom; the O-atoms are exactly the interior atoms
of these ov-segments. -/
theorem p125_serialPath_collapse (M : RawIncidence) {a b : M.Atom}
    {e : M.Edge} (h : M.P125SerialPath a b e) :
    ∃ c : M.Atom, (c = a ∨ Relation.TransGen M.OvCStep a c) ∧
      ∃ u : M.Edge, M.EdgeAtAtomOnSide c .bottom u ∧
        Relation.ReflTransGen M.OSerialNext e u := by
  induction h with
  | @single _ e hvia =>
      exact ⟨a, Or.inl rfl, e, hvia.2.1, Relation.ReflTransGen.refl⟩
  | @cons b _ e _ hpath hvia hser ih =>
      obtain ⟨c₀, hc₀, u, hu, hchain⟩ := ih
      cases hkind : M.atomKind b with
      | C =>
          obtain ⟨_, hx, _⟩ := M.p125_serialPath_last hpath
          have hstep : M.OvCStep c₀ b := ⟨⟨u, e, hu, hx.2.2, hchain⟩, hkind⟩
          refine ⟨b, ?_, _, hvia.2.1, Relation.ReflTransGen.refl⟩
          rcases hc₀ with rfl | hc₀
          · exact Or.inr (Relation.TransGen.single hstep)
          · exact Or.inr (hc₀.tail hstep)
      | O =>
          exact ⟨c₀, hc₀, u, hu,
            Relation.ReflTransGen.head (hser hkind) hchain⟩

/-- **"we see that the `q_j` must exist as in Definition 12.4".**  A printed
descent that ends at a C-atom is a chain of ov-child steps through C-atoms,
which is the chain `q_1, ..., q_r` of Definition 12.4. -/
theorem p125_transGen_ovCStep_of_serialPath (M : RawIncidence)
    {a b : M.Atom} {e : M.Edge} (h : M.P125SerialPath a b e)
    (hC : M.atomKind b = .C) : Relation.TransGen M.OvCStep a b := by
  obtain ⟨c, hc, u, hu, hchain⟩ := M.p125_serialPath_collapse h
  obtain ⟨_, hx, _⟩ := M.p125_serialPath_last h
  have hov : M.OvParent c b := ⟨u, e, hu, hx.2.2, hchain⟩
  rcases hc with rfl | hc
  · exact Relation.TransGen.single ⟨hov, hC⟩
  · exact hc.tail ⟨hov, hC⟩

/-- **Proposition 10.4(3), carried as a named hypothesis**, printed page 96,
verbatim:

> "Any cycle in a single layer `M_l'` must be formed by ov-segments connecting
> C-atoms in the same cluster.  In particular, for any cycle in a single layer
> `M_l'` and any O-atom in this cycle, the two bonds of the cycle at this
> O-atom must be serial.  see Figure 18."

What is carried here is the "in particular" clause, for the cycles the printed
proof of Choice 1 builds:

> "This path forms a cycle together with the ov-segments from `q` to `n_j'`
> and from `n_j'` to `n_j`.  As the cycle belongs to a single layer `M_l'` ..."

`n`, `n'` and `q` are the printed `n_j`, `n_j'` and `q`, so the cycle is a
descent by bonds from `n` to `q`, closed by the ov-segment from `q` to `n'`
and the ov-segment from `n'` to `n`; the hypothesis `atomLayer n = atomLayer
n'` is the printed "the cycle belongs to a single layer".  `x` is an O-atom of
the cycle lying on the descent, `y` and `z` are its neighbours there, and `e`
and `f` are the two bonds of the cycle at `x`; the conclusion carried is that
`e` and `f` are serial.

Nothing is carried about the atoms of the descent being C-atoms: Proposition
10.4(3) explicitly admits O-atoms on the cycle, and a molecule with a serial
O-atom between two atoms of one layer would falsify any such reading.  That
the O-atoms of the cycle are interior to its ov-segments, and hence that the
`q_j` of Definition 12.4 exist, is proved from this hypothesis in
`p125_serialPath_collapse` and `p125_transGen_ovCStep_of_serialPath`.

PRINTED-TEXT NOTE, recorded and not corrected.  The printed "path from `n_j`
to `q` by iteratively taking children" need not be injective, so what it
closes up into is a closed walk rather than a cycle; the hypothesis is stated
for every such descent, which is how the printed proof uses it. -/
def p125Prop104Three (M : RawIncidence) (data : LayerData M) : Prop :=
  ∀ (n n' q x y z : M.Atom) (e f : M.Edge),
    data.atomLayer n = data.atomLayer n' → M.OvParent n n' →
    M.OvParent q n' → M.atomKind x = .O →
    Relation.ReflTransGen M.Parent n y → M.ParentVia e y x →
    M.ParentVia f x z → Relation.ReflTransGen M.Parent z q →
    M.OSerialNext f e

/-- **Choice 1, printed page 133.**

> "In fact, if such a `q` exists, then `q` is a descendant of `n_j`, so there
> exist a path from `n_j` to `q` by iteratively taking children."

Every descent by bonds from `n` to `q` is a printed descent in the sense of
`P125SerialPath`, because Proposition 10.4(3) makes the two bonds at each of
its O-atoms serial. -/
theorem p125_exists_serialPath (M : RawIncidence) {data : LayerData M}
    (h104 : M.p125Prop104Three data) {n n' q : M.Atom}
    (hlayer : data.atomLayer n = data.atomLayer n')
    (hov : M.OvParent n n') (hqov : M.OvParent q n') {b : M.Atom}
    (hreach : Relation.TransGen M.Parent n b)
    (hbq : Relation.ReflTransGen M.Parent b q) :
    ∃ e : M.Edge, M.P125SerialPath n b e := by
  revert hbq
  induction hreach with
  | @single _ hstep =>
      intro _
      obtain ⟨e, hvia⟩ := hstep
      exact ⟨e, P125SerialPath.single hvia⟩
  | @tail b c _ hstep ih =>
      intro hcq
      obtain ⟨f, hvia⟩ := hstep
      obtain ⟨e, hpath⟩ := ih (Relation.ReflTransGen.head ⟨f, hvia⟩ hcq)
      refine ⟨f, P125SerialPath.cons hpath hvia ?_⟩
      intro hO
      obtain ⟨x, hx, hnx⟩ := M.p125_serialPath_last hpath
      exact h104 n n' q b x c e f hlayer hov hqov hO hnx hx hvia hcq

/-- **Choice 1, printed page 133**, verbatim:

> "We next prove that `n_j'` has no ov-parent `q != n_j` that is a C-atom in
> `S_nj`.  In fact, if such a `q` exists, then `q` is a descendant of `n_j`,
> so there exist a path from `n_j` to `q` by iteratively taking children.
> This path forms a cycle together with the ov-segments from `q` to `n_j'` and
> from `n_j'` to `n_j`.  As the cycle belongs to a single layer `M_l'`, by
> Proposition 10.4 (3) it must be formed by ov-segments connecting C-atoms; in
> particular, by considering the path between `n_j` and `q`, we see that the
> `q_j` must exist as in Definition 12.4, so `{n_j, n_j'}` is not primitive."

The printed hypothesis "that is a C-atom" is `hqC`, and it is genuinely
needed: `q` is the last atom of the descent, and Proposition 10.4(3) does not
make it a C-atom, since it admits O-atoms on the cycle. -/
theorem p125_not_cAtom_ovParent_of_primitive (M : RawIncidence)
    {data : LayerData M} (h104 : M.p125Prop104Three data)
    {S : Finset M.Atom} {n n' q : M.Atom}
    (hprim : M.IsPrimitivePair data n n') (hq : q ∈ M.descendantsIn S n)
    (hqn : q ≠ n) (hqC : M.atomKind q = .C) (hqov : M.OvParent q n') :
    False := by
  classical
  have hprec : Relation.TransGen M.Parent n q := by
    rcases ((M.mem_descendantsIn S n q).mp hq).2 with hEq | hprec
    · exact absurd hEq hqn
    · exact hprec
  obtain ⟨e, hpath⟩ :=
    M.p125_exists_serialPath h104 hprim.1 hprim.2.1 hqov hprec
      Relation.ReflTransGen.refl
  exact hprim.2.2
    ⟨q, M.p125_transGen_ovCStep_of_serialPath hpath hqC, hqov⟩

/-! ## Choice 1: (MONO) after the `{44}` cut -/

/-- **Choice 1, printed page 133.**

> "this implies that, after cutting `{n_j, n_j'}` as free, there is no C-top
> fixed end in `Q'\S_nj` (recall that `n_j' in S_nj`), and no C-bottom fixed
> end in `S_nj`, in particular the monotonicity property (MONO) in Proposition
> 12.2 is true."

The state is the one the printed proof leaves behind: the component `Q` with
the pair removed, the surviving part of `S_nj` as the focus of Definition
12.1(3), and `n_j` as its anchor.  `hfree` is "cut `Q` as free": before the
pair is cut, no port of `Q` carries a fixed end. -/
theorem p125_monoProperty_after_pair (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    {data : LayerData M} (h104 : M.p125Prop104Three data)
    {Q : Finset M.Atom} {n n' : M.Atom}
    (hfree : ∀ p : M.Port, M.portAtom p ∈ Q →
      M.portForm Q p ≠ .nonemptyEnd .fixed)
    (hprim : M.IsPrimitivePair data n n') :
    M.MonoProperty ⟨Q \ {n, n'}, M.descendantsIn Q n \ {n, n'}, {n}⟩ := by
  classical
  have hsub : Q \ {n, n'} ⊆ Q := Finset.sdiff_subset
  constructor
  · intro p hmem hC hside hfix
    rw [Finset.mem_sdiff, Finset.mem_sdiff] at hmem
    obtain ⟨⟨hdesc, hpair⟩, hanchor⟩ := hmem
    have hQ : M.portAtom p ∈ Q := M.descendantsIn_subset Q n hdesc
    have hne : M.portAtom p ≠ n := by
      intro hEq
      exact hanchor (Finset.mem_singleton.mpr hEq)
    obtain ⟨b, hbQ, hbT, hov, _, _, _⟩ :=
      M.exists_cut_ovChild_of_newlyFixed_bottom hpath hsub hC hside
        (Finset.mem_sdiff.mpr ⟨hQ, hpair⟩) (hfree p hQ) hfix
    have hbpair : b = n ∨ b = n' := by
      by_cases hEq : b = n
      · exact Or.inl hEq
      · by_cases hEq' : b = n'
        · exact Or.inr hEq'
        · exact absurd (Finset.mem_sdiff.mpr ⟨hbQ, by simp [hEq, hEq']⟩) hbT
    have hovParent : M.OvParent (M.portAtom p) b :=
      M.ovParent_of_ovParentIn hov
    rcases hbpair with rfl | rfl
    · have h₁ : M.Precedes b (M.portAtom p) :=
        M.precedes_of_ovParent hpath hovParent
      have h₂ : M.Precedes (M.portAtom p) b := by
        rcases ((M.mem_descendantsIn Q b (M.portAtom p)).mp hdesc).2 with
          hEq | h
        · exact absurd hEq hne
        · exact h
      exact hacyclic b (Relation.TransGen.trans h₂ h₁)
    · exact M.p125_not_cAtom_ovParent_of_primitive h104 hprim hdesc hne hC
        hovParent
  · intro p hmem hC hside hfix
    rw [Finset.mem_sdiff, Finset.mem_sdiff] at hmem
    obtain ⟨⟨hQ, hpair⟩, hnotD⟩ := hmem
    have hne : M.portAtom p ≠ n := by
      intro hEq
      exact hpair (by simp [hEq])
    have hnotdesc : M.portAtom p ∉ M.descendantsIn Q n := by
      intro hdesc
      exact hnotD (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hdesc, hpair⟩,
        fun hmem' => hne (Finset.mem_singleton.mp hmem')⟩)
    obtain ⟨b, hbQ, hbT, hov, _, _, _⟩ :=
      M.exists_cut_ovParent_of_newlyFixed_top hpath hsub hC hside
        (Finset.mem_sdiff.mpr ⟨hQ, hpair⟩) (hfree p hQ) hfix
    have hbpair : b = n ∨ b = n' := by
      by_cases hEq : b = n
      · exact Or.inl hEq
      · by_cases hEq' : b = n'
        · exact Or.inr hEq'
        · exact absurd (Finset.mem_sdiff.mpr ⟨hbQ, by simp [hEq, hEq']⟩) hbT
    have hovParent : M.OvParent b (M.portAtom p) :=
      M.ovParent_of_ovParentIn hov
    have hprec : M.Precedes (M.portAtom p) n := by
      rcases hbpair with rfl | rfl
      · exact M.precedes_of_ovParent hpath hovParent
      · exact Relation.TransGen.trans
          (M.precedes_of_ovParent hpath hprim.2.1)
          (M.precedes_of_ovParent hpath hovParent)
    exact hnotdesc ((M.mem_descendantsIn Q n _).mpr ⟨hQ, Or.inr hprec⟩)


/-- The structural invariant of Definition 12.1 for the state Choice 1 leaves
behind: the focus is the surviving part of `S_nj`, recorded by the anchor
`n_j`, which has itself already been cut. -/
theorem p125_upInvariant_after_pair (M : RawIncidence) {Q : Finset M.Atom}
    {n n' : M.Atom} :
    M.UpInvariant ⟨Q \ {n, n'}, M.descendantsIn Q n \ {n, n'}, {n}⟩ := by
  classical
  refine ⟨?_, Or.inr ⟨n, rfl, ?_⟩, ?_⟩
  · intro x hx
    rw [Finset.mem_sdiff] at hx ⊢
    exact ⟨M.descendantsIn_subset Q n hx.1, hx.2⟩
  · exact (M.descendantsIn_sdiff Q {n, n'} n).symm
  · intro m hanchor hm
    have hmn : m = n := (Finset.singleton_injective hanchor).symm
    rw [Finset.mem_sdiff] at hm
    exact absurd (by simp [hmn] : m ∈ ({n, n'} : Finset M.Atom)) hm.2

/-- **Choice 1, printed page 133.**

> "Since this property is preserved under UP, we can then repeat the steps in
> Definition 12.1 (3) and subsequently apply UP to the rest of `Q'` to cut it
> into elementary molecules."

(MONO) holds at every state reachable from the one left behind by the `{44}`
cut, by `monoProperty_step` through `monoProperty_upReaches`. -/
theorem p125_monoProperty_of_upReaches_after_pair (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {data : LayerData M}
    (h104 : M.p125Prop104Three data) {Q : Finset M.Atom} {n n' : M.Atom}
    (hfree : ∀ p : M.Port, M.portAtom p ∈ Q →
      M.portForm Q p ≠ .nonemptyEnd .fixed)
    (hprim : M.IsPrimitivePair data n n') {st : UpState M}
    (hreach :
      M.UpReaches ⟨Q \ {n, n'}, M.descendantsIn Q n \ {n, n'}, {n}⟩ st) :
    M.MonoProperty st :=
  (M.monoProperty_upReaches hpath hacyclic hreg htop hbottom hreach
    M.p125_upInvariant_after_pair
    (M.p125_monoProperty_after_pair hpath hacyclic h104 hfree hprim)).2

/-! ## Choice 1: the count `#good >= X` and `#{4} = 0` -/

/-- A state is full in the sense of Proposition 12.2(2) when every atom of it
still has degree 4, that is, carries no fixed end. -/
def p125AllDegreeFour (M : RawIncidence) (S : Finset M.Atom) : Prop :=
  ∀ a ∈ S, M.degreeIn S a = 4

/-- **Cutting the pair breaks the ov-segments through it.**  Any ov-neighbour
of a cut atom has degree at most 3 afterwards, because the maximal ov-segment
joining them is no longer intact.  This is why the state Choice 1 leaves
behind is not full, and hence why Choice 1 produces no `{4}` molecule. -/
theorem p125_degreeIn_le_three_of_ovNeighbour (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {Q T : Finset M.Atom} {n a : M.Atom}
    (hnT : n ∉ T) (hov : M.OvParentIn Q n a ∨ M.OvParentIn Q a n) :
    M.degreeIn T a ≤ 3 := by
  classical
  rcases hov with ⟨p, hatom, _, _, _, hsees⟩ | ⟨p, hatom, _, _, _, hsees⟩
  · have hmem : a ∈ M.segmentAtoms (M.portEdge p) :=
      M.mem_segmentAtoms_of_seesAtom hsees
    obtain ⟨r, hratom, hrsame⟩ := (M.mem_segmentAtoms _ a).mp hmem
    refine M.degreeIn_le_three_of_broken hpath htop hbottom hratom ?_
    intro hintact
    refine hnT (hintact ?_)
    rw [← M.segmentAtoms_congr hrsame, ← hatom]
    exact M.portAtom_mem_segmentAtoms p
  · refine M.degreeIn_le_three_of_broken hpath htop hbottom hatom ?_
    intro hintact
    exact hnT (hintact (M.mem_segmentAtoms_of_seesAtom hsees))

/-- The state Choice 1 leaves behind is not full: the ov-neighbour of the cut
pair supplied by the connectedness of the component has degree at most 3. -/
theorem p125_not_allDegreeFour_after_pair (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {Q T : Finset M.Atom} {n a : M.Atom}
    (hnT : n ∉ T) (haT : a ∈ T)
    (hov : M.OvParentIn Q n a ∨ M.OvParentIn Q a n) :
    ¬ M.p125AllDegreeFour T := by
  intro hfull
  have hle := M.p125_degreeIn_le_three_of_ovNeighbour hpath htop hbottom hnT hov
  have := hfull a haT
  omega

/-- **Choice 1, the count**, printed page 133, verbatim:

> "By applying this to each component `Q'` of `Q`, we obtain `#good >= X` and
> `#{4} = 0`."

`X` is the number of components, each of which contributes the good `{44}`
molecule `pair i`; distinct components contribute distinct good molecules
because their atom sets are disjoint.  `h122le` and `h122full` are Proposition
12.2(2), carried, and `hnotfull` is
`p125_not_allDegreeFour_after_pair` applied to each component. -/
theorem p125_choiceOne_counts {ι : Type*} (M : RawIncidence)
    (comps : Finset ι) (pair : ι → Finset M.Atom)
    (goods : Finset (Finset M.Atom)) (fourOf : ι → ℕ)
    (state : ι → Finset M.Atom)
    (hne : ∀ i ∈ comps, (pair i).Nonempty)
    (hdisj : ∀ i ∈ comps, ∀ j ∈ comps, i ≠ j → Disjoint (pair i) (pair j))
    (hgood : ∀ i ∈ comps, pair i ∈ goods)
    (h122le : ∀ i ∈ comps, fourOf i ≤ 1)
    (h122full : ∀ i ∈ comps, fourOf i = 1 → M.p125AllDegreeFour (state i))
    (hnotfull : ∀ i ∈ comps, ¬ M.p125AllDegreeFour (state i)) :
    comps.card ≤ goods.card ∧ ∑ i ∈ comps, fourOf i = 0 := by
  classical
  constructor
  · refine Finset.card_le_card_of_injOn pair hgood ?_
    intro i hi j hj hEq
    rw [Finset.mem_coe] at hi hj
    by_contra hne'
    obtain ⟨x, hx⟩ := hne i hi
    exact (Finset.disjoint_left.mp (hdisj i hi j hj hne')) hx (hEq ▸ hx)
  · refine Finset.sum_eq_zero fun i hi => ?_
    have h1 := h122le i hi
    have h2 : fourOf i ≠ 1 := fun hEq => hnotfull i hi (h122full i hi hEq)
    omega



/-! ## Choice 1: the `{44}` molecule cut out of the component is good -/

/-- **"then cut `{n_j, n_j'}` as free"**: in the state `Q` obtained by cutting
the component as free, no maximal ov-segment through an atom of `Q` is broken,
because a broken segment would leave a fixed end at that atom. -/
theorem p125_segmentIntact_of_noFixedEnd (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {Q : Finset M.Atom}
    (hfree : ∀ p : M.Port, M.portAtom p ∈ Q →
      M.portForm Q p ≠ .nonemptyEnd .fixed) {r : M.Port}
    (hr : M.portAtom r ∈ Q) : M.SegmentIntact Q (M.portEdge r) := by
  classical
  by_contra hbroken
  cases hkind : M.atomKind (M.portAtom r) with
  | C => exact hfree r hr (M.portForm_of_broken_cAtom hbroken hkind)
  | O =>
      cases hside : M.portSide r with
      | bottom =>
          exact hfree r hr
            (M.portForm_of_broken_oAtom_bottom hbroken hkind hside)
      | top =>
          have hwserial : M.SerialPortsAt r (M.serialPartner hpath r) :=
            M.serialPortsAt_serialPartner hpath r
          have hwatom : M.portAtom (M.serialPartner hpath r) =
              M.portAtom r := hwserial.1.symm
          have hwside : M.portSide (M.serialPartner hpath r) = .bottom :=
            Side.eq_of_ne_of_ne hwserial.2.1
              (by rw [hside]; exact fun h => Side.noConfusion h)
          have hwsame : M.SameMaximalOvSegment (M.portEdge r)
              (M.portEdge (M.serialPartner hpath r)) :=
            M.sameMaximalOvSegment_of_serialPortsAt hkind hwserial
          refine hfree (M.serialPartner hpath r) (hwatom ▸ hr) ?_
          refine M.portForm_of_broken_oAtom_bottom ?_ (hwatom ▸ hkind) hwside
          exact fun hint => hbroken ((M.segmentIntact_congr Q hwsame).mpr hint)

/-- **Choice 1, printed page 133.**

> "then cut `{n_j, n_j'}` as free (Figure 45), which is a good `{44}` molecule
> due to the restrictions `|x_ej - x_e'j| <= eps^(1-v)` and
> `|v_ej - v_e'j| <= eps^(1-v)`."

Definition 12.4(ii)-(iii) delivers goodness for the pair cut as free out of the
whole molecule; `definition124_goodFortyFour_of_segmentsIntact` of
`GainBranches.lean` transports it to any state in which the segments at the
pair are intact, and the state of Choice 1 is such a state because the
component was cut as free. -/
theorem p125_goodFortyFour_of_cut_free (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {data : LayerData M} {d : ℕ}
    {D : M.SplittingData d} {Q : Finset M.Atom} {n n' : M.Atom} (hne : n ≠ n')
    (hfree : ∀ p : M.Port, M.portAtom p ∈ Q →
      M.portForm Q p ≠ .nonemptyEnd .fixed)
    (hn : n ∈ Q) (hn' : n' ∈ Q) (hpiece : M.PieceIsFortyFour Q {n, n'})
    (h : M.definition124IsStronglyDegenerate data D n n') :
    M.GoodFortyFour Q {n, n'} D := by
  refine M.definition124_goodFortyFour_of_segmentsIntact hne ?_ hpiece h
  intro p hp
  refine M.p125_segmentIntact_of_noFixedEnd hpath hfree ?_
  rcases hp with hEq | hEq
  · exact hEq ▸ hn
  · exact hEq ▸ hn'

/-! ## Choice 2, printed page 133: the cluster decomposition of a component -/

/-- **Definition 3.11's cluster decomposition of one component `Q'`**, carried
as data, printed page 132:

> "consider the clusters in `Q'` as defined in Proposition 10.4 (4) (i.e.
> ov-components of the set of C-atoms in `Q'`); denote these clusters by
> `Q_j`, then `Q'` is formed by joining these `Q_j` with O-atoms."

`clusters` are the `Q_j` and `joiners` are the O-atoms joining them; a joining
O-atom joins exactly the two distinct clusters reached by its two non-serial
ov-segments.  The printed convention "we allow some `Q_j` to be empty ends" is
covered, since nothing here assumes that a cluster contains a C-atom. -/
structure P125Joining (β γ : Type*) where
  /-- The clusters `Q_j` of the component. -/
  clusters : Finset β
  /-- The O-atoms joining the clusters. -/
  joiners : Finset γ
  /-- The cluster reached along one of the two ov-segments at a joining
  O-atom. -/
  sideOne : γ → β
  /-- The cluster reached along the other ov-segment at a joining O-atom. -/
  sideTwo : γ → β
  /-- The first side of a joining O-atom is a cluster of the component. -/
  sideOne_mem : ∀ p ∈ joiners, sideOne p ∈ clusters
  /-- The second side of a joining O-atom is a cluster of the component. -/
  sideTwo_mem : ∀ p ∈ joiners, sideTwo p ∈ clusters
  /-- The two ov-segments at a joining O-atom are not serial, so they reach
  two different clusters. -/
  sides_ne : ∀ p ∈ joiners, sideOne p ≠ sideTwo p

/-- "`Q_j` is joined with `Q_j'` by the O-atom `p`". -/
def p125Joins {β γ : Type*} (D : P125Joining β γ) (p : γ) (a b : β) : Prop :=
  p ∈ D.joiners ∧
    ((D.sideOne p = a ∧ D.sideTwo p = b) ∨ (D.sideOne p = b ∧ D.sideTwo p = a))

/-- Two clusters are joined when some O-atom joins them. -/
def p125Adj {β γ : Type*} (D : P125Joining β γ) (a b : β) : Prop :=
  ∃ p : γ, p125Joins D p a b

/-- "such `Q_j` must exist because `Q'` is connected": the cluster graph of a
component is connected. -/
def p125Connected {β γ : Type*} (D : P125Joining β γ) : Prop :=
  ∀ a ∈ D.clusters, ∀ b ∈ D.clusters, Relation.ReflTransGen (p125Adj D) a b

/-- Joining is symmetric. -/
theorem p125_joins_symm {β γ : Type*} {D : P125Joining β γ} {p : γ} {a b : β}
    (h : p125Joins D p a b) : p125Joins D p b a :=
  ⟨h.1, h.2.symm⟩

/-- Adjacency of clusters is symmetric. -/
theorem p125_adj_symm {β γ : Type*} {D : P125Joining β γ} {a b : β}
    (h : p125Adj D a b) : p125Adj D b a := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, p125_joins_symm hp⟩

/-- Joined clusters are clusters of the component. -/
theorem p125_mem_clusters_of_joins {β γ : Type*} {D : P125Joining β γ}
    {p : γ} {a b : β} (h : p125Joins D p a b) :
    a ∈ D.clusters ∧ b ∈ D.clusters := by
  obtain ⟨hp, hsides⟩ := h
  rcases hsides with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨h₁ ▸ D.sideOne_mem p hp, h₂ ▸ D.sideTwo_mem p hp⟩
  · exact ⟨h₂ ▸ D.sideTwo_mem p hp, h₁ ▸ D.sideOne_mem p hp⟩

/-- Adjacent clusters are clusters of the component. -/
theorem p125_mem_clusters_of_adj {β γ : Type*} {D : P125Joining β γ}
    {a b : β} (h : p125Adj D a b) : a ∈ D.clusters ∧ b ∈ D.clusters := by
  obtain ⟨p, hp⟩ := h
  exact p125_mem_clusters_of_joins hp

/-- A joining O-atom joins two distinct clusters. -/
theorem p125_ne_of_joins {β γ : Type*} {D : P125Joining β γ} {p : γ}
    {a b : β} (h : p125Joins D p a b) : a ≠ b := by
  obtain ⟨hp, hsides⟩ := h
  rcases hsides with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact fun hEq => D.sides_ne p hp (h₁.trans (hEq.trans h₂.symm))
  · exact fun hEq => D.sides_ne p hp (h₁.trans (hEq.symm.trans h₂.symm))

/-- A joining O-atom is determined by its two sides, as an unordered pair: if
it joins `a` to `b` and also `a` to `c`, then `b = c`. -/
theorem p125_joins_right_unique {β γ : Type*} {D : P125Joining β γ} {p : γ}
    {a b c : β} (h₁ : p125Joins D p a b) (h₂ : p125Joins D p a c) : b = c := by
  obtain ⟨hp, hs₁⟩ := h₁
  obtain ⟨_, hs₂⟩ := h₂
  rcases hs₁ with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> rcases hs₂ with ⟨ha', hc⟩ | ⟨hc, ha'⟩
  · exact hb.symm.trans hc
  · exact absurd (ha.trans ha'.symm) (D.sides_ne p hp)
  · exact absurd (ha'.trans ha.symm) (D.sides_ne p hp)
  · exact hb.symm.trans hc

/-! ## Choice 2: the reordering of the clusters -/

/-- A configuration of the printed reordering: the clusters already chosen,
those still to be chosen, and the position `j` assigned to each chosen
cluster. -/
structure P125OrderState (β : Type*) where
  /-- The clusters `Q_1, ..., Q_j` already chosen. -/
  chosen : Finset β
  /-- The clusters not yet chosen. -/
  remaining : Finset β
  /-- The position of each chosen cluster in the order. -/
  rank : β → ℕ

/-- One legal step of the printed reordering, printed page 133:

> "first choose `Q_1` arbitrarily, and each time choose one remaining cluster
> `Q_j` that is joined with some `Q_j'` (`j' < j`) by some O-atom".

`start` is the first clause and `extend` is the second. -/
inductive P125OrderStep {β γ : Type*} [DecidableEq β] (D : P125Joining β γ) :
    P125OrderState β → P125OrderState β → Prop
  | start {st : P125OrderState β} {v : β} :
      st.chosen = ∅ → v ∈ st.remaining →
      P125OrderStep D st
        ⟨{v}, st.remaining.erase v, Function.update st.rank v 0⟩
  | extend {st : P125OrderState β} {u v : β} :
      u ∈ st.chosen → v ∈ st.remaining → p125Adj D v u →
      P125OrderStep D st
        ⟨insert v st.chosen, st.remaining.erase v,
          Function.update st.rank v st.chosen.card⟩

/-- Reachability along legal steps of the reordering. -/
def P125OrderReaches {β γ : Type*} [DecidableEq β] (D : P125Joining β γ) :
    P125OrderState β → P125OrderState β → Prop :=
  Relation.ReflTransGen (P125OrderStep D)

/-- The invariant of the reordering: the chosen and the remaining clusters
split the clusters of the component, the positions of the chosen clusters are
`0, ..., j - 1` without repetition, and every chosen cluster other than the
first is joined to a chosen cluster of smaller position. -/
structure P125OrderInvariant {β γ : Type*} [DecidableEq β]
    (D : P125Joining β γ) (st : P125OrderState β) : Prop where
  /-- A chosen cluster is no longer remaining. -/
  disjoint : ∀ x ∈ st.chosen, x ∉ st.remaining
  /-- Chosen and remaining clusters exhaust the component. -/
  cover : st.chosen ∪ st.remaining = D.clusters
  /-- Positions are bounded by the number of chosen clusters. -/
  rank_lt : ∀ x ∈ st.chosen, st.rank x < st.chosen.card
  /-- Positions are distinct. -/
  rank_injOn : ∀ x ∈ st.chosen, ∀ y ∈ st.chosen, st.rank x = st.rank y → x = y
  /-- The cluster `Q_1` has position `0`. -/
  root : ∀ x ∈ st.chosen, ∃ y ∈ st.chosen, st.rank y = 0
  /-- Every other chosen cluster is joined to one of smaller position. -/
  joined : ∀ x ∈ st.chosen, st.rank x ≠ 0 →
    ∃ y ∈ st.chosen, st.rank y < st.rank x ∧ p125Adj D x y

/-- **Every legal step of the reordering strictly decreases the measure.**
The measure is the number of clusters not yet chosen. -/
theorem p125_orderStep_card_lt {β γ : Type*} [DecidableEq β]
    {D : P125Joining β γ} {st st' : P125OrderState β}
    (h : P125OrderStep D st st') :
    st'.remaining.card < st.remaining.card := by
  cases h with
  | @start v _ hv => exact Finset.card_erase_lt_of_mem hv
  | @extend u v _ hv _ => exact Finset.card_erase_lt_of_mem hv

/-- **Every legal step of the reordering preserves the invariant.** -/
theorem p125_orderStep_invariant {β γ : Type*} [DecidableEq β]
    {D : P125Joining β γ} {st st' : P125OrderState β}
    (hstep : P125OrderStep D st st') (hinv : P125OrderInvariant D st) :
    P125OrderInvariant D st' := by
  classical
  cases hstep with
  | @start v hchosen hv =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try dsimp only
      · intro x hx
        rw [Finset.mem_singleton] at hx
        subst hx
        exact Finset.notMem_erase x st.remaining
      · show ({v} : Finset β) ∪ st.remaining.erase v = D.clusters
        rw [Finset.singleton_union, Finset.insert_erase hv]
        rw [← hinv.cover, hchosen, Finset.empty_union]
      · intro x hx
        rw [Finset.mem_singleton] at hx
        subst hx
        rw [Function.update_self, Finset.card_singleton]
        omega
      · intro x hx y hy _
        rw [Finset.mem_singleton] at hx hy
        rw [hx, hy]
      · intro x hx
        exact ⟨v, Finset.mem_singleton_self v, Function.update_self v 0 st.rank⟩
      · intro x hx hne
        rw [Finset.mem_singleton] at hx
        subst hx
        exact absurd (Function.update_self x 0 st.rank) hne
  | @extend u v hu hv hadj =>
      have hvnot : v ∉ st.chosen := fun hmem => hinv.disjoint v hmem hv
      have hcard : (insert v st.chosen).card = st.chosen.card + 1 :=
        Finset.card_insert_of_notMem hvnot
      have hupd : ∀ x : β, x ≠ v →
          Function.update st.rank v st.chosen.card x = st.rank x :=
        fun x hx => Function.update_of_ne hx st.chosen.card st.rank
      have hupv : Function.update st.rank v st.chosen.card v = st.chosen.card :=
        Function.update_self v st.chosen.card st.rank
      have hpos : 0 < st.chosen.card := Finset.card_pos.mpr ⟨u, hu⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try dsimp only
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.notMem_erase x st.remaining
        · exact fun hmem => hinv.disjoint x hx' (Finset.mem_of_mem_erase hmem)
      · show insert v st.chosen ∪ st.remaining.erase v = D.clusters
        rw [← hinv.cover]
        ext x
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ((rfl | hx) | ⟨_, hx⟩)
          · exact Or.inr hv
          · exact Or.inl hx
          · exact Or.inr hx
        · rintro (hx | hx)
          · exact Or.inl (Or.inr hx)
          · by_cases hxv : x = v
            · exact Or.inl (Or.inl hxv)
            · exact Or.inr ⟨hxv, hx⟩
      · intro x hx
        rw [hcard]
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · rw [hupv]; omega
        · rw [hupd x (fun hEq => hvnot (hEq ▸ hx'))]
          have := hinv.rank_lt x hx'
          omega
      · intro x hx y hy hEq
        rcases Finset.mem_insert.mp hx with rfl | hx' <;>
          rcases Finset.mem_insert.mp hy with rfl | hy'
        · rfl
        · rw [hupv, hupd y (fun h => hvnot (h ▸ hy'))] at hEq
          have := hinv.rank_lt y hy'
          omega
        · rw [hupv, hupd x (fun h => hvnot (h ▸ hx'))] at hEq
          have := hinv.rank_lt x hx'
          omega
        · rw [hupd x (fun h => hvnot (h ▸ hx')),
            hupd y (fun h => hvnot (h ▸ hy'))] at hEq
          exact hinv.rank_injOn x hx' y hy' hEq
      · intro x _
        obtain ⟨y, hy, hy0⟩ := hinv.root u hu
        refine ⟨y, Finset.mem_insert_of_mem hy, ?_⟩
        rw [hupd y (fun h => hvnot (h ▸ hy))]
        exact hy0
      · intro x hx hne
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · refine ⟨u, Finset.mem_insert_of_mem hu, ?_, hadj⟩
          rw [hupv, hupd u (fun h => hvnot (h ▸ hu))]
          exact hinv.rank_lt u hu
        · rw [hupd x (fun h => hvnot (h ▸ hx'))] at hne ⊢
          obtain ⟨y, hy, hlt, hadjy⟩ := hinv.joined x hx' hne
          refine ⟨y, Finset.mem_insert_of_mem hy, ?_, hadjy⟩
          rw [hupd y (fun h => hvnot (h ▸ hy))]
          exact hlt

/-- **The boundary of a reachable set.**  A chain from inside a set to outside
it crosses the boundary: this is the printed "such `Q_j` must exist because
`Q'` is connected". -/
theorem p125_exists_boundary {β : Type*} {r : β → β → Prop} (C : Finset β)
    {a b : β} (ha : a ∈ C) (h : Relation.ReflTransGen r a b) :
    b ∉ C → ∃ x y : β, x ∈ C ∧ y ∉ C ∧ r x y := by
  induction h with
  | refl => intro hb; exact absurd ha hb
  | @tail c d _ hcd ih =>
      intro hd
      by_cases hc : c ∈ C
      · exact ⟨c, d, hc, hd, hcd⟩
      · exact ih hc

/-- **The reordering never gets stuck.**  As long as a cluster is left, the
connectedness of the component supplies a legal step. -/
theorem p125_exists_orderStep {β γ : Type*} [DecidableEq β]
    {D : P125Joining β γ} (hconn : p125Connected D) {st : P125OrderState β}
    (hinv : P125OrderInvariant D st) (hne : st.remaining.Nonempty) :
    ∃ st' : P125OrderState β, P125OrderStep D st st' := by
  classical
  obtain ⟨b, hb⟩ := hne
  by_cases hchosen : st.chosen = ∅
  · exact ⟨_, P125OrderStep.start hchosen hb⟩
  · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hchosen
    have hbclusters : b ∈ D.clusters := by
      rw [← hinv.cover]
      exact Finset.mem_union_right _ hb
    have haclusters : a ∈ D.clusters := by
      rw [← hinv.cover]
      exact Finset.mem_union_left _ ha
    have hbnot : b ∉ st.chosen := fun hmem => hinv.disjoint b hmem hb
    obtain ⟨x, y, hx, hy, hadj⟩ :=
      p125_exists_boundary st.chosen ha (hconn a haclusters b hbclusters) hbnot
    have hyclusters : y ∈ D.clusters := (p125_mem_clusters_of_adj hadj).2
    have hyrem : y ∈ st.remaining := by
      have hyu : y ∈ st.chosen ∪ st.remaining := by
        rw [hinv.cover]; exact hyclusters
      rcases Finset.mem_union.mp hyu with h | h
      · exact absurd h hy
      · exact h
    exact ⟨_, P125OrderStep.extend hx hyrem (p125_adj_symm hadj)⟩

/-- **The reordering terminates.**  From any configuration satisfying the
invariant, a legal execution reaches a configuration with no cluster left. -/
theorem p125_exists_terminal_orderRun {β γ : Type*} [DecidableEq β]
    {D : P125Joining β γ} (hconn : p125Connected D) (st : P125OrderState β)
    (hinv : P125OrderInvariant D st) :
    ∃ fin : P125OrderState β, P125OrderReaches D st fin ∧
      P125OrderInvariant D fin ∧ fin.remaining = ∅ := by
  classical
  generalize hmeasure : st.remaining.card = fuel
  induction fuel using Nat.strong_induction_on generalizing st with
  | _ fuel ih =>
      by_cases hempty : st.remaining = ∅
      · exact ⟨st, Relation.ReflTransGen.refl, hinv, hempty⟩
      · obtain ⟨st', hstep⟩ := p125_exists_orderStep hconn hinv
          (Finset.nonempty_iff_ne_empty.mpr hempty)
        have hlt : st'.remaining.card < fuel := by
          rw [← hmeasure]
          exact p125_orderStep_card_lt hstep
        obtain ⟨fin, hreach, hfininv, hfin⟩ :=
          ih st'.remaining.card hlt st'
            (p125_orderStep_invariant hstep hinv) rfl
        exact ⟨fin, Relation.ReflTransGen.head hstep hreach, hfininv, hfin⟩

/-- **Choice 2, the reordering**, printed page 133, verbatim:

> "We may reorder them as follows: first choose `Q_1` arbitrarily, and each
> time choose one remaining cluster `Q_j` that is joined with some `Q_j'`
> (`j' < j`) by some O-atom (such `Q_j` must exist because `Q'` is
> connected)."

The reordering exists: the positions are distinct and bounded by the number of
clusters, `Q_1` has position `0`, and every other cluster is joined to a
cluster of smaller position.  It is produced by the terminating execution
above, not postulated. -/
theorem p125_exists_joinOrder {β γ : Type*} [DecidableEq β]
    (D : P125Joining β γ) (hconn : p125Connected D) :
    ∃ rank : β → ℕ,
      (∀ x ∈ D.clusters, rank x < D.clusters.card) ∧
      (∀ x ∈ D.clusters, ∀ y ∈ D.clusters, rank x = rank y → x = y) ∧
      (D.clusters.Nonempty → ∃ x ∈ D.clusters, rank x = 0) ∧
      (∀ x ∈ D.clusters, rank x ≠ 0 →
        ∃ y ∈ D.clusters, rank y < rank x ∧ p125Adj D x y) := by
  classical
  have hinit : P125OrderInvariant D ⟨∅, D.clusters, fun _ => 0⟩ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; exact absurd hx (Finset.notMem_empty x)
    · exact Finset.empty_union D.clusters
    · intro x hx; exact absurd hx (Finset.notMem_empty x)
    · intro x hx; exact absurd hx (Finset.notMem_empty x)
    · intro x hx; exact absurd hx (Finset.notMem_empty x)
    · intro x hx; exact absurd hx (Finset.notMem_empty x)
  obtain ⟨fin, _, hfininv, hfin⟩ :=
    p125_exists_terminal_orderRun hconn ⟨∅, D.clusters, fun _ => 0⟩ hinit
  have hchosen : fin.chosen = D.clusters := by
    rw [← hfininv.cover, hfin, Finset.union_empty]
  refine ⟨fin.rank, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [← hchosen] at hx ⊢
    exact hfininv.rank_lt x hx
  · intro x hx y hy hEq
    rw [← hchosen] at hx hy
    exact hfininv.rank_injOn x hx y hy hEq
  · intro hne
    obtain ⟨x, hx⟩ := hne
    rw [← hchosen] at hx ⊢
    exact hfininv.root x hx
  · intro x hx hrank
    rw [← hchosen] at hx ⊢
    exact hfininv.joined x hx hrank


/-! ## Choice 2: exactly one joining O-atom -/

/-- Joining by an O-atom other than `p`: the cluster graph with the joining
O-atom `p` removed. -/
def p125AdjAvoiding {β γ : Type*} (D : P125Joining β γ) (p : γ) (a b : β) :
    Prop :=
  ∃ q : γ, q ≠ p ∧ p125Joins D q a b

/-- **Proposition 10.4(3), carried as a named hypothesis**, in the form the
printed proof of Choice 2 uses it:

> "In this way we get a cycle in `Q'` with an O-atom `p_1` such that the two
> bonds of this cycle at `p_1` are not serial, contradicting Proposition 10.4
> (3)."

A cycle of the cluster graph through a joining O-atom `p` is exactly a chain
of joinings, using O-atoms other than `p`, from one side of `p` to the other;
its two bonds at `p` are the two non-serial ov-segments of the printed clause
(i).  The transport of such a cluster cycle back to the printed cycle of `Q'`
through the ov-segments (i)-(iii) is not formalized: it is what this
hypothesis carries. -/
def p125NoCycleThrough {β γ : Type*} (D : P125Joining β γ) : Prop :=
  ∀ p ∈ D.joiners,
    ¬ Relation.ReflTransGen (p125AdjAvoiding D p) (D.sideOne p) (D.sideTwo p)

/-- Joining by an O-atom other than `p` is symmetric. -/
theorem p125_adjAvoiding_symm {β γ : Type*} {D : P125Joining β γ} {p : γ}
    {a b : β} (h : p125AdjAvoiding D p a b) : p125AdjAvoiding D p b a := by
  obtain ⟨q, hq, hjoin⟩ := h
  exact ⟨q, hq, p125_joins_symm hjoin⟩

/-- The reflexive transitive closure of a symmetric relation is symmetric. -/
theorem p125_reflTransGen_symm {β : Type*} {r : β → β → Prop}
    (hsymm : ∀ a b : β, r a b → r b a) {a b : β}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      exact Relation.ReflTransGen.trans
        (Relation.ReflTransGen.single (hsymm _ _ hstep)) ih

/-- Two joinings by the same O-atom have the same pair of sides. -/
theorem p125_sides_eq_of_joins {β γ : Type*} {D : P125Joining β γ} {p : γ}
    {a b u v : β} (h : p125Joins D p a b) (h' : p125Joins D p u v) :
    (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  obtain ⟨_, hs⟩ := h
  obtain ⟨_, hs'⟩ := h'
  rcases hs with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> rcases hs' with ⟨hu, hv⟩ | ⟨hv, hu⟩
  · exact Or.inl ⟨ha.symm.trans hu, hb.symm.trans hv⟩
  · exact Or.inr ⟨ha.symm.trans hv, hb.symm.trans hu⟩
  · exact Or.inr ⟨ha.symm.trans hv, hb.symm.trans hu⟩
  · exact Or.inl ⟨ha.symm.trans hu, hb.symm.trans hv⟩

/-- Joining between clusters of position below `k`: the part of the cluster
graph already reordered when `Q_k` is reached. -/
def p125AdjBelow {β γ : Type*} (D : P125Joining β γ) (rank : β → ℕ) (k : ℕ)
    (a b : β) : Prop :=
  p125Adj D a b ∧ rank a < k ∧ rank b < k

/-- Joining below a bound is symmetric. -/
theorem p125_adjBelow_symm {β γ : Type*} {D : P125Joining β γ}
    {rank : β → ℕ} {k : ℕ} {a b : β} (h : p125AdjBelow D rank k a b) :
    p125AdjBelow D rank k b a :=
  ⟨p125_adj_symm h.1, h.2.2, h.2.1⟩

/-- **The descent of the reordering.**  Following the printed construction
backwards, every cluster reaches `Q_1` through clusters of no larger
position. -/
theorem p125_reaches_root_below {β γ : Type*} {D : P125Joining β γ}
    {rank : β → ℕ}
    (hjoin : ∀ x ∈ D.clusters, rank x ≠ 0 →
      ∃ y ∈ D.clusters, rank y < rank x ∧ p125Adj D x y) (k : ℕ) :
    ∀ (m : ℕ) (x : β), x ∈ D.clusters → rank x ≤ m → rank x < k →
      ∃ r ∈ D.clusters, rank r = 0 ∧
        Relation.ReflTransGen (p125AdjBelow D rank k) x r := by
  intro m
  induction m with
  | zero =>
      intro x hx hle _
      exact ⟨x, hx, by omega, Relation.ReflTransGen.refl⟩
  | succ m ih =>
      intro x hx hle hlt
      by_cases hzero : rank x = 0
      · exact ⟨x, hx, hzero, Relation.ReflTransGen.refl⟩
      · obtain ⟨y, hy, hylt, hadj⟩ := hjoin x hx hzero
        obtain ⟨r, hr, hr0, hpath⟩ := ih y hy (by omega) (by omega)
        exact ⟨r, hr, hr0,
          Relation.ReflTransGen.head ⟨hadj, hlt, by omega⟩ hpath⟩

/-- **The already reordered part is connected.**  Any two clusters of position
below `k` are joined through clusters of position below `k`; this is the
printed "note that `Q_j1` is indirectly joined to `Q_j2` by a sequence of
O-atoms due to our construction". -/
theorem p125_reaches_below {β γ : Type*} {D : P125Joining β γ}
    {rank : β → ℕ}
    (hinj : ∀ x ∈ D.clusters, ∀ y ∈ D.clusters, rank x = rank y → x = y)
    (hjoin : ∀ x ∈ D.clusters, rank x ≠ 0 →
      ∃ y ∈ D.clusters, rank y < rank x ∧ p125Adj D x y) {k : ℕ} {x y : β}
    (hx : x ∈ D.clusters) (hy : y ∈ D.clusters) (hxk : rank x < k)
    (hyk : rank y < k) :
    Relation.ReflTransGen (p125AdjBelow D rank k) x y := by
  obtain ⟨r, hr, hr0, hpx⟩ :=
    p125_reaches_root_below hjoin k (rank x) x hx (le_refl _) hxk
  obtain ⟨r', hr', hr'0, hpy⟩ :=
    p125_reaches_root_below hjoin k (rank y) y hy (le_refl _) hyk
  have hrr : r = r' := hinj r hr r' hr' (hr0.trans hr'0.symm)
  refine Relation.ReflTransGen.trans hpx ?_
  rw [hrr]
  exact p125_reflTransGen_symm (fun _ _ h => p125_adjBelow_symm h) hpy

/-- **Choice 2, printed pages 133-134.**

> "suppose (for the sake of contradiction) that `Q_j` is joined with the
> clusters `Q_j'` (`j' < j`) by two different O-atoms `p_1` and `p_2`, then we
> get a cycle [...] contradicting Proposition 10.4 (3)."

Two joinings of one cluster to clusters of smaller position use the same
O-atom and reach the same cluster. -/
theorem p125_joiner_unique {β γ : Type*} {D : P125Joining β γ}
    (hno : p125NoCycleThrough D) {rank : β → ℕ}
    (hinj : ∀ x ∈ D.clusters, ∀ y ∈ D.clusters, rank x = rank y → x = y)
    (hjoin : ∀ x ∈ D.clusters, rank x ≠ 0 →
      ∃ y ∈ D.clusters, rank y < rank x ∧ p125Adj D x y)
    {b a₁ a₂ : β} {p₁ p₂ : γ} (h₁ : p125Joins D p₁ b a₁)
    (h₂ : p125Joins D p₂ b a₂) (hr₁ : rank a₁ < rank b)
    (hr₂ : rank a₂ < rank b) : p₁ = p₂ ∧ a₁ = a₂ := by
  have hsame : p₁ = p₂ := by
    by_contra hne
    have ha₁ : a₁ ∈ D.clusters := (p125_mem_clusters_of_joins h₁).2
    have ha₂ : a₂ ∈ D.clusters := (p125_mem_clusters_of_joins h₂).2
    have hpath : Relation.ReflTransGen (p125AdjBelow D rank (rank b)) a₂ a₁ :=
      p125_reaches_below hinj hjoin ha₂ ha₁ hr₂ hr₁
    have havoid : ∀ u v : β, p125AdjBelow D rank (rank b) u v →
        p125AdjAvoiding D p₁ u v := by
      intro u v hstep
      obtain ⟨q, hq⟩ := hstep.1
      refine ⟨q, ?_, hq⟩
      intro hqp
      subst hqp
      rcases p125_sides_eq_of_joins h₁ hq with ⟨hbu, _⟩ | ⟨hbv, _⟩
      · exact absurd (hbu ▸ hstep.2.1) (Nat.lt_irrefl (rank b))
      · exact absurd (hbv ▸ hstep.2.2) (Nat.lt_irrefl (rank b))
    have hstep : p125AdjAvoiding D p₁ b a₂ := ⟨p₂, fun h => hne h.symm, h₂⟩
    have hreach : Relation.ReflTransGen (p125AdjAvoiding D p₁) b a₁ :=
      Relation.ReflTransGen.head hstep
        (Relation.ReflTransGen.mono havoid a₂ a₁ hpath)
    refine hno p₁ h₁.1 ?_
    rcases h₁.2 with ⟨hs₁, hs₂⟩ | ⟨hs₁, hs₂⟩
    · rw [hs₁, hs₂]; exact hreach
    · rw [hs₁, hs₂]
      exact p125_reflTransGen_symm (fun _ _ h => p125_adjAvoiding_symm h) hreach
  exact ⟨hsame, p125_joins_right_unique h₁ (hsame ▸ h₂)⟩

/-- **Choice 2, printed page 133.**

> "we have reordered the `Q_j` such that each `Q_j` is joined with exactly one
> `Q_j'` (`j' < j`) by exactly one O-atom, say `p_j`."

For `j >= 2` the joining O-atom `p_j` and the cluster `Q_j'` it reaches are
unique. -/
theorem p125_exactly_one_joinerBelow {β γ : Type*} {D : P125Joining β γ}
    (hno : p125NoCycleThrough D) {rank : β → ℕ}
    (hinj : ∀ x ∈ D.clusters, ∀ y ∈ D.clusters, rank x = rank y → x = y)
    (hjoin : ∀ x ∈ D.clusters, rank x ≠ 0 →
      ∃ y ∈ D.clusters, rank y < rank x ∧ p125Adj D x y) {b : β}
    (hb : b ∈ D.clusters) (hrank : rank b ≠ 0) :
    ∃! pa : γ × β, p125Joins D pa.1 b pa.2 ∧ rank pa.2 < rank b := by
  obtain ⟨y, _, hylt, q, hq⟩ := hjoin b hb hrank
  refine ⟨(q, y), ⟨hq, hylt⟩, ?_⟩
  rintro ⟨p, a⟩ ⟨hjoins, hlt⟩
  obtain ⟨hp, ha⟩ := p125_joiner_unique hno hinj hjoin hjoins hq hlt hylt
  exact Prod.ext hp ha

/-- **Choice 2, printed page 133.**  For `j = 1` there is no joining O-atom to
an earlier cluster at all: `Q_1 u {p_1}` contains no deg 3 atom. -/
theorem p125_no_joinerBelow_of_rank_eq_zero {β γ : Type*}
    {D : P125Joining β γ} {rank : β → ℕ} {b : β} (hb : rank b = 0) :
    ¬ ∃ pa : γ × β, p125Joins D pa.1 b pa.2 ∧ rank pa.2 < rank b := by
  rintro ⟨⟨_, a⟩, _, hlt⟩
  rw [hb] at hlt
  omega


/-! ## Choice 2: the good molecule of each cyclic cluster, and the counts -/

/-- **Choice 2, printed page 133.**

> "Note that when we cut each `Q_j u {p_j}`, it always contains at most one deg
> 3 atom (i.e. `p_j` if `j >= 2` and none if `j = 1`), so by Proposition 12.2
> (4), we can subsequently cut it into elementary molecules using UP or DOWN
> depending on whether the unique fixed end is bottom or top, and get a good
> molecule for each `Q_j` that is cyclic."

Proposition 12.2(4) is `prop124Run_cover_and_good`, proved in
`Prop124Run.lean`; this is the shape in which Choice 2 uses it, namely that
whichever sub-case of the splitting a configuration falls into, a good
molecule is produced.  Nothing of Proposition 12.2(4) is restated here: the
whole content is the single application below. -/
theorem p125_choiceTwo_goodPiece_of_prop124 (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (h104 : M.NoTwoOvSegments) (d : ℕ)
    {st fin s₃₃ s₃₃' u₁ u₁' u₂ u₂' : UpState M} {A : Finset M.Atom}
    {p₁ p₂ n₁ n₂ : M.Atom} {f₁ f₂ : M.Port} (hinv : M.UpInvariant st)
    (hmono : M.MonoProperty st)
    (hocc : M.Prop124RunStepIn st fin s₃₃ A s₃₃')
    (h33A : M.PieceIsThirtyThreeA s₃₃.remaining A) (hne : n₁ ≠ n₂)
    (hA : A = {n₁, n₂})
    (hf₁ : M.PieceFixedEndAt s₃₃.remaining A n₁ f₁)
    (hf₂ : M.PieceFixedEndAt s₃₃.remaining A n₂ f₂)
    (hcut₁ : M.Prop124RunStepIn st s₃₃ u₁ {p₁} u₁')
    (hcut₂ : M.Prop124RunStepIn st s₃₃ u₂ {p₂} u₂')
    (hcase : (u₁ = u₂ ∧ p₁ = p₂) ∨ p₁ ≠ p₂)
    (hdeg : M.pieceDegree u₂.remaining {p₂} p₂ = 3 ∨
      M.pieceDegree u₂.remaining {p₂} p₂ = 4)
    (hO₂ : M.atomKind p₂ = .O → ∀ g r : M.Port,
      M.PieceFreeEndAt u₂.remaining {p₂} p₂ g →
        M.PieceFixedEndAt u₂.remaining {p₂} p₂ r → ¬ M.SerialPortsAt g r)
    (hb₁ : M.portForm u₁.remaining f₁ ≠ .nonemptyEnd .fixed)
    (ha₁ : M.portForm u₁'.remaining f₁ = .nonemptyEnd .fixed)
    (hb₂ : M.portForm u₂.remaining f₂ ≠ .nonemptyEnd .fixed)
    (ha₂ : M.portForm u₂'.remaining f₂ = .nonemptyEnd .fixed)
    (D : M.SplittingData d) (hagree : D.AgreesOnSegments)
    (hextra : p₁ ≠ p₂ →
      (∃ t : CutTree M, D.OrdersBy t ∧ M.CutPrecedes t {p₁} {p₂}) ∧
        M.Prop124RunRecordsFreeEnds D u₁.remaining p₁) :
    M.IsGoodPiece u₂.remaining {p₂} D ∨ M.IsGoodPiece s₃₃.remaining A D := by
  obtain ⟨_, _, _, _, _, _, hmain⟩ :=
    prop124Run_cover_and_good hpath hacyclic hreg htop hbottom h104 d hinv
      hmono hocc h33A hne hA hf₁ hf₂ hcut₁ hcut₂ hcase hdeg hO₂ hb₁ ha₁ hb₂ ha₂
  obtain ⟨hcover, hgood₀, hgood₁⟩ := hmain D hagree hextra
  rcases hcover with h | h
  · exact Or.inl (hgood₀ h)
  · exact Or.inr (hgood₁ h)

/-- **Choice 2, the counts**, printed page 134, verbatim:

> "By applying the above process to each component `Q'` of `Q`, we obtain
> `#good >= Y` (number of cyclic `Q_j`) and `#{4} <= X` (total number of
> components)."

`#good >= Y` because each cyclic cluster contributes a good molecule inside
its own piece `Q_j u {p_j}`, and these pieces are pairwise disjoint;
`#{4} <= X` is Proposition 12.2(2), carried as `h122`, summed over the
components. -/
theorem p125_choiceTwo_counts {ι κ : Type*} (M : RawIncidence)
    (comps : Finset ι) (fourOf : ι → ℕ) (cyclic : Finset κ)
    (piece good : κ → Finset M.Atom) (goods : Finset (Finset M.Atom))
    (hdisj : ∀ i ∈ cyclic, ∀ j ∈ cyclic, i ≠ j → Disjoint (piece i) (piece j))
    (hsub : ∀ i ∈ cyclic, good i ⊆ piece i)
    (hgoodne : ∀ i ∈ cyclic, (good i).Nonempty)
    (hmem : ∀ i ∈ cyclic, good i ∈ goods)
    (h122 : ∀ i ∈ comps, fourOf i ≤ 1) :
    cyclic.card ≤ goods.card ∧ ∑ i ∈ comps, fourOf i ≤ comps.card := by
  classical
  constructor
  · refine Finset.card_le_card_of_injOn good hmem ?_
    intro i hi j hj hEq
    rw [Finset.mem_coe] at hi hj
    by_contra hne
    obtain ⟨x, hx⟩ := hgoodne i hi
    exact (Finset.disjoint_left.mp (hdisj i hi j hj hne)) (hsub i hi hx)
      (hsub j hj (hEq ▸ hx))
  · calc ∑ i ∈ comps, fourOf i ≤ ∑ _i ∈ comps, 1 := Finset.sum_le_sum h122
      _ = comps.card := by simp


/-! ## Choice 3, printed page 134: identity (12.8) -/

/-- The counting functional of Proposition 12.2(3) at the start of Choice 3.

> "(note that initially `Q'` has no deg 3 atom)"

With every atom of `Q'` of degree 4, `sigma = #bo/fr - 3|Q'|` is `|Q'| -
#bond`. -/
theorem p125_sigmaCount_of_allDegreeFour (M : RawIncidence)
    {Q : Finset M.Atom} (hdeg : M.p125AllDegreeFour Q) :
    M.sigmaCount Q = (Q.card : ℤ) - (M.stateBondCount Q : ℤ) := by
  classical
  have hsum : M.degreeSum Q = 4 * Q.card := by
    unfold degreeSum
    rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul, mul_comm]
  unfold sigmaCount boFrCount
  rw [hsum]
  push_cast
  omega

/-- **Identity (12.8)**, printed page 134, verbatim:

> "`#{4} - (#{2} + #{33A}) = sigma_init = |Q'| - #bond`"

The left equality is identity (12.1), proved in `Identity121.lean`; the right
equality is the evaluation of `sigma_init` on a component with no deg 3 atom.
The execution is a legal execution of UP on `Q'` that cuts every atom. -/
theorem p125_identity_twelve_eight (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (h104 : M.NoTwoOvSegments) {Q : Finset M.Atom}
    {fin : UpState M} {t f p : ℕ}
    (hrun : M.CountedRun ⟨Q, ∅, ∅⟩ fin t f p) (hfin : fin.remaining = ∅)
    (hdeg : M.p125AllDegreeFour Q) :
    (f : ℤ) - ((t : ℤ) + (p : ℤ)) = (Q.card : ℤ) - (M.stateBondCount Q : ℤ) := by
  have hinv : M.UpInvariant ⟨Q, ∅, ∅⟩ :=
    ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
      fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩
  have h := M.identity_twelve_one hpath hacyclic hreg h104 hrun hinv hfin
  rw [h]
  exact M.p125_sigmaCount_of_allDegreeFour hdeg

/-! ## Choice 3, printed page 134: identity (12.9) -/

/-- The atom and bond counts of a part of a component: the printed pair
`(|Q'|, #bond)`. -/
structure P125Assembly where
  /-- The number of atoms. -/
  atoms : ℕ
  /-- The number of bonds. -/
  bonds : ℕ

/-- **Joining one more C-molecule by an O-atom**, printed page 134:

> "joining two C-molecules by an O-atom decreases the value of `|Q'| - #bond`
> by 1 as it increases `|Q'|` by 1 and increases `-#bond` by 2". -/
def p125Join (s c : P125Assembly) : P125Assembly :=
  ⟨s.atoms + c.atoms + 1, s.bonds + c.bonds + 2⟩

/-- The quantity `|Q'| - #bond` of (12.9). -/
def p125Sigma (s : P125Assembly) : ℤ := (s.atoms : ℤ) - (s.bonds : ℤ)

/-- Assembling a component out of its clusters: start from `Q_1` and join the
remaining clusters one at a time, each by one O-atom, as Choice 2 orders
them. -/
def p125Assemble (s : P125Assembly) : List P125Assembly → P125Assembly
  | [] => s
  | c :: l => p125Assemble (p125Join s c) l

/-- **The printed justification of (12.9)**: one joining decreases
`|Q'| - #bond` by one more than the joined C-molecule contributes. -/
theorem p125_sigma_join (s c : P125Assembly) :
    p125Sigma (p125Join s c) = p125Sigma s + p125Sigma c - 1 := by
  unfold p125Sigma p125Join
  push_cast
  omega

/-- **The induction over the `q` clusters.**  Assembling a component from its
clusters subtracts `1 - (|Q_j| - #bond(Q_j))` for each cluster joined after the
first. -/
theorem p125_sigma_assemble (s : P125Assembly) (l : List P125Assembly) :
    p125Sigma (p125Assemble s l) =
      p125Sigma s - (l.map (fun c => 1 - p125Sigma c)).sum := by
  induction l generalizing s with
  | nil => simp [p125Assemble]
  | cons c l ih =>
      show p125Sigma (p125Assemble (p125Join s c) l) = _
      rw [ih (p125Join s c), p125_sigma_join, List.map_cons, List.sum_cons]
      omega

/-- The sum of `1 - rho` over a list, used for the first printed form of
(12.9). -/
theorem p125_sum_one_sub (l : List P125Assembly) (rho : P125Assembly → ℤ) :
    (l.map (fun c => 1 - rho c)).sum = (l.length : ℤ) - (l.map rho).sum := by
  induction l with
  | nil => simp
  | cons c l ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
        List.length_cons, ih]
      push_cast
      omega

/-- **Identity (12.9)**, printed page 134, verbatim:

> "`sigma_init = |Q'| - #bond = sum_j (1 - rho(Q_j)) - (q - 1)
>    = 1 - sum_j rho(Q_j)`"

Here `s` is the cluster `Q_1` and `l` lists the clusters `Q_2, ..., Q_q` in the
order of Choice 2, so `q - 1` is `l.length`.  The hypothesis `hrho` is the
printed "value of `|Q'| - #bond` before introducing any O-atom equals
`sum_j (1 - rho(Q_j))` by definition", read one cluster at a time. -/
theorem p125_identity_twelve_nine (s : P125Assembly) (l : List P125Assembly)
    (rho : P125Assembly → ℤ)
    (hrho : ∀ c : P125Assembly, p125Sigma c = 1 - rho c) :
    p125Sigma (p125Assemble s l) = 1 - (rho s + (l.map rho).sum) := by
  have hmap : (l.map (fun c => 1 - p125Sigma c)).sum = (l.map rho).sum := by
    congr 1
    refine List.map_congr_left ?_
    intro c _
    rw [hrho c]
    omega
  rw [p125_sigma_assemble, hmap, hrho s]
  omega

/-- **The middle equality of (12.9)**: `sum_j (1 - rho(Q_j)) - (q - 1)` and
`1 - sum_j rho(Q_j)` are the same number. -/
theorem p125_twelve_nine_first_form (s : P125Assembly) (l : List P125Assembly)
    (rho : P125Assembly → ℤ) :
    ((1 - rho s) + (l.map (fun c => 1 - rho c)).sum) - (l.length : ℤ) =
      1 - (rho s + (l.map rho).sum) := by
  rw [p125_sum_one_sub]
  omega

/-- The value `|Q_j| - #bond(Q_j)` of a single cluster is `1 - rho(Q_j)`,
because a cluster is connected: this is Definition 3.13's circuit rank
`rho(A) = #bond(A) - |A| + #comp(A)` with `#comp = 1`. -/
theorem p125_sigma_eq_one_sub_recollisionNumber (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A : Finset M.Atom}
    (hcomp : M.bondComponentNumber A = 1) :
    (A.card : ℤ) - (M.bondNumberWithin hbond A : ℤ) =
      1 - M.recollisionNumber hbond A := by
  unfold recollisionNumber
  rw [hcomp]
  push_cast
  omega


/-! ## Choice 3, printed page 134: the consequences -/

/-- **"note that `0 <= rho(Q_j) <= Gamma` with `rho(Q_j) > 0` if and only if
`Q_j` is cyclic"**, printed page 134: the circuit ranks of the clusters of one
component add up to at most `Gamma` times the number of cyclic clusters. -/
theorem p125_sum_rho_le {κ : Type*} (clusters : Finset κ) (rho : κ → ℤ)
    (gamma : ℤ) (hnonneg : ∀ c ∈ clusters, 0 ≤ rho c)
    (hle : ∀ c ∈ clusters, rho c ≤ gamma) :
    ∑ c ∈ clusters, rho c ≤
      gamma * ((clusters.filter fun c => 0 < rho c).card : ℤ) := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not clusters
    (fun c => 0 < rho c) rho
  have hzero : ∑ c ∈ clusters.filter (fun c => ¬ 0 < rho c), rho c = 0 := by
    refine Finset.sum_eq_zero fun c hc => ?_
    rw [Finset.mem_filter] at hc
    have := hnonneg c hc.1
    omega
  have hcyc : ∑ c ∈ clusters.filter (fun c => 0 < rho c), rho c ≤
      ((clusters.filter fun c => 0 < rho c).card : ℤ) * gamma := by
    calc ∑ c ∈ clusters.filter (fun c => 0 < rho c), rho c
        ≤ ∑ _c ∈ clusters.filter (fun c => 0 < rho c), gamma :=
          Finset.sum_le_sum fun c hc => hle c (Finset.mem_filter.mp hc).1
      _ = ((clusters.filter fun c => 0 < rho c).card : ℤ) * gamma := by
          rw [Finset.sum_const, nsmul_eq_mul]
  rw [mul_comm gamma]
  omega

/-- **Choice 3, the two displayed consequences**, printed page 134, verbatim:

> "Now by adding up (12.8) and (12.9) for each component `Q'` [...] we conclude
> that `#{4} - (#{2} + #{33A}) >= X - Gamma . Y`; since also `#{4} <= X`, we
> then have (number of molecules that are not `{3}`) `= #{4} + (#{2} +
> #{33A}) <= X + Gamma . Y`."

`hid` is (12.8) together with (12.9) at each component, `hbound` is
`p125_sum_rho_le` at each component, and `hfour` is `#{4} <= X`, which is
Proposition 12.2(2) summed over the components as in
`p125_choiceTwo_counts`. -/
theorem p125_choiceThree_counts {ι : Type*} (comps : Finset ι)
    (four twoA rhoSum cyc : ι → ℤ) (gamma : ℤ)
    (hid : ∀ i ∈ comps, four i - twoA i = 1 - rhoSum i)
    (hbound : ∀ i ∈ comps, rhoSum i ≤ gamma * cyc i)
    (hfour : ∑ i ∈ comps, four i ≤ (comps.card : ℤ)) :
    (comps.card : ℤ) - gamma * (∑ i ∈ comps, cyc i) ≤
        (∑ i ∈ comps, four i) - (∑ i ∈ comps, twoA i) ∧
      (∑ i ∈ comps, four i) + (∑ i ∈ comps, twoA i) ≤
        (comps.card : ℤ) + gamma * (∑ i ∈ comps, cyc i) := by
  classical
  have hsum : (∑ i ∈ comps, four i) - (∑ i ∈ comps, twoA i) =
      (comps.card : ℤ) - ∑ i ∈ comps, rhoSum i := by
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hid,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hrho : ∑ i ∈ comps, rhoSum i ≤ gamma * ∑ i ∈ comps, cyc i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hbound
  generalize gamma * (∑ i ∈ comps, cyc i) = G at hrho ⊢
  omega

/-- **Bounded fibres from disjointness.**  A molecule with at most `A.card`
atoms meets at most `A.card` of a family of pairwise disjoint pairs, each
represented inside it by one of its atoms.  With `A.card <= 2` this is the
printed "each good molecule is counted at most twice". -/
theorem p125_card_fibre_le {ι : Type*} (M : RawIncidence) (s : Finset ι)
    (piece : ι → Finset M.Atom) (rep : ι → M.Atom) (A : Finset M.Atom)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (piece i) (piece j))
    (hrep : ∀ i ∈ s, rep i ∈ piece i) (hmem : ∀ i ∈ s, rep i ∈ A) :
    s.card ≤ A.card := by
  classical
  refine Finset.card_le_card_of_injOn rep hmem ?_
  intro i hi j hj hEq
  rw [Finset.mem_coe] at hi hj
  by_contra hne
  exact (Finset.disjoint_left.mp (hdisj i hi j hj hne)) (hrep i hi)
    (hEq ▸ hrep j hj)

/-- **Choice 3, the final count**, printed page 134, verbatim:

> "In particular, by excluding this many exceptions, we see that the number of
> pairs `{n_j, n_j'}` such that both `n_j` and `n_j'` are cut as `{3}`
> molecules is at least `L^(-1) . A - 2(X + Gamma Y)`.  [...]  In this way we
> get `#good >= L^(-1) . A - 2(X + Gamma Y)`."

`pairs` are the `L^(-1) . A` disjoint strongly degenerate primitive pairs,
`spoiled` are those meeting a molecule that is not `{3}`, `exc` are those
molecules -- at most `X + Gamma . Y` of them by
`p125_choiceThree_counts` -- and the fibre bound `hfib` is
`p125_card_fibre_le` with a molecule of at most two atoms.  Every unspoiled
pair supplies its own good molecule. -/
theorem p125_choiceThree_good_count {ι δ ε : Type*} [DecidableEq ι]
    [DecidableEq δ] (pairs spoiled : Finset ι) (exc : Finset δ) (f : ι → δ)
    (goods : Finset ε) (g : ι → ε) (hsub : spoiled ⊆ pairs)
    (hmem : ∀ i ∈ spoiled, f i ∈ exc)
    (hfib : ∀ e ∈ exc, (spoiled.filter fun i => f i = e).card ≤ 2)
    (hgmem : ∀ i ∈ pairs \ spoiled, g i ∈ goods)
    (hginj : ∀ i ∈ pairs \ spoiled, ∀ j ∈ pairs \ spoiled, g i = g j → i = j) :
    pairs.card ≤ goods.card + 2 * exc.card := by
  classical
  have hspoiled : spoiled.card ≤ 2 * exc.card :=
    plexcCardLeMulOfFibre spoiled exc f 2 hmem hfib
  have hgood : (pairs \ spoiled).card ≤ goods.card := by
    refine Finset.card_le_card_of_injOn g hgmem ?_
    intro i hi j hj hEq
    rw [Finset.mem_coe] at hi hj
    exact hginj i hi j hj hEq
  have hcard : (pairs \ spoiled).card + spoiled.card = pairs.card :=
    Finset.card_sdiff_add_card_eq_card hsub
  omega

end RawIncidence

end Boltzmann.Molecule
