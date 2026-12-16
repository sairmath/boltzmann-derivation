module

public import Boltzmann.Estimates.Prop97LargeRootCount
public import Boltzmann.Estimates.Prop97LargeRootShapes

/-!
# Proposition 12.3, large root: the good molecules and the root-line count

Locked source: arXiv:2408.07818v3, Proposition 12.3 and its proof, printed
pages 129–131:

> "In Parts 2–3, by using Proposition 10.4 (9), we will show that either
> `ν ≳ |H|` ... or a constant percentage of these components contain cycles or
> initial links."

> "In the process of UP we may choose to first cut the components with
> cycles; by Proposition 12.2 (4), each of these components contributes at
> least one good molecule under UP (possibly after splitting into 2
> sub-cases ...) ... After this, we are left with a forest without fixed end,
> so each of the subsequent elementary molecules we cut will be `{3}` or `{4}`
> molecules by Proposition 12.2 (3). ... each of the `Z` initial links
> provides one good molecule in the process of cutting forests."

> "`#good + ν ≥ (1/2)(X + 2Y + Z + 2·#ee) ≥ (1/4)|H|`. (12.6)"

with Remark 10.2 (printed page 96: the initial links are the replacement
links of Proposition 10.1, each line in one or two of them) and the author's
initial-gain correction (`tmp/C1729_AUTHOR_INITIAL_GAIN_CORRECTION.md`, items
1, 4 and 5: an isolated `H₀` vertex is a selected gain; a `{3}`, `{4}` or
empty end containing a selected gain bottom end is good).

`LargeRootPlan` records one execution of UP cutting the cyclic components
first, together with one printed near/far dichotomy per cyclic component
(Proposition 12.2(4)); it exists for every full molecule.

Proved here (`largeRoot_count`): for every goodness context whose links are
the molecule's links, whose restriction is constant along maximal
ov-segments and which decides each listed dichotomy,

* `#{4} + #ee ≤ |H|` (Part 1, so `ν ≥ 0`), and
* `|H| ≤ 17·(#good + #good empty ends + ν)` for the author-corrected
  Definition 9.4 goodness.

The printed constant in (12.6) is `4`; the existing `Prop123Tree` proves `16`
because a good atom can serve the links of up to four maximal ov-segments with
two links each (`Z ≤ 8·#acyclic good`). The selected-gain lines add one
more good `{3}` or `{4}` per acyclic component, hence `17`. The selected gain
of such a line sits on a single atom of an acyclic component, which UP cuts
as a one-atom `{3}` or `{4}` (Proposition 12.2(3)); that piece is good by the
corrected Definition 9.4 and is counted once.

Structural premises: `NoTwoOvSegments` (Proposition 10.4(2)) and
`AtMostTwoLinksPerEnd` (Proposition 10.4(8) for the replacement links of
Remark 10.2) are explicit hypotheses and are the only new structural
premises. The other hypotheses of `largeRoot_count` are read from the actual
source: the corrected Proposition 10.4(9) at the top (`LargeRootNineTop`) and
loop-free links are derived from the corrected class clauses in
`Prop97LargeRootNineTop`, and segment constancy and the decided dichotomies
are proved on every leaf of the operation word in `Prop97LargeRootWord`. No
count, `ν ≥ 0` or goodness conclusion is assumed. The `F^err` statement
`#{4} + #ee ≤ |H|` needs neither structural premise.

Nonclaims: this is not Proposition 9.7 and not the large-root producer; no
operation word, cell, integral, rate or `ρ` estimate is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

/-- A full molecule has no fixed end, hence no C-top fixed end: the input
condition of Definition 12.1 holds. -/
theorem largeRoot_noCTopFixedEnd_of_isFull (M : RawIncidence) (h : M.IsFull) :
    M.NoCTopFixedEnd :=
  fun r _ _ => (M.isFull_iff_no_fixedEnd).mp h (M.portEdge r)

end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData

variable (data : MoleculeData)

attribute [local instance] Classical.propDecidable

/-! ## The plan: one execution of UP and one dichotomy per cyclic component -/

/-- **The data of the large-root operation sequence.** An execution of UP
that cuts the cyclic components first, and one printed near/far dichotomy per
cyclic component on whose either side a good piece is cut inside it
(Proposition 12.2(4)). -/
structure LargeRootPlan (hpath : data.incidence.LinePathWellFormed) where
  /-- The execution of UP cutting the cyclic components first. -/
  run : data.CyclicFirstRun hpath
  /-- One pair of edges per cyclic component. -/
  pairs : List (data.incidence.Edge × data.incidence.Edge)
  pairs_length : pairs.length = data.yCount hpath
  /-- Proposition 12.2(4): each side of each dichotomy has a good piece. -/
  pairs_good : ∀ W ∈ data.cyclicComponents hpath, ∃ pr ∈ pairs,
    ∀ {d : ℕ} (ctx : RawIncidence.GoodnessContext d data.incidence),
      RawIncidence.SegmentConstant data.incidence ctx.restriction →
        (ctx.PositionsNear pr.1 pr.2 →
          RawIncidence.GoodPieceExistsIn ctx (data.atomsOf W) run.steps) ∧
        (ctx.PositionsFar pr.1 pr.2 →
          RawIncidence.GoodPieceExistsIn ctx (data.atomsOf W) run.steps)

/-- **The plan exists on every full molecule.** `NoTwoOvSegments`
(Proposition 10.4(2)) is an explicit structural premise. -/
theorem largeRootPlan_nonempty (h : data.WellFormed) (hfull : data.incidence.IsFull)
    (h104 : data.incidence.NoTwoOvSegments) :
    Nonempty (data.LargeRootPlan h.linePathWellFormed) := by
  classical
  have hreg := data.incidence.isRegular_of_isFull hfull
  have hnoTop := data.incidence.largeRoot_noCTopFixedEnd_of_isFull hfull
  obtain ⟨R⟩ := data.exists_cyclicFirstRun h.linePathWellFormed h.parentAcyclic hreg
    h.atomsHaveTwoTopPorts h.atomsHaveTwoBottomPorts hfull hnoTop
  have hsplit : ∀ W ∈ data.cyclicComponents h.linePathWellFormed, ∃ e1 e2 : data.incidence.Edge,
      ∀ {d : ℕ} (ctx : RawIncidence.GoodnessContext d data.incidence),
        RawIncidence.SegmentConstant data.incidence ctx.restriction →
          (ctx.PositionsNear e1 e2 →
            RawIncidence.GoodPieceExistsIn ctx (data.atomsOf W) R.steps) ∧
          (ctx.PositionsFar e1 e2 →
            RawIncidence.GoodPieceExistsIn ctx (data.atomsOf W) R.steps) := by
    intro W hW
    have hcyc : data.Cyclic h.linePathWellFormed W := (Finset.mem_filter.mp hW).2
    have h33 := data.incidence.exists_thirtyThreeIn_of_cyclic h.linePathWellFormed
      h.parentAcyclic hreg h.atomsHaveTwoTopPorts h.atomsHaveTwoBottomPorts h104 hfull hnoTop
      (data.incidence.bondComponentRepresentative Finset.univ W) hcyc R.run R.fin_empty
    exact data.incidence.prop122_four_split_in h.linePathWellFormed h.parentAcyclic hreg
      h.atomsHaveTwoTopPorts h.atomsHaveTwoBottomPorts h104 hfull hnoTop
      (data.segmentClosed_atomsOf h.linePathWellFormed h.parentAcyclic W) R.run h33
  choose e1 e2 he using hsplit
  refine ⟨⟨R, (data.cyclicComponents h.linePathWellFormed).attach.toList.map
    fun W => (e1 W.1 W.2, e2 W.1 W.2), ?_, ?_⟩⟩
  · rw [List.length_map, Finset.length_toList, Finset.card_attach]
    rfl
  · intro W hW
    refine ⟨(e1 W hW, e2 W hW), List.mem_map.mpr ⟨⟨W, hW⟩,
      Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩, ?_⟩
    intro d ctx hconst
    exact he W hW ctx hconst

/-- The number of dichotomies is at most the number of atoms. -/
theorem largeRootPlan_pairs_length_le_atomCount {hpath : data.incidence.LinePathWellFormed}
    (P : data.LargeRootPlan hpath) : P.pairs.length ≤ data.incidence.atomCount := by
  classical
  rw [P.pairs_length, ← data.incidence.card_atomFinset]
  unfold yCount
  refine Finset.card_le_card_of_injOn
    (fun W => (data.incidence.bondComponentRepresentative Finset.univ W).1) ?_ ?_
  · intro W _
    exact Finset.mem_univ _
  · intro W _ W' _ hWW'
    have hout : data.incidence.bondComponentRepresentative Finset.univ W =
        data.incidence.bondComponentRepresentative Finset.univ W' := Subtype.ext hWW'
    rw [← Quotient.out_eq W, ← Quotient.out_eq W']
    exact congrArg (Quotient.mk _) hout

/-! ## Positions of corrected good molecules -/

/-- The positions of the components that are good for the author-corrected
Definition 9.4, read among the components listed before them. -/
noncomputable def largeRootGoodIndices (gain : InitialGainSet data) {d : ℕ}
    (ctx : RawIncidence.GoodnessContext d data.incidence) (mol : data.incidence.CutMolecule) :
    Finset ℕ :=
  (Finset.range mol.length).filter fun i =>
    ∃ X, mol[i]? = some X ∧ InitialGainGoodness.Component.IsGood gain ctx (mol.take i) X

/-- The corrected good positions inside cyclic components. -/
noncomputable def largeRootCyclicGood (hpath : data.incidence.LinePathWellFormed)
    (gain : InitialGainSet data) {d : ℕ} (ctx : RawIncidence.GoodnessContext d data.incidence)
    (mol : data.incidence.CutMolecule) : Finset ℕ :=
  (data.largeRootGoodIndices gain ctx mol).filter fun i =>
    ∃ X, mol[i]? = some X ∧ ∀ a ∈ X.atoms, data.Cyclic hpath (data.compOf a)

/-- The corrected good positions meeting an acyclic component. -/
noncomputable def largeRootAcyclicGood (hpath : data.incidence.LinePathWellFormed)
    (gain : InitialGainSet data) {d : ℕ} (ctx : RawIncidence.GoodnessContext d data.incidence)
    (mol : data.incidence.CutMolecule) : Finset ℕ :=
  (data.largeRootGoodIndices gain ctx mol).filter fun i =>
    ∃ X, mol[i]? = some X ∧ ∃ a ∈ X.atoms, ¬ data.Cyclic hpath (data.compOf a)

theorem card_largeRootCyclicGood_add_card_largeRootAcyclicGood_le
    (hpath : data.incidence.LinePathWellFormed) (gain : InitialGainSet data) {d : ℕ}
    (ctx : RawIncidence.GoodnessContext d data.incidence) (mol : data.incidence.CutMolecule) :
    (data.largeRootCyclicGood hpath gain ctx mol).card +
        (data.largeRootAcyclicGood hpath gain ctx mol).card ≤
      (data.largeRootGoodIndices gain ctx mol).card := by
  classical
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

/-- Old good positions are corrected good positions. -/
theorem goodIndices_subset_largeRootGoodIndices (gain : InitialGainSet data) {d : ℕ}
    (ctx : RawIncidence.GoodnessContext d data.incidence) (mol : data.incidence.CutMolecule) :
    ctx.goodIndices mol ⊆ data.largeRootGoodIndices gain ctx mol := by
  intro i hi
  rw [RawIncidence.GoodnessContext.goodIndices, Finset.mem_filter] at hi
  obtain ⟨hlt, X, hX, hgood⟩ := hi
  exact Finset.mem_filter.mpr
    ⟨hlt, X, hX, InitialGainGoodness.Component.good_of_old gain ctx hgood⟩

theorem cyclicGoodIndices_subset_largeRootCyclicGood (hpath : data.incidence.LinePathWellFormed)
    (gain : InitialGainSet data) {d : ℕ} (ctx : RawIncidence.GoodnessContext d data.incidence)
    (mol : data.incidence.CutMolecule) :
    data.cyclicGoodIndices hpath ctx mol ⊆ data.largeRootCyclicGood hpath gain ctx mol := by
  intro i hi
  obtain ⟨hgood, hX⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨data.goodIndices_subset_largeRootGoodIndices gain ctx mol hgood, hX⟩

theorem acyclicGoodIndices_subset_largeRootAcyclicGood (hpath : data.incidence.LinePathWellFormed)
    (gain : InitialGainSet data) {d : ℕ} (ctx : RawIncidence.GoodnessContext d data.incidence)
    (mol : data.incidence.CutMolecule) :
    data.acyclicGoodIndices hpath ctx mol ⊆ data.largeRootAcyclicGood hpath gain ctx mol := by
  intro i hi
  obtain ⟨hgood, hX⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨data.goodIndices_subset_largeRootGoodIndices gain ctx mol hgood, hX⟩

theorem mem_largeRootGoodIndices_of_decomposition (gain : InitialGainSet data) {d : ℕ}
    (ctx : RawIncidence.GoodnessContext d data.incidence) {mol l₁ l₂ : data.incidence.CutMolecule}
    {X : data.incidence.CutComponent} (hmol : mol = l₁ ++ X :: l₂)
    (hgood : InitialGainGoodness.Component.IsGood gain ctx l₁ X) :
    l₁.length ∈ data.largeRootGoodIndices gain ctx mol ∧ mol[l₁.length]? = some X := by
  classical
  have hget : mol[l₁.length]? = some X := by
    rw [hmol, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
  refine ⟨?_, hget⟩
  rw [largeRootGoodIndices, Finset.mem_filter, Finset.mem_range]
  refine ⟨by rw [hmol]; simp, X, hget, ?_⟩
  rw [hmol, List.take_left]
  exact hgood

/-! ## The good molecule of a selected gain in an acyclic component -/

/-- **A selected gain on an atom of an acyclic component gives a good
molecule.** UP cuts that atom as a one-atom `{3}` or `{4}` molecule
(Proposition 12.2(3) on an acyclic component of a full molecule), which
contains the selected gain bottom end and is good by the corrected
Definition 9.4. `NoTwoOvSegments` is an explicit structural premise. -/
theorem largeRoot_exists_gain_good (h : data.WellFormed) (hfull : data.incidence.IsFull)
    (h104 : data.incidence.NoTwoOvSegments) (gain : InitialGainSet data) {d : ℕ}
    (ctx : RawIncidence.GoodnessContext d data.incidence)
    (R : data.CyclicFirstRun h.linePathWellFormed)
    {W : data.incidence.BondComponent Finset.univ}
    (hacyc : ¬ data.Cyclic h.linePathWellFormed W) {a : data.incidence.Atom}
    (haW : a ∈ data.atomsOf W) (hgain : InitialGainGoodness.HasGainAt gain {a}) :
    ∃ i ∈ data.largeRootAcyclicGood h.linePathWellFormed gain ctx
        (data.incidence.upRunPieces R.steps),
      ∃ X : data.incidence.CutComponent,
        (data.incidence.upRunPieces R.steps)[i]? = some X ∧ X.atoms = {a} := by
  classical
  have hacyclic := h.parentAcyclic
  have hreg := data.incidence.isRegular_of_isFull hfull
  have htop := h.atomsHaveTwoTopPorts
  have hbottom := h.atomsHaveTwoBottomPorts
  have hnoTop := data.incidence.largeRoot_noCTopFixedEnd_of_isFull hfull
  have hW : data.incidence.SegmentClosed (data.atomsOf W) :=
    data.segmentClosed_atomsOf h.linePathWellFormed hacyclic W
  have hafin : a ∉ R.fin.remaining := by
    rw [R.fin_empty]
    exact Finset.notMem_empty a
  obtain ⟨pre, st, A, post, hsteps, hmeet, _, _, _⟩ :=
    R.run.exists_first_touch data.incidence (T := {a}) ⟨a, Finset.mem_singleton_self a, hafin⟩
  have haA : a ∈ A := by
    obtain ⟨x, hx⟩ := hmeet
    rw [Finset.mem_inter, Finset.mem_singleton] at hx
    exact hx.2 ▸ hx.1
  have hmemA : (st, A) ∈ R.steps := by
    rw [hsteps]
    exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨next, hstep⟩ := R.run.exists_step_of_mem_steps (st, A) hmemA
  have hAW : A ⊆ data.atomsOf W := data.incidence.cut_subset_of_mem hW hstep haA haW
  obtain ⟨p, hAp, hdeg⟩ := data.incidence.piece_single_of_acyclic_component h.linePathWellFormed
    hacyclic hreg htop hbottom h104 hfull hnoTop
    (data.incidence.bondComponentRepresentative Finset.univ W) hacyc R.run R.fin_empty
    (st, A) hmemA hAW ⟨a, haA⟩
  simp only at hAp hdeg
  have hpa : a = p := by
    have hmem := haA
    rw [hAp, Finset.mem_singleton] at hmem
    exact hmem
  rw [← hpa] at hAp hdeg
  have hXatoms : ((RawIncidence.CutComponent.remainderOf data.incidence st.remaining).piece A).atoms = {a} := by
    rw [RawIncidence.CutComponent.piece_atoms, hAp]
  have hshape : ((RawIncidence.CutComponent.remainderOf data.incidence st.remaining).piece A).IsThree ∨
      ((RawIncidence.CutComponent.remainderOf data.incidence st.remaining).piece A).IsFour := by
    rw [hAp]
    rcases hdeg with h3 | h4
    · exact Or.inl ((RawIncidence.CutComponent.piece_remainderOf_isThree_iff data.incidence h.linePathWellFormed
        hacyclic hreg _ _).mpr
          (data.incidence.pieceIsThree_of_degreeIn_eq_three h.linePathWellFormed hreg h3))
    · exact Or.inr ((RawIncidence.CutComponent.piece_remainderOf_isFour_iff data.incidence h.linePathWellFormed
        hacyclic hreg _ _).mpr
          (data.incidence.pieceIsFour_of_degreeIn_eq_four h.linePathWellFormed hreg h4))
  have hgood : InitialGainGoodness.Component.IsGood gain ctx (data.incidence.upRunPieces pre)
      ((RawIncidence.CutComponent.remainderOf data.incidence st.remaining).piece A) :=
    Or.inr ⟨hshape, by rw [hXatoms]; exact hgain⟩
  have hAne : A ≠ ∅ := Finset.ne_empty_of_mem haA
  have hdecomp := data.incidence.upRunPieces_eq_of_steps_eq hsteps hAne
  obtain ⟨hi, hget⟩ := data.mem_largeRootGoodIndices_of_decomposition gain ctx hdecomp hgood
  refine ⟨(data.incidence.upRunPieces pre).length,
    Finset.mem_filter.mpr ⟨hi, _, hget, a, ?_, ?_⟩, _, hget, hXatoms⟩
  · rw [hXatoms]
    exact Finset.mem_singleton_self a
  · rw [(data.mem_atomsOf_iff W a).mp haW]
    exact hacyc

/-- **The selected-gain lines inject into the corrected acyclic good
positions.** Each such line is the only root line of its acyclic component,
and the good piece of its gain lies in that component. -/
theorem largeRoot_card_gainAtomLines_le (h : data.WellFormed) (hfull : data.incidence.IsFull)
    (h104 : data.incidence.NoTwoOvSegments) (gain : InitialGainSet data)
    (h109g : data.LargeRootNineTop gain h.linePathWellFormed) {d : ℕ}
    (ctx : RawIncidence.GoodnessContext d data.incidence)
    (R : data.CyclicFirstRun h.linePathWellFormed) :
    (data.largeRootGainAtomLines h.linePathWellFormed).card ≤
      (data.largeRootAcyclicGood h.linePathWellFormed gain ctx
        (data.incidence.upRunPieces R.steps)).card := by
  classical
  refine Finset.card_le_card_of_forall_subsingleton
    (fun p i => ∃ X : data.incidence.CutComponent,
      (data.incidence.upRunPieces R.steps)[i]? = some X ∧
        ∀ a ∈ X.atoms, data.LineMeetsUnivComponent (data.compOf a) p) ?_ ?_
  · intro p hp
    obtain ⟨hp3, hnotLink, W0, hW0⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpH, hn₁, hn₂⟩ := Finset.mem_filter.mp hp3
    have hgainSupp : data.LargeRootGainSupported gain h.linePathWellFormed p := by
      rcases h109g p hpH with h₁ | h₂ | h₃ | h₄
      · exact absurd h₁ hn₁
      · exact absurd h₂ hn₂
      · exact absurd h₃ hnotLink
      · exact h₄
    obtain ⟨p', hp', hg⟩ := hgainSupp
    have hW0p' : data.LineMeetsUnivComponent W0 p' := by
      rcases hp' with heq | ⟨W, hWp, hWp'⟩
      · rw [heq]
        exact hW0
      · rw [← data.lineMeetsUnivComponent_unique h hWp hW0]
        exact hWp'
    have hne : data.incidence.edgeForm (h.linePathWellFormed.lineEnds.bottomEndOf p').1 ≠
        .emptyEnd := by
      intro hempty
      have hatoms := data.atomsOnLine_lineOfEdge_eq_empty_of_emptyEnd h hempty
      rw [h.linePathWellFormed.lineEnds.lineOfEdge_bottomEndOf] at hatoms
      obtain ⟨x, _, hx⟩ := hW0p'
      have hmem := (data.incidence.mem_atomsOnLine _ x).mpr hx
      rw [hatoms] at hmem
      exact Finset.notMem_empty x hmem
    obtain ⟨r, hr⟩ := data.exists_port_of_bottomEnd_ne_emptyEnd _ hne
    have hline : data.incidence.lineOfEdge (data.incidence.portEdge r) = p' := by
      rw [hr]
      exact h.linePathWellFormed.lineEnds.lineOfEdge_bottomEndOf p'
    have hmeet : data.LineMeetsUnivComponent (data.compOf (data.incidence.portAtom r)) p' :=
      hline ▸ data.lineMeetsUnivComponent_compOf (data.atomOnLine_portAtom r)
    have hcomp : data.compOf (data.incidence.portAtom r) = W0 :=
      data.lineMeetsUnivComponent_unique h hmeet hW0p'
    have haW : data.incidence.portAtom r ∈ data.atomsOf W0 := (data.mem_atomsOf_iff W0 _).mpr hcomp
    have hacyc : ¬ data.Cyclic h.linePathWellFormed W0 := fun hcyc => hn₂ ⟨W0, hW0, hcyc⟩
    have hgainAt : InitialGainGoodness.HasGainAt gain {data.incidence.portAtom r} :=
      ⟨h.linePathWellFormed.lineEnds.bottomEndOf p', hg, r, hr, Finset.mem_singleton_self _⟩
    obtain ⟨i, hi, X, hX, hXa⟩ :=
      data.largeRoot_exists_gain_good h hfull h104 gain ctx R hacyc haW hgainAt
    refine ⟨i, hi, X, hX, ?_⟩
    intro a' ha'
    rw [hXa, Finset.mem_singleton] at ha'
    rw [ha', hcomp]
    exact hW0
  · intro i hi p₁ hp₁ p₂ hp₂
    obtain ⟨hp₁s, X₁, hX₁, hall₁⟩ := hp₁
    obtain ⟨hp₂s, X₂, hX₂, hall₂⟩ := hp₂
    rw [hX₁] at hX₂
    obtain rfl := Option.some.inj hX₂
    have hgoodi := (Finset.mem_filter.mp hi).1
    obtain ⟨_, Y, hY, hgoodY⟩ := Finset.mem_filter.mp hgoodi
    rw [hX₁] at hY
    obtain rfl := Option.some.inj hY
    obtain ⟨a, ha⟩ :=
      InitialGainGoodness.Component.largeRoot_atoms_nonempty_of_isGood gain ctx hgoodY
    by_contra hne
    obtain ⟨hp₂3, _⟩ := Finset.mem_filter.mp hp₂s
    obtain ⟨_, hn₂, _⟩ := Finset.mem_filter.mp hp₂3
    obtain ⟨hp₁3, _⟩ := Finset.mem_filter.mp hp₁s
    obtain ⟨hp₁H, _, _⟩ := Finset.mem_filter.mp hp₁3
    exact hn₂ (data.connectedToAnotherRoot_of_ne hp₁H hne (hall₁ a ha) (hall₂ a ha))

/-! ## The counts -/

/-- **Part 1 of the proof of Proposition 12.3: `ν ≥ 0`**, i.e.
`#{4} + #ee ≤ |H|`, along any complete execution of UP from the whole full
molecule. It uses only Definition 3.20(1b) and the line lifespans, so it
holds for `F^err` as well. -/
theorem largeRoot_four_add_emptyEnd_le (h : data.WellFormed)
    (hB : ∀ layer, data.Definition320ClauseBAt h layer)
    (hspan : data.layers.AllParticleLinesHaveNonemptyLifespan) (hfull : data.incidence.IsFull)
    {hpath : data.incidence.LinePathWellFormed} (R : data.CyclicFirstRun hpath) :
    RawIncidence.GoodnessContext.fourCount (data.incidence.upRunPieces R.steps) +
        RawIncidence.GoodnessContext.emptyEndCount data.incidence ≤ data.layers.rootLineNumber := by
  classical
  have hreg := data.incidence.isRegular_of_isFull hfull
  have hnoTop := data.incidence.largeRoot_noCTopFixedEnd_of_isFull hfull
  have hfour : RawIncidence.GoodnessContext.fourCount (data.incidence.upRunPieces R.steps) ≤
      data.incidence.bondComponentNumber Finset.univ :=
    (data.incidence.fourCount_upRunPieces_le hpath h.parentAcyclic hreg R.steps).trans
      ((data.incidence.toyUp_count_four_le_ovComponentCount hpath h.parentAcyclic hreg
        h.atomsHaveTwoTopPorts h.atomsHaveTwoBottomPorts hnoTop R.run).trans
        data.incidence.ovComponentCount_le_bondComponentNumber_univ)
  have hcomp := data.bondComponentNumber_univ_add_emptyEndCount_le_rootLineNumber h hB hspan
  omega

/-- **Proposition 12.3, the author-corrected count (12.2)–(12.6).** For every
goodness context whose links are the molecule's links, whose restriction is
constant along maximal ov-segments (Remark 8.17) and which decides each
listed near/far dichotomy:

* `#{4} + #ee ≤ |H|`, and
* `|H| ≤ 17·(#good + #good empty ends + ν)` with `ν = |H| − #{4} − #ee`,

where goodness is the author-corrected Definition 9.4. `NoTwoOvSegments`
(Proposition 10.4(2)) and `AtMostTwoLinksPerEnd` (Proposition 10.4(8)) are
explicit structural premises; `LargeRootNineTop` is the corrected
Proposition 10.4(9) at the top, derived for the corrected regular class in
`Prop97LargeRootNineTop`. -/
theorem largeRoot_count (h : data.WellFormed)
    (hB : ∀ layer, data.Definition320ClauseBAt h layer)
    (hspan : data.layers.AllParticleLinesHaveNonemptyLifespan) (hfull : data.incidence.IsFull)
    (h104 : data.incidence.NoTwoOvSegments) (h108 : data.AtMostTwoLinksPerEnd)
    (hloop : data.LinksLoopless) (gain : InitialGainSet data)
    (h109g : data.LargeRootNineTop gain h.linePathWellFormed)
    (P : data.LargeRootPlan h.linePathWellFormed) {d : ℕ}
    (ctx : RawIncidence.GoodnessContext d data.incidence) (hctx : ctx.links = data.links)
    (hconst : RawIncidence.SegmentConstant data.incidence ctx.restriction)
    (hdecided : ∀ pr ∈ P.pairs, ctx.PositionsNear pr.1 pr.2 ∨ ctx.PositionsFar pr.1 pr.2) :
    RawIncidence.GoodnessContext.fourCount (data.incidence.upRunPieces P.run.steps) +
        RawIncidence.GoodnessContext.emptyEndCount data.incidence ≤ data.layers.rootLineNumber ∧
      data.layers.rootLineNumber ≤
        17 * ((data.largeRootGoodIndices gain ctx (data.incidence.upRunPieces P.run.steps)).card +
          (data.incidence.edgeFinset.filter
            (InitialGainGoodness.Component.IsGoodEmptyEnd gain ctx)).card +
          (data.layers.rootLineNumber -
            (RawIncidence.GoodnessContext.fourCount (data.incidence.upRunPieces P.run.steps) +
              RawIncidence.GoodnessContext.emptyEndCount data.incidence))) := by
  classical
  have hreg := data.incidence.isRegular_of_isFull hfull
  have hnoTop := data.incidence.largeRoot_noCTopFixedEnd_of_isFull hfull
  -- the `Y` good molecules
  have hgoodY : ∀ W ∈ data.cyclicComponents h.linePathWellFormed,
      RawIncidence.GoodPieceExistsIn ctx (data.atomsOf W) P.run.steps := by
    intro W hW
    obtain ⟨pr, hpr, hgood⟩ := P.pairs_good W hW
    obtain ⟨hnear, hfar⟩ := hgood ctx hconst
    rcases hdecided pr hpr with hn | hf
    · exact hnear hn
    · exact hfar hf
  have hY := data.yCount_le_card_cyclicGoodIndices h.linePathWellFormed ctx P.run.steps hgoodY
  have hZ := data.zCount_le_card_acyclicGoodIndices h.linePathWellFormed h.parentAcyclic hreg
    h.atomsHaveTwoTopPorts h.atomsHaveTwoBottomPorts h104 hfull hnoTop h108 hloop P.run ctx hctx
  have hYc := Finset.card_le_card (data.cyclicGoodIndices_subset_largeRootCyclicGood
    h.linePathWellFormed gain ctx (data.incidence.upRunPieces P.run.steps))
  have hZc := Finset.card_le_card (data.acyclicGoodIndices_subset_largeRootAcyclicGood
    h.linePathWellFormed gain ctx (data.incidence.upRunPieces P.run.steps))
  have hG := data.largeRoot_card_gainAtomLines_le h hfull h104 gain h109g ctx P.run
  have hsum := data.card_largeRootCyclicGood_add_card_largeRootAcyclicGood_le
    h.linePathWellFormed gain ctx (data.incidence.upRunPieces P.run.steps)
  have hee := data.largeRoot_emptyEndCount_le_goodEmpty h hB hspan gain h109g ctx hctx
  have h123 := data.largeRoot_rootLineNumber_le h h.linePathWellFormed h108
  have h124 := data.xCount_add_two_mul_le h hB hspan
  have hfour : RawIncidence.GoodnessContext.fourCount (data.incidence.upRunPieces P.run.steps) ≤
      data.incidence.bondComponentNumber Finset.univ :=
    (data.incidence.fourCount_upRunPieces_le h.linePathWellFormed h.parentAcyclic hreg
      P.run.steps).trans
      ((data.incidence.toyUp_count_four_le_ovComponentCount h.linePathWellFormed h.parentAcyclic
        hreg h.atomsHaveTwoTopPorts h.atomsHaveTwoBottomPorts hnoTop P.run.run).trans
        data.incidence.ovComponentCount_le_bondComponentNumber_univ)
  have hcomp := data.bondComponentNumber_univ_add_emptyEndCount_le_rootLineNumber h hB hspan
  constructor <;> omega

end Boltzmann.Molecule.MoleculeData
