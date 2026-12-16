module

public import Boltzmann.Estimates.Section92ActualPerLeafRateB
public import Boltzmann.Estimates.Section92ActualCoveredWordVelocityTailB
public import Boltzmann.Estimates.MixedFixedRootCompositionReorderWordTerminalCount

/-!
# The counting hypotheses of the per-leaf (9.81) bound

Locked arXiv:2408.07818v3: the counts after (9.65)–(9.75) and after (9.80) (printed pp. 87–90:
`|A| ≤ 2 · #¬N{3}` "as an elementary component has at most two atoms", the `#¬N{3}`
unselected terminals of (9.73)), (9.54) and (9.57) (pp. 84–86), "since `ρ > 0`" (p. 90), the
particle lines and empty ends of Definition 3.1(1b), (2) (pp. 25–26) with the per-line weight of
(9.60) (p. 86), and the size bound of Proposition 7.2, proof part 1 (p. 63).

`exists_actual_word_981_capped_per_leafB` and `sector_constant_le_nineEightyOneB`
(`Section92ActualPerLeafRateB`) take, besides their transfers, counting hypotheses. This
module proves them at the Definition 9.4 selection `normalThreeSelectCore`, the one those
theorems use, or proves their correct form.

## What is proved

* **The two extended counts**: `unselectedSourceAtomsCountB` and
  `unselectedTerminalsCountB` (`UnselectedSourceAtomsCountB` and `UnselectedTerminalsCountB`
  at `normalThreeSelectCore`), the `{33B}` versions of `card_sourceUnselectedAtoms_le` and
  `card_unselectedTerminals_le`. They are read through the public `buildB` of
  `MixedFixedRootCompositionThirtyThreeBBlocks` (its private frames are not used):
  - `peelNodeB_selectedCount`, `buildB_selectedCount`: the selected leaves of a built extended
    co-spine are the selected `{3}` blocks of the reversed plan except its last block (the base
    leaf); a `{33B}` node, like a kept node, selects nothing;
  - `selectedCountB_outputCoSpineBCore`: on a word leaf `selectedCountB = #N{3}`
    (`normalThreeCountCore`), since the base block of the plan is never a `{3}` block;
  - `card_moleculeComponent_leB`, `buildB_terminalCount_le`: a built extended co-spine has at
    most one terminal per block plus the empty edges of the remainder (a `{33B}` leaf has one
    atom component, its bond joining its two atoms);
  - `length_refinePlanB_le`, `atomCount_target_le`: the refined plan has at most
    `#N{3} + 2 · #¬N{3}` blocks, and the leaf target at most that many atoms.
* **`1 ≤ ρ` at nonempty roots**: `one_le_definition71Rho_of_rootCard_pos` (from
  `rootCard ≤ ρ`, `rootCard_le_definition71RhoB`) and `one_le_definition71Rho_of_rootLabelSet`
  (a nonempty root label set; `rootCard = |H|`).
* **Lines, atoms and empty ends**: `lineCount_le_two_mul_atomCount_add_emptyEndCount`: every
  line owns one bottom end, a bottom end is an empty end or the edge of a bottom port, and every
  atom has two bottom ports, so `#lines ≤ 2 · #atoms + #ee`. On a word leaf
  (`source_lineCount_le_leaf`) the source lines are the target's (the deletion prefix keeps every
  line, `ODeletionPrefix.lineEquiv`) and the target atoms are retained source atoms, so
  `#lines(source) ≤ 2 · #atoms(source) + #ee(target)`, where `#ee(target)` is the empty-end
  count bounded in (9.54) (`Eq954LeafCountBoundCore.emptyEnd_le`).
  `sourceLineFactor_le_leaf`: the restored source factor `(Bq + 1) ^ #lines` is then at most
  `((Bq + 1) ^ 2) ^ #atoms · |log ε| ^ (C954 (#good + ρ))` when `Bq + 1 ≤ |log ε|`.
* **The size of the actual sources**: `atomCount_cast_le_log_pow`, the atom companion of
  `lineCount_cast_le_log_pow` (`Section92ActualCoveredWordVelocityTailB`): for every source in
  the membership premise of the per-leaf bound, `#atoms ≤ |log ε| ^ velocityTailSizeExponent d L`
  once `ε ≤ e^{-(Γ+2)}`, the exponent fixed by `d` and `L` before `ε`. The candidate images of
  `BlueprintActualImageClassRateAssembly` are in that premise
  (`member_of_regularQualifiedMember`, `member_of_normalizedErrorMember`).

## Lines and atoms

`lineCount ≤ 2 · atomCount` does not follow from the membership: Definition 3.1(1b), (2) counts
every empty end as a particle line, nothing in the regular or bounded error `F` predicate
excludes atom-free lines, and an atom-free line raises `#lines` but not `#atoms` (an atom-free
source with one line already violates it). The proved form is `source_lineCount_le_leaf`, which
is exactly the per-leaf hypothesis `linesBound` of `sector_constant_le_nineEightyOneB` and
`exists_actual_word_981_capped_per_leafB`; those theorems pay the extra
`(Bq + 1) ^ #ee(target) ≤ |log ε| ^ (C954 (#good + ρ))` by (9.54) under `Bq + 1 ≤ |log ε|`
(the same step as `sourceLineFactor_le_leaf`).

## Nonclaims

No estimate, transfer or measure statement; the (9.54) counts and the transfers of the per-leaf
bound are untouched. The two extended counts are proved at `normalThreeSelectCore` only.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualLeafCountsB

open Classical Boltzmann.Molecule Boltzmann.HardSphere
open HardSphere.Proposition97Qualified
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB)
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open MoleculeData.GeneralCutComponents
open RawIncidence RawIncidence.CutComponent
open Section92ActualSelectedAtomsB Section92ActualWordComponentFactorB Section92ActualPerLeafRateB
open MixedFixedRootCompositionReorderWordB
open scoped BigOperators

noncomputable section

local notation "Out" data:max wf:max selection:max side:max =>
  generalCutOutputData data wf selection side

/-! ## The terminals of a built extended co-spine -/

section Terminals

-- copy of the private component_eq_of_atom in MixedFixedRootCompositionReorderWordTerminalCount
private theorem component_eq_of_atom (data : MoleculeData) (wf : data.WellFormed)
    {c : data.incidence.MoleculeComponent} {a : data.incidence.Atom}
    (member : a ∈ data.atomsInMoleculeComponents {c}) :
    c = data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts a := by
  obtain ⟨edge, side, inside, incident⟩ :=
    (data.mem_atomsInMoleculeComponents_iff {c} a).mp member
  have owner : data.incidence.moleculeComponentOfEdge edge = c := Finset.mem_singleton.mp inside
  rw [← owner]
  exact data.incidence.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
    wf.atomsHaveTwoBottomPorts a side edge incident

-- copy of the private component_eq_of_sees in MixedFixedRootCompositionReorderWordTerminalCount
private theorem component_eq_of_sees (data : MoleculeData) (wf : data.WellFormed)
    {p : data.incidence.Port} {m n : data.incidence.Atom}
    (owner : data.incidence.portAtom p = m) (sees : data.incidence.SeesAtom p n) :
    data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts m =
      data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts n := by
  have mRetained := q1217_actual_atom_mem_own_component data wf m
  have nRetained := q1217_actual_component_sees_retained data
    {data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts m} p n
    (owner.symm ▸ mRetained) sees
  exact component_eq_of_atom data wf nRetained

/-- A whole `{33}` leaf has at most one complete component with an atom: its bond joins its two
atoms. -/
theorem card_atomComponents_le_one_of_thirtyThree (data : MoleculeData) (wf : data.WellFormed)
    (shape : data.incidence.PieceIsThirtyThree Finset.univ Finset.univ) :
    (Finset.univ.filter (fun c : data.incidence.MoleculeComponent =>
        ∃ a, a ∈ data.atomsInMoleculeComponents {c})).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro first firstMember second secondMember
  obtain ⟨a, aMember⟩ := (Finset.mem_filter.mp firstMember).2
  obtain ⟨b, bMember⟩ := (Finset.mem_filter.mp secondMember).2
  rw [component_eq_of_atom data wf aMember, component_eq_of_atom data wf bMember]
  obtain ⟨m, n, _, whole, ⟨p, _, owner, _, _, _, sees, _⟩, _, _⟩ := shape
  have joined := component_eq_of_sees data wf owner sees
  have either (x : data.incidence.Atom) :
      data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts x =
        data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts m := by
    have member := Finset.mem_univ x
    rw [whole, Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with rfl | rfl
    · rfl
    · exact joined.symm
  rw [either a, either b]

/-- **A leaf with a whole shape of `LeafShapeB` has at most one complete component beyond its
empty edges**: the extended analog of `card_moleculeComponent_le`. -/
theorem card_moleculeComponent_leB (data : MoleculeData) (wf : data.WellFormed)
    (shape : LeafShapeB data) :
    Fintype.card data.incidence.MoleculeComponent ≤
      1 + GoodnessContext.emptyEndCount data.incidence := by
  rcases shape with whole | thirtyThreeB
  · exact card_moleculeComponent_le data wf whole
  · rw [← Finset.card_univ, ← Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset data.incidence.MoleculeComponent))
      (fun c => ∃ a, a ∈ data.atomsInMoleculeComponents {c})]
    exact Nat.add_le_add (card_atomComponents_le_one_of_thirtyThree data wf thirtyThreeB.1)
      (card_atomFreeComponents_le data wf)

variable {T : MoleculeData}

/-- **The terminals of a built extended co-spine**: one per block, plus the empty edges of the
remainder. The `{33B}` analog of `build_terminalCount_le`. -/
theorem buildB_terminalCount_le (twf : T.WellFormed) (treg : T.incidence.IsRegular)
    (noTwo : T.incidence.NoTwoOvSegments) :
    ∀ (R : FreeRemainder T) (rev : List (BlockB T.incidence)) (valid : RevValidB ∅ rev)
      (image : ∀ x, x ∈ atomsOfB rev ↔ x ∈ Set.range R.atom),
      AllLeafShapesB (buildB twf treg noTwo R rev valid image).1 →
      terminalCount (buildB twf treg noTwo R rev valid image).1 ≤
        rev.length + GoodnessContext.emptyEndCount R.data.incidence
  | R, [], valid, image, _ => by
      rw [buildB_nil]
      have atomFree : (Finset.univ : Finset R.data.incidence.Atom) = ∅ := by
        ext a
        simp only [Finset.mem_univ, Finset.notMem_empty, iff_false]
        intro _
        have member := (image (R.atom a)).mpr ⟨a, rfl⟩
        simp [atomsOfB] at member
      change Fintype.card R.data.incidence.MoleculeComponent ≤ 0 + _
      rw [Nat.zero_add]
      exact card_moleculeComponent_le_of_atomFree R.data R.wf atomFree
  | R, [B], valid, image, shapes => by
      rw [buildB_singleton] at shapes ⊢
      exact card_moleculeComponent_leB R.data R.wf shapes
  | R, B :: B' :: rest, valid, image, shapes => by
      rw [buildB_cons_cons] at shapes ⊢
      obtain ⟨freeShapes, leafShape⟩ := shapes
      have ih := buildB_terminalCount_le twf treg noTwo _ (B' :: rest) valid.2.2
        (image_nextB twf treg noTwo R B (B' :: rest) valid.1 valid.2.1 image) freeShapes
      have leaf := card_moleculeComponent_leB _
        (generalCutOutputData_wellFormed R.data R.wf
          (peelNodeB twf treg noTwo R B (∅ ∪ atomsOfB (B' :: rest)) valid.1 valid.2.1
            (image_headB image)).selection false) leafShape
      rw [emptyEndCount_fixedOutput] at leaf
      have empties := emptyEndCount_freeOutput R.data R.wf
        (peelNodeB twf treg noTwo R B (∅ ∪ atomsOfB (B' :: rest)) valid.1 valid.2.1
          (image_headB image)).selection
      change terminalCount _ + Fintype.card _ ≤ _
      refine le_trans (Nat.add_le_add ih leaf) ?_
      change (B' :: rest).length + GoodnessContext.emptyEndCount
          (generalCutOutputData R.data R.wf _ true).incidence + (1 + 0) ≤ _
      rw [empties]
      simp only [List.length_cons]
      omega

end Terminals

/-! ## The selected leaves of a built extended co-spine -/

section Selected

/-- The number of selected `{3}` blocks of a list of refined blocks. -/
def selectedThreeCountB {M : RawIncidence} (L : List (BlockB M)) : ℕ :=
  L.countP fun B => decide (B.select = true ∧ B.tag = .three)

theorem selectedThreeCountB_cons {M : RawIncidence} (B : BlockB M) (L : List (BlockB M)) :
    selectedThreeCountB (B :: L) =
      selectedThreeCountB L + (if B.select = true ∧ B.tag = .three then 1 else 0) := by
  unfold selectedThreeCountB
  rw [List.countP_cons]
  by_cases selected : B.select = true ∧ B.tag = .three <;> simp [selected]

/-- A peel node adds `k` selected leaves to every continuation. -/
def PeelCountB {R : MoleculeData} {wf : R.WellFormed} (node : PeelNodeB R wf) (k : ℕ) : Prop :=
  ∀ (free : CutTree (Out R wf node.selection true)
      (generalCutOutputData_wellFormed R wf node.selection true)) (next : CoSpineB free),
    selectedCountB (node.node free next) = selectedCountB next + k

private theorem peelCountB_ofKept {R : MoleculeData} {wf : R.WellFormed}
    (selection : Finset R.incidence.Atom) (step : KeptStep R wf selection) :
    PeelCountB (PeelNodeB.ofKept selection step) 0 :=
  fun _ _ => rfl

variable {T : MoleculeData}

private theorem twoNodeB_count (twf : T.WellFormed) (R : FreeRemainder T)
    (B : BlockB T.incidence) (rest : Finset T.incidence.Atom) (v : TwoValidB B rest)
    (disjoint : Disjoint B.atoms rest)
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom) :
    PeelCountB (twoNodeB twf R B rest v disjoint image) 0 := by
  unfold twoNodeB
  dsimp only
  split_ifs with hC
  · exact peelCountB_ofKept _ _
  · unfold twoONodeB
    dsimp only
    split_ifs
    · exact peelCountB_ofKept _ _
    · exact peelCountB_ofKept _ _

private theorem threeNodeB_count (R : FreeRemainder T) (B : BlockB T.incidence)
    (rest : Finset T.incidence.Atom) (v : ThreeValidB B rest) (disjoint : Disjoint B.atoms rest)
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom) :
    PeelCountB (threeNodeB R B rest v disjoint image) (if B.select = true then 1 else 0) := by
  cases hsel : B.select
  · simp only [Bool.false_eq_true, ite_false]
    unfold threeNodeB
    dsimp only
    split_ifs with hC
    · unfold threeCNodeB
      simp only [hsel, Bool.false_eq_true, ite_false]
      exact peelCountB_ofKept _ _
    · unfold threeONodeB
      dsimp only
      simp only [hsel, Bool.false_eq_true, ite_false]
      exact peelCountB_ofKept _ _
  · simp only [ite_true]
    unfold threeNodeB
    dsimp only
    split_ifs with hC
    · unfold threeCNodeB
      simp only [hsel, ite_true]
      exact fun _ _ => rfl
    · unfold threeONodeB
      dsimp only
      simp only [hsel, ite_true]
      exact fun _ _ => rfl

/-- **The selected leaves of one peel node**: a selected `{3}` block is peeled by a selected
node (one more selected leaf); every other block (`{2}`, unselected `{3}`, degree four,
`{33B}`) by a kept or a `{33B}` node (none). -/
theorem peelNodeB_selectedCount (twf : T.WellFormed) (treg : T.incidence.IsRegular)
    (noTwo : T.incidence.NoTwoOvSegments) (R : FreeRemainder T) (B : BlockB T.incidence)
    (rest : Finset T.incidence.Atom) (valid : B.Valid (Finset.univ \ rest))
    (disjoint : Disjoint B.atoms rest)
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom) :
    PeelCountB (peelNodeB twf treg noTwo R B rest valid disjoint image)
      (if B.select = true ∧ B.tag = .three then 1 else 0) := by
  have key : ∀ (tag : TagB) (htag : B.tag = tag),
      PeelCountB (peelNodeOfTagB twf treg noTwo R B rest tag htag valid disjoint image)
        (if B.select = true ∧ tag = .three then 1 else 0) := by
    intro tag htag
    cases tag with
    | two =>
        rw [ite_eq_right (fun h => TagB.noConfusion h.2)]
        exact twoNodeB_count twf R B rest _ disjoint image
    | three =>
        have hH : (if B.select = true ∧ TagB.three = TagB.three then 1 else 0) =
            (if B.select = true then 1 else 0) := by
          simp only [and_true]
        rw [hH]
        exact threeNodeB_count R B rest _ disjoint image
    | isolated =>
        rw [ite_eq_right (fun h => TagB.noConfusion h.2)]
        exact peelCountB_ofKept _ _
    | thirtyThreeB =>
        rw [ite_eq_right (fun h => TagB.noConfusion h.2)]
        exact fun _ _ => rfl
  exact key B.tag rfl

/-- **The selected leaves of a built extended co-spine** are its selected `{3}` blocks, except
the last block of the reversed plan, which is the base leaf. -/
theorem buildB_selectedCount (twf : T.WellFormed) (treg : T.incidence.IsRegular)
    (noTwo : T.incidence.NoTwoOvSegments) :
    ∀ (R : FreeRemainder T) (rev : List (BlockB T.incidence)) (valid : RevValidB ∅ rev)
      (image : ∀ x, x ∈ atomsOfB rev ↔ x ∈ Set.range R.atom),
      selectedCountB (buildB twf treg noTwo R rev valid image).2 =
        selectedThreeCountB rev.dropLast
  | R, [], valid, image => by
      rw [buildB_nil]
      rfl
  | R, [B], valid, image => by
      rw [buildB_singleton]
      rfl
  | R, B :: B' :: rest, valid, image => by
      rw [buildB_cons_cons]
      have ih := buildB_selectedCount twf treg noTwo _ (B' :: rest) valid.2.2
        (image_nextB twf treg noTwo R B (B' :: rest) valid.1 valid.2.1 image)
      rw [peelNodeB_selectedCount twf treg noTwo R B _ valid.1 valid.2.1 (image_headB image) _ _,
        List.dropLast_cons_cons, selectedThreeCountB_cons]
      exact congrArg (fun n => n + (if B.select = true ∧ B.tag = .three then 1 else 0)) ih

end Selected

/-! ## The refined plan -/

section Plan

variable {M : RawIncidence}

-- copy of the private not_two_of_three in MixedFixedRootCompositionReorderWordTerminalCount
private theorem not_two_of_three {X : M.CutComponent} (three : X.IsThree) : ¬ X.IsTwo := by
  rintro ⟨m, hm, mTwo⟩
  obtain ⟨n, hn, degree⟩ := three
  have same : m = n := by
    have member : m ∈ X.atoms := by rw [hm]; exact Finset.mem_singleton_self m
    rw [hn] at member
    exact Finset.mem_singleton.mp member
  subst same
  have two := mTwo.1
  omega

private theorem length_refineComponentB_le (select : Bool) (k : ℕ) (X : M.CutComponent) :
    (refineComponentB select k X).length ≤ 2 := by
  unfold refineComponentB
  split_ifs <;> simp

private theorem length_refineComponentB_three (select : Bool) (k : ℕ) {X : M.CutComponent}
    (three : X.IsThree) : (refineComponentB select k X).length = 1 := by
  unfold refineComponentB
  rw [ite_eq_right (not_two_of_three three), ite_eq_left three]
  rfl

/-- One block per selected (`{3}`) component and at most two per other component: the `{33B}`
analog of the private `length_refinePlanFrom_add_le` of
`MixedFixedRootCompositionReorderWordTerminalCount` (a `{33B}` component is one block). -/
private theorem length_refinePlanFromB_add_le (select : ℕ → Bool) :
    ∀ (i : ℕ) (mol : M.CutMolecule),
      (∀ (j : ℕ) (X : M.CutComponent), mol[j]? = some X → select (i + j) = true → X.IsThree) →
      (refinePlanFromB select i mol).length +
          ∑ j ∈ Finset.range mol.length, (if select (i + j) = true then 1 else 0) ≤
        2 * mol.length
  | _, [], _ => by simp [refinePlanFromB]
  | i, X :: rest, three => by
      have head : (refineComponentB (select i) i X).length +
          (if select (i + 0) = true then 1 else 0) ≤ 2 := by
        rw [Nat.add_zero]
        by_cases flag : select i = true
        · rw [ite_eq_left flag,
            length_refineComponentB_three _ _ (three 0 X rfl (by simpa using flag))]
        · rw [ite_eq_right flag]
          exact length_refineComponentB_le _ _ X
      have tail := length_refinePlanFromB_add_le select (i + 1) rest (by
        intro j Y hY flagged
        refine three (j + 1) Y (by simpa using hY) ?_
        rw [show i + (j + 1) = i + 1 + j by omega]
        exact flagged)
      have shift : ∑ j ∈ Finset.range rest.length, (if select (i + (j + 1)) = true then 1 else 0) =
          ∑ j ∈ Finset.range rest.length, (if select (i + 1 + j) = true then 1 else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show i + (j + 1) = i + 1 + j by omega]
      simp only [refinePlanFromB, List.length_append, List.length_cons]
      rw [Finset.sum_range_succ', shift]
      omega

private theorem selectedThreeCount_refineComponentB (b : Bool) (k : ℕ) (X : M.CutComponent)
    (three : b = true → X.IsThree) :
    selectedThreeCountB (refineComponentB b k X) = if b = true then 1 else 0 := by
  cases b with
  | false =>
      rw [ite_eq_right Bool.false_ne_true]
      unfold refineComponentB
      split_ifs <;> simp [selectedThreeCountB]
  | true =>
      rw [ite_eq_left rfl]
      unfold refineComponentB
      rw [ite_eq_right (not_two_of_three (three rfl)), ite_eq_left (three rfl)]
      simp [selectedThreeCountB]

/-- One selected `{3}` block per flagged component, provided only `{3}` components are
flagged. -/
private theorem selectedThreeCount_refinePlanFromB (select : ℕ → Bool) :
    ∀ (i : ℕ) (mol : M.CutMolecule),
      (∀ (j : ℕ) (X : M.CutComponent), mol[j]? = some X → select (i + j) = true → X.IsThree) →
      selectedThreeCountB (refinePlanFromB select i mol) =
        ∑ j ∈ Finset.range mol.length, (if select (i + j) = true then 1 else 0)
  | _, [], _ => by simp [refinePlanFromB, selectedThreeCountB]
  | i, X :: rest, three => by
      have head := selectedThreeCount_refineComponentB (select i) i X
        (fun flagged => three 0 X rfl (by simpa using flagged))
      have tail := selectedThreeCount_refinePlanFromB select (i + 1) rest (by
        intro j Y hY flagged
        refine three (j + 1) Y (by simpa using hY) ?_
        rw [show i + (j + 1) = i + 1 + j by omega]
        exact flagged)
      have shift : ∑ j ∈ Finset.range rest.length, (if select (i + (j + 1)) = true then 1 else 0) =
          ∑ j ∈ Finset.range rest.length, (if select (i + 1 + j) = true then 1 else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show i + (j + 1) = i + 1 + j by omega]
      have countAppend : selectedThreeCountB (refinePlanFromB select i (X :: rest)) =
          selectedThreeCountB (refineComponentB (select i) i X) +
            selectedThreeCountB (refinePlanFromB select (i + 1) rest) := by
        simp only [refinePlanFromB, selectedThreeCountB, List.countP_append]
      rw [countAppend, head, tail, List.length_cons, Finset.sum_range_succ', shift, Nat.add_zero]
      exact Nat.add_comm _ _

/-- The base block of a plan is never a `{3}` block: every atom of a full molecule has degree
four in the initial state (the `{33B}` copy of the private `head_not_three` of
`MixedFixedRootCompositionReorderWordSelect`). -/
private theorem head_not_threeB (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (full : M.IsFull)
    {B : BlockB M} (valid : B.Valid (Finset.univ \ ∅)) : B.tag ≠ .three := by
  intro htag
  unfold BlockB.Valid at valid
  rw [htag] at valid
  obtain ⟨x, _, degree⟩ := valid
  rw [Finset.sdiff_empty, degreeIn_univ_of_isFull htop hbottom full x] at degree
  exact absurd degree (by norm_num)

end Plan

/-! ## The word -/

section Word

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- The number `#N{3}` of the leaf's run-output components flagged by the Definition 9.4
selection (the normal `{3}` components). -/
def normalThreeCountCore (output : PerLeafCore constants input) (leaf : Leaf output.word) : ℕ :=
  ((Finset.range (outputMolecule output.word leaf).length).filter
    (fun i => normalThreeSelectCore output leaf i = true)).card

theorem normalThreeCountCore_add_notNormalThreeCountCore (output : PerLeafCore constants input)
    (leaf : Leaf output.word) :
    normalThreeCountCore output leaf + notNormalThreeCountCore output leaf =
      (outputMolecule output.word leaf).length := by
  unfold normalThreeCountCore notNormalThreeCountCore
  have split := Finset.card_filter_add_card_filter_not
    (s := Finset.range (outputMolecule output.word leaf).length)
    (fun i => normalThreeSelectCore output leaf i = true)
  simp only [Bool.not_eq_true, Finset.card_range] at split
  exact split

private theorem flagged_three (output : PerLeafCore constants input) (leaf : Leaf output.word) :
    ∀ (j : ℕ) (X : (output.word.target leaf.1).incidence.CutComponent),
      (outputMolecule output.word leaf)[j]? = some X →
        normalThreeSelectCore output leaf (0 + j) = true → X.IsThree := by
  intro j X hX flagged
  rw [Nat.zero_add] at flagged
  exact ((normalThreeSelectCore_selectsOnlyNormalThree output leaf) j X hX flagged).1

private theorem sum_flagged (output : PerLeafCore constants input) (leaf : Leaf output.word) :
    ∑ j ∈ Finset.range (outputMolecule output.word leaf).length,
        (if normalThreeSelectCore output leaf (0 + j) = true then 1 else 0) =
      normalThreeCountCore output leaf := by
  unfold normalThreeCountCore
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.zero_add]

/-- The selected `{3}` blocks of the Definition 9.4 plan are the `#N{3}` normal `{3}`
components. -/
theorem selectedThreeCount_refinePlanB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) :
    selectedThreeCountB (refinePlanB (normalThreeSelectCore output leaf)
        (outputMolecule output.word leaf)) =
      normalThreeCountCore output leaf := by
  have count := selectedThreeCount_refinePlanFromB (normalThreeSelectCore output leaf) 0
    (outputMolecule output.word leaf) (flagged_three output leaf)
  rw [sum_flagged] at count
  exact count

/-- **The refined plan of a word leaf has at most `#N{3} + 2 · #¬N{3}` blocks.** -/
theorem length_refinePlanB_le (output : PerLeafCore constants input) (leaf : Leaf output.word) :
    (refinePlanB (normalThreeSelectCore output leaf) (outputMolecule output.word leaf)).length ≤
      normalThreeCountCore output leaf + 2 * notNormalThreeCountCore output leaf := by
  have bound := length_refinePlanFromB_add_le (normalThreeSelectCore output leaf) 0
    (outputMolecule output.word leaf) (flagged_three output leaf)
  rw [sum_flagged] at bound
  have total := normalThreeCountCore_add_notNormalThreeCountCore output leaf
  change (refinePlanFromB (normalThreeSelectCore output leaf) 0
    (outputMolecule output.word leaf)).length ≤ _
  omega

/-- **The leaf target has at most `#N{3} + 2 · #¬N{3}` atoms**: the run-output components
cover the target, each is elementary (at most two atoms), and a flagged one is a `{3}` (one
atom). -/
theorem atomCount_target_le (output : PerLeafCore constants input) (leaf : Leaf output.word) :
    (output.word.target leaf.1).incidence.atomCount ≤
      normalThreeCountCore output leaf + 2 * notNormalThreeCountCore output leaf := by
  have cover : (Finset.univ : Finset (output.word.target leaf.1).incidence.Atom) ⊆
      (Finset.range (outputMolecule output.word leaf).length).biUnion
        (componentAtoms (outputMolecule output.word leaf)) := by
    intro a _
    have whole : a ∈ CutMolecule.atomsUnion (outputMolecule output.word leaf) := by
      have union := Blocks.atomsUnion_run_initial leaf.2 Set.univ (output.legal leaf)
      change a ∈ CutMolecule.atomsUnion
        (leaf.2.run ⟨CutMolecule.optional (remainderOf _ Finset.univ), Set.univ⟩).molecule
      rw [union]
      exact Finset.mem_univ a
    obtain ⟨X, inMol, inX⟩ := mem_atomsUnion.mp whole
    obtain ⟨i, hX⟩ := List.mem_iff_getElem?.mp inMol
    obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp hX
    rw [Finset.mem_biUnion]
    exact ⟨i, Finset.mem_range.mpr bound, by rw [componentAtoms_of_getElem? hX]; exact inX⟩
  have small : ∀ i ∈ Finset.range (outputMolecule output.word leaf).length,
      (componentAtoms (outputMolecule output.word leaf) i).card ≤
        (if normalThreeSelectCore output leaf i = true then 1 else 2) := by
    intro i member
    have hX := List.getElem?_eq_getElem (Finset.mem_range.mp member)
    rw [componentAtoms_of_getElem? hX]
    split_ifs with flagged
    · obtain ⟨⟨n, hn, _⟩, _⟩ :=
        normalThreeSelectCore_selectsOnlyNormalThree output leaf i _ hX flagged
      rw [hn, Finset.card_singleton]
    · exact card_atoms_le_two_of_isElementary
        (output_elementaryCore output leaf _ (List.getElem_mem _))
  have sum : ∑ i ∈ Finset.range (outputMolecule output.word leaf).length,
      (if normalThreeSelectCore output leaf i = true then 1 else 2) =
        normalThreeCountCore output leaf + 2 * notNormalThreeCountCore output leaf := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    unfold normalThreeCountCore notNormalThreeCountCore
    simp only [Bool.not_eq_true, mul_one]
    ring
  calc (output.word.target leaf.1).incidence.atomCount =
        (Finset.univ : Finset (output.word.target leaf.1).incidence.Atom).card := by
          simp only [Finset.card_univ, RawIncidence.Atom, Identity.card]
    _ ≤ ((Finset.range (outputMolecule output.word leaf).length).biUnion
          (componentAtoms (outputMolecule output.word leaf))).card := Finset.card_le_card cover
    _ ≤ ∑ i ∈ Finset.range (outputMolecule output.word leaf).length,
          (componentAtoms (outputMolecule output.word leaf) i).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ Finset.range (outputMolecule output.word leaf).length,
          (if normalThreeSelectCore output leaf i = true then 1 else 2) := Finset.sum_le_sum small
    _ = normalThreeCountCore output leaf + 2 * notNormalThreeCountCore output leaf := sum

/-- **The selected leaves of a word leaf's extended co-spine are its normal `{3}`
components**: `selectedCountB = #N{3}`. -/
theorem selectedCountB_outputCoSpineBCore (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    selectedCountB (outputCoSpineBCore output leaf (normalThreeSelectCore output leaf) noTwo).2 =
      normalThreeCountCore output leaf := by
  let twf := (output.word.trace leaf.1).target_wellFormed
  let full := targetFullCore output leaf
  have regular := (output.word.target leaf.1).incidence.isRegular_of_isFull full
  have chrono := chronoValidB_refinePlan_run twf.linePathWellFormed twf.parentAcyclic regular
    (normalThreeSelectCore output leaf) leaf.2 Set.univ (output.legal leaf)
    (output_shapesBCore output leaf)
  have readback : selectedCountB
      (outputCoSpineBCore output leaf (normalThreeSelectCore output leaf) noTwo).2 =
      selectedThreeCountB (refinePlanB (normalThreeSelectCore output leaf)
        (outputMolecule output.word leaf)).reverse.dropLast :=
    buildB_selectedCount twf regular (output_target_noTwoCore output leaf noTwo)
      (FreeRemainder.root _ twf full)
      (refinePlanB (normalThreeSelectCore output leaf) (outputMolecule output.word leaf)).reverse
      (revValidB_reverse_of_chronoValidB ∅ _ chrono.1) (image_rootB twf full chrono.2)
  have chronoPlan : ChronoValidB (output.word.target leaf.1).incidence ∅
      (refinePlanB (normalThreeSelectCore output leaf) (outputMolecule output.word leaf)) :=
    chrono.1
  have base : selectedThreeCountB (refinePlanB (normalThreeSelectCore output leaf)
        (outputMolecule output.word leaf)).reverse.dropLast =
      selectedThreeCountB (refinePlanB (normalThreeSelectCore output leaf)
        (outputMolecule output.word leaf)) := by
    rw [List.dropLast_reverse]
    unfold selectedThreeCountB
    rw [List.countP_reverse]
    revert chronoPlan
    cases refinePlanB (normalThreeSelectCore output leaf) (outputMolecule output.word leaf) with
    | nil => intro _; rfl
    | cons head tail =>
        intro chronoPlan
        have headTag := head_not_threeB twf.atomsHaveTwoTopPorts twf.atomsHaveTwoBottomPorts
          full chronoPlan.1
        rw [List.tail_cons, List.countP_cons]
        simp [headTag]
  rw [readback, base]
  exact selectedThreeCount_refinePlanB output leaf

/-- **The unselected terminals of (9.73) on the extended co-spine**: at most
`2 · #¬N{3} + #ee`. The `{33B}` version of `card_unselectedTerminals_le`, at the Definition 9.4
selection. -/
theorem unselectedTerminalsCountB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    UnselectedTerminalsCountB output leaf (normalThreeSelectCore output leaf) noTwo := by
  unfold UnselectedTerminalsCountB
  let twf := (output.word.trace leaf.1).target_wellFormed
  let full := targetFullCore output leaf
  have regular := (output.word.target leaf.1).incidence.isRegular_of_isFull full
  have chrono := chronoValidB_refinePlan_run twf.linePathWellFormed twf.parentAcyclic regular
    (normalThreeSelectCore output leaf) leaf.2 Set.univ (output.legal leaf)
    (output_shapesBCore output leaf)
  have shapes := build_allLeafShapesB twf regular (output_target_noTwoCore output leaf noTwo) full
    (FreeRemainder.root _ twf full)
    (refinePlanB (normalThreeSelectCore output leaf) (outputMolecule output.word leaf)).reverse
    (revValidB_reverse_of_chronoValidB ∅ _ chrono.1) (image_rootB twf full chrono.2)
    (seesFaithful_root twf full) (portsComplete_root twf full)
    (fun B member isolated => isolatedWitness_of_mem_refinePlanB _ _ B
      (List.mem_reverse.mp member) isolated)
  have terminals := buildB_terminalCount_le twf regular (output_target_noTwoCore output leaf noTwo)
    (FreeRemainder.root _ twf full)
    (refinePlanB (normalThreeSelectCore output leaf) (outputMolecule output.word leaf)).reverse
    (revValidB_reverse_of_chronoValidB ∅ _ chrono.1) (image_rootB twf full chrono.2) shapes
  rw [List.length_reverse] at terminals
  have plan := length_refinePlanB_le output leaf
  have selected : (selectedTerminalComponentsB (outputCoSpineBCore output leaf
      (normalThreeSelectCore output leaf) noTwo).2).card = normalThreeCountCore output leaf := by
    rw [card_selectedTerminalComponentsB, selectedCountB_outputCoSpineBCore]
  have partition := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ
    (selectedTerminalComponentsB (outputCoSpineBCore output leaf
      (normalThreeSelectCore output leaf) noTwo).2))
  rw [Finset.card_univ, card_terminalComponent] at partition
  change terminalCount (outputCoSpineBCore output leaf (normalThreeSelectCore output leaf)
    noTwo).1 ≤ _ at terminals
  change _ ≤ _ + GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence at terminals
  omega

/-- **The selected-complement count of the clock budget on the extended co-spine** (p. 90:
`|A| ≤ 2 · #¬N{3}`, plus the atoms deleted by the leaf's deletion prefix): the `{33B}` version of
`card_sourceUnselectedAtoms_le`, at the Definition 9.4 selection. -/
theorem unselectedSourceAtomsCountB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    UnselectedSourceAtomsCountB output leaf (normalThreeSelectCore output leaf) noTwo := by
  unfold UnselectedSourceAtomsCountB leafDeletedCountCore
  have sourceCard := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (sourceSelectedAtomsB output leaf (normalThreeSelectCore output leaf)
      noTwo))
  simp only [Finset.card_univ, RawIncidence.Atom, Identity.card] at sourceCard
  have selected : (sourceSelectedAtomsB output leaf (normalThreeSelectCore output leaf)
      noTwo).card = normalThreeCountCore output leaf := by
    rw [sourceSelectedAtomsB, Finset.card_map, card_selectedAtomsB,
      selectedCountB_outputCoSpineBCore]
  have target := atomCount_target_le output leaf
  omega

end Word

/-! ## `1 ≤ ρ` at nonempty roots -/

section Rho

/-- `rootCard ≤ ρ`: the top-layer crossing number is a summand of (7.1). The statement of
`Section92ActualCandidateLeafSum.rootCard_le_definition71Rho`, re-proved here so that this
module stays below the candidate assembly. -/
theorem rootCard_le_definition71RhoB (source : InitialGainMolecule) :
    rootCard source ≤ source.definition71Rho := by
  have crossing := Finset.single_le_sum
    (fun layer (_ : layer ∈ (Finset.univ : Finset (AtomLayer source.molecule.data.layers.bounds))) =>
      Nat.zero_le (source.molecule.layerCrossingNumber layer))
    (Finset.mem_univ source.molecule.data.layers.bounds.top)
  have terminal : source.molecule.layerCrossingNumber source.molecule.data.layers.bounds.top =
      rootCard source := rfl
  rw [terminal] at crossing
  unfold InitialGainMolecule.definition71Rho
  omega

/-- **`1 ≤ ρ` at a positive root count** (p. 90, "since `ρ > 0`"), the form of the hypothesis
`1 ≤ source.definition71Rho` of the per-leaf bound at the nonempty root sets. -/
theorem one_le_definition71Rho_of_rootCard_pos (source : InitialGainMolecule)
    (positive : 0 < rootCard source) : 1 ≤ source.definition71Rho :=
  Nat.succ_le_of_lt (lt_of_lt_of_le positive (rootCard_le_definition71RhoB source))

/-- **`1 ≤ ρ` at a nonempty root label set** (`rootCard = |H|`). -/
theorem one_le_definition71Rho_of_rootLabelSet (source : InitialGainMolecule) (H : Finset ℕ)
    (nonempty : H.Nonempty)
    (roots : source.molecule.labels.rootLabelSet source.molecule.data.layers = H) :
    1 ≤ source.definition71Rho := by
  have count := q97_qualified_rootCard_eq (⟨H, roots⟩ : ExplicitRoots source)
  apply one_le_definition71Rho_of_rootCard_pos source
  rw [count]
  exact nonempty.card_pos

end Rho

/-! ## Lines, atoms and empty ends -/

section Lines

/-- **Lines, atoms and empty ends** (Definition 3.1(1b), (2)): every particle line owns exactly
one bottom end, a bottom end is an empty end or the end edge of a bottom port, and every atom has
two bottom ports, so `#lines ≤ 2 · #atoms + #ee`. An empty end is a whole atom-free line, so the
empty-end term cannot be dropped. -/
theorem lineCount_le_two_mul_atomCount_add_emptyEndCount (M : RawIncidence)
    (lineEnds : M.LineEndWellFormed) (bottomPorts : M.AtomsHaveTwoBottomPorts) :
    M.lineCount ≤ 2 * M.atomCount + GoodnessContext.emptyEndCount M := by
  have lines : M.lineCount = M.bottomEndEdges.card := by
    rw [M.card_bottomEndEdges lineEnds, Identity.card]
  have portsCard : (M.portFinset.filter fun p => M.portSide p = .bottom).card =
      2 * M.atomCount := by
    rw [Finset.card_eq_sum_card_fiberwise (f := M.portAtom) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    have fiber : ∀ a ∈ (Finset.univ : Finset M.Atom),
        ((M.portFinset.filter fun p => M.portSide p = .bottom).filter
          fun p => M.portAtom p = a).card = 2 := by
      intro a _
      have same : ((M.portFinset.filter fun p => M.portSide p = .bottom).filter
          fun p => M.portAtom p = a) = M.bottomPortsAt a := by
        ext p
        simp only [Finset.mem_filter, M.mem_portFinset, true_and, M.mem_bottomPortsAt]
        exact and_comm
      rw [same, M.card_bottomPortsAt bottomPorts a]
    rw [Finset.sum_congr rfl fiber, Finset.sum_const, Finset.card_univ, Identity.card,
      smul_eq_mul, mul_comm]
  have cover : M.bottomEndEdges ⊆ (M.edgeFinset.filter fun e => M.edgeForm e = .emptyEnd) ∪
      (M.portFinset.filter fun p => M.portSide p = .bottom).image M.portEdge := by
    intro e member
    rcases ((M.mem_bottomEndEdges e).mp member).2 with empty | ⟨p, owner, side⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨M.mem_edgeFinset e, empty⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨p, Finset.mem_filter.mpr ⟨M.mem_portFinset p, side⟩, (M.mem_portsOfEdge e p).mp owner⟩)
  have empty : (M.edgeFinset.filter fun e => M.edgeForm e = .emptyEnd).card =
      GoodnessContext.emptyEndCount M := rfl
  calc M.lineCount = M.bottomEndEdges.card := lines
    _ ≤ ((M.edgeFinset.filter fun e => M.edgeForm e = .emptyEnd) ∪
          (M.portFinset.filter fun p => M.portSide p = .bottom).image M.portEdge).card :=
        Finset.card_le_card cover
    _ ≤ (M.edgeFinset.filter fun e => M.edgeForm e = .emptyEnd).card +
          ((M.portFinset.filter fun p => M.portSide p = .bottom).image M.portEdge).card :=
        Finset.card_union_le _ _
    _ ≤ GoodnessContext.emptyEndCount M +
          (M.portFinset.filter fun p => M.portSide p = .bottom).card :=
        Nat.add_le_add (le_of_eq empty) Finset.card_image_le
    _ = 2 * M.atomCount + GoodnessContext.emptyEndCount M := by rw [portsCard, Nat.add_comm]

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **The source lines of a word leaf**: `#lines(source) ≤ 2 · #atoms(source) + #ee(target)`.
The deletion prefix keeps every line (`ODeletionPrefix.lineEquiv`) and its target atoms are
retained source atoms (`retainedAtomEmbedding`); `#ee(target)` is the empty-end count of
(9.54). -/
theorem source_lineCount_le_leaf (output : PerLeafCore constants input) (leaf : Leaf output.word) :
    source.molecule.data.incidence.lineCount ≤
      2 * source.molecule.data.incidence.atomCount +
        GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence := by
  have twf := (output.word.trace leaf.1).target_wellFormed
  have lines : source.molecule.data.incidence.lineCount =
      (output.word.target leaf.1).incidence.lineCount := by
    simpa only [Identity.card] using Fintype.card_congr (output.word.trace leaf.1).lineEquiv
  have atoms : (output.word.target leaf.1).incidence.atomCount ≤
      source.molecule.data.incidence.atomCount := by
    simpa only [Identity.card] using
      Fintype.card_le_of_embedding (output.word.trace leaf.1).retainedAtomEmbedding
  have target := lineCount_le_two_mul_atomCount_add_emptyEndCount
    (output.word.target leaf.1).incidence twf.lineEndWellFormed twf.atomsHaveTwoBottomPorts
  omega

/-- **The restored source factor on a word leaf.** With the (9.54) empty-end count and
`Bq + 1 ≤ |log ε|`, the source line factor `(Bq + 1) ^ #lines` of the sector constant is at most
`((Bq + 1) ^ 2) ^ #atoms · |log ε| ^ (C954 (#good + ρ))`: the form in which the per-leaf bound can
use `source_lineCount_le_leaf` (lines may be atom-free). -/
theorem sourceLineFactor_le_leaf (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (C954 : ℕ) (count954 : Eq954LeafCountBoundCore C954 output leaf)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq) (large : Bq + 1 ≤ |Real.log epsilon|) :
    (Bq + 1) ^ source.molecule.data.incidence.lineCount ≤
      ((Bq + 1) ^ 2) ^ source.molecule.data.incidence.atomCount *
        |Real.log epsilon| ^ ((C954 : ℝ) *
          ((goodCount input output.word leaf : ℝ) + (source.definition71Rho : ℝ))) := by
  have BqOne : 1 ≤ Bq + 1 := by linarith
  have logOne : 1 ≤ |Real.log epsilon| := BqOne.trans large
  have count := source_lineCount_le_leaf output leaf
  have emptyReal : ((GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence : ℕ) : ℝ) ≤
      (C954 : ℝ) * ((goodCount input output.word leaf : ℝ) + (source.definition71Rho : ℝ)) := by
    exact_mod_cast count954.emptyEnd_le
  have sourceNonnegative : 0 ≤ ((Bq + 1) ^ 2) ^ source.molecule.data.incidence.atomCount :=
    pow_nonneg (pow_nonneg (by linarith) 2) _
  calc (Bq + 1) ^ source.molecule.data.incidence.lineCount ≤
        (Bq + 1) ^ (2 * source.molecule.data.incidence.atomCount +
          GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence) :=
        pow_le_pow_right₀ BqOne count
    _ = ((Bq + 1) ^ 2) ^ source.molecule.data.incidence.atomCount *
          (Bq + 1) ^ GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence := by
        rw [pow_add, pow_mul]
    _ ≤ ((Bq + 1) ^ 2) ^ source.molecule.data.incidence.atomCount *
          |Real.log epsilon| ^ GoodnessContext.emptyEndCount
            (output.word.target leaf.1).incidence :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) large _) sourceNonnegative
    _ = ((Bq + 1) ^ 2) ^ source.molecule.data.incidence.atomCount *
          |Real.log epsilon| ^ ((GoodnessContext.emptyEndCount
            (output.word.target leaf.1).incidence : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le logOne emptyReal)
          sourceNonnegative

end Lines

/-! ## The size of the actual sources -/

section Size

open Section92ActualCoveredWordVelocityTailB Section6InitialGainSourceSize

/-- **The number of atoms is at most `|log ε| ^ velocityTailSizeExponent d L`** for every source
in the membership premise of the per-leaf bound (regular `F` or bounded error `F`
representative at the cap layer), once `ε ≤ e^{-(Γ+2)}`: the published raw carrier caps
`regular_rawBounds`/`boundedError_rawBounds` and their natural-cap logarithmic bound
`naturalCaps_logBounds`, as `lineCount_cast_le_log_pow`. The exponent
`L + ((10d)²)^L·(1 + 20d) + 2` is fixed by `d` and `L` before `ε`. -/
theorem atomCount_cast_le_log_pow (p : Proposition325Parameters) {d layers Gamma : ℕ}
    (hd : 2 ≤ d) (dimensionEq : p.scaleDimension = d) (layersEq : p.L = layers)
    (GammaEq : p.Gamma = Gamma) (small : p.epsilon ≤ Real.exp (-((Gamma : ℝ) + 2)))
    (source : InitialGainMolecule) (capLayer : PositiveCumulantLayerIndex p.L)
    (member : source.ExactIsFRepresentative (p.fParameters capLayer) ∨
      source.ExactIsFErrorRepresentativeBounded (p.fParameters capLayer)) :
    (source.molecule.data.incidence.atomCount : ℝ) ≤
      |Real.log p.epsilon| ^ ((velocityTailSizeExponent d layers : ℕ) : ℝ) := by
  have logBound : Real.log p.epsilon ≤ -((Gamma : ℝ) + 2) := by
    have bound := Real.log_le_log p.epsilon_positive small
    rwa [Real.log_exp] at bound
  have GammaNonnegative : (0 : ℝ) ≤ Gamma := Nat.cast_nonneg Gamma
  have logNegative : Real.log p.epsilon < 0 := by linarith
  have logSmall : (p.Gamma : ℝ) + 2 ≤ |Real.log p.epsilon| := by
    rw [GammaEq, abs_of_neg logNegative]
    linarith
  have dimension : 1 ≤ p.scaleDimension := by omega
  have atoms : source.molecule.data.incidence.atomCount ≤
      (p.fParameters capLayer).exactFAtomBound := by
    rcases member with regular | error
    · exact (regular_rawBounds p capLayer source regular).2
    · exact (boundedError_rawBounds p capLayer source error).2
  have caps := (naturalCaps_logBounds p dimension logSmall capLayer).2
  rw [Real.rpow_natCast, ← proposition104SizeExponent_eq p dimensionEq layersEq]
  exact (Nat.cast_le.mpr atoms).trans caps

/-- The regular candidates of `BlueprintActualImageClassRateAssembly` (qualified regular
members) are in the membership premise of the per-leaf bound. -/
theorem member_of_regularQualifiedMember {parameters : MoleculeData.Definition320Parameters}
    {source : InitialGainMolecule} (member : QualifiedMember parameters .regular source) :
    source.ExactIsFRepresentative parameters ∨
      source.ExactIsFErrorRepresentativeBounded parameters :=
  Or.inl member.1

/-- The later-error and first-error candidates of `BlueprintActualImageClassRateAssembly`
(normalized `F^err` members) are in the membership premise of the per-leaf bound. -/
theorem member_of_normalizedErrorMember {parameters : MoleculeData.Definition320Parameters}
    {source : InitialGainMolecule}
    (member : Proposition97NormalizedError.Member parameters source) :
    source.ExactIsFRepresentative parameters ∨
      source.ExactIsFErrorRepresentativeBounded parameters :=
  Or.inr member.1.1

end Size

end

end Boltzmann.Estimates.Section92ActualLeafCountsB
