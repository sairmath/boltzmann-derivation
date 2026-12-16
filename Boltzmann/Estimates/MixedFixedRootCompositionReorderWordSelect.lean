module

public import Boltzmann.Estimates.MixedFixedRootCompositionReorderWordStatement

/-!
# Equation (9.66) for an actual word: the selection is exactly the normal `{3}`

Locked arXiv:2408.07818v3, Definition 9.4(1b) and (3a) (printed p. 83),
(9.65) (p. 87), Definition 8.11 (p. 71).

For every leaf of a produced `Proposition97Qualified.Output` without `{33B}`
components, the selected atoms of the refined co-spine `wordSpine` are
EXACTLY the atoms of the run-output components that are `{3}` and normal in
the classification of `Output.classified` (`mem_selectedAtoms_wordSpine`):

* a selected node of the refined co-spine is the peeled node of a refined
  block whose tag is `{3}` and whose selection flag is set
  (`build_selectedAtoms`, by induction over the actual peeling);
* the flag is `normalThreeSelect`, which is set only on `{3}` components that
  are normal; in particular the `{3}` block refined out of a `{33A}`
  component is never selected (`normalThreeSelect_eq_false_of_not_three`);
* the first block of the plan is the base leaf of the co-spine and is never
  selected; it cannot be a `{3}` block, since every atom of the full target
  has degree four in the initial state (`degreeIn_univ_of_isFull`).

Not claimed: counts of unselected terminals, shapes of terminals, `{33B}`
leaves, or any analytic statement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.Reorder.Word

open Classical
open HardSphere.Proposition97Qualified
open ActualProfileCutTree ActualProfileCutTree.P818
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open RawIncidence RawIncidence.CutComponent RawIncidence.OperationTree
open Blocks

noncomputable section

/-! ## Selected blocks of a plan -/

/-- The atoms of the selected `{3}` blocks of a list of refined blocks. -/
def selectedBlockAtoms {M : RawIncidence} : List (Block M) → Finset M.Atom
  | [] => ∅
  | B :: L => (if B.select = true ∧ B.tag = .three then B.atoms else ∅) ∪ selectedBlockAtoms L

theorem mem_selectedBlockAtoms {M : RawIncidence} :
    ∀ (L : List (Block M)) (a : M.Atom),
      a ∈ selectedBlockAtoms L ↔ ∃ B ∈ L, B.select = true ∧ B.tag = .three ∧ a ∈ B.atoms
  | [], a => by simp [selectedBlockAtoms]
  | B :: L, a => by
      rw [selectedBlockAtoms, Finset.mem_union, mem_selectedBlockAtoms L a]
      constructor
      · rintro (h | ⟨C, hC, hsel, htag, ha⟩)
        · by_cases hB : B.select = true ∧ B.tag = .three
          · rw [ite_eq_left hB] at h
            exact ⟨B, List.mem_cons.mpr (Or.inl rfl), hB.1, hB.2, h⟩
          · rw [ite_eq_right hB] at h
            exact absurd h (Finset.notMem_empty a)
        · exact ⟨C, List.mem_cons.mpr (Or.inr hC), hsel, htag, ha⟩
      · rintro ⟨C, hC, hsel, htag, ha⟩
        rcases List.mem_cons.mp hC with rfl | hC
        · left
          rw [ite_eq_left ⟨hsel, htag⟩]
          exact ha
        · right
          exact ⟨C, hC, hsel, htag, ha⟩

/-! ## The selected atoms contributed by one peeled block -/

section Peel

variable {T : MoleculeData}

/-- The selected atoms of a peel node, read in the target: the node's own
selected sites `H` and the selected atoms of every continuation. -/
private def PeelReadback (R : FreeRemainder T) (node : PeelNode R.data R.wf)
    (H : Finset T.incidence.Atom) : Prop :=
  ∀ (free : CutTree (generalCutOutputData R.data R.wf node.selection true)
      (generalCutOutputData_wellFormed R.data R.wf node.selection true))
    (next : CoSpine free),
    (selectedAtoms (node.node free next)).map R.atom =
      H ∪ (selectedAtoms next).map (R.peel node.selection).atom

private theorem peelReadback_ofKept (R : FreeRemainder T)
    (selection : Finset R.data.incidence.Atom) (step : KeptStep R.data R.wf selection) :
    PeelReadback R (PeelNode.ofKept selection step) ∅ := by
  intro free next
  rw [Finset.empty_union]
  change ((selectedAtoms next).map
    (P818.outputAtomEmbedding R.data R.wf selection true)).map R.atom = _
  rw [Finset.map_map]
  rfl

private theorem peelReadback_collision (R : FreeRemainder T) (s : R.data.incidence.Atom)
    (kind : R.data.incidence.atomKind s = .C)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase s) false).incidence.PieceIsThree
      Finset.univ Finset.univ) :
    PeelReadback R ⟨Finset.univ.erase s,
      fun free next => .collisionSelect R.wf s kind shape free next⟩ {R.atom s} := by
  intro free next
  change (insert s ((selectedAtoms next).map
    (P818.outputAtomEmbedding R.data R.wf (Finset.univ.erase s) true))).map R.atom = _
  rw [Finset.map_insert, Finset.map_map, Finset.insert_eq]
  rfl

private theorem peelReadback_normal (R : FreeRemainder T) {target : MoleculeData}
    (deletion : ODeletion R.data target)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
      false).incidence.PieceIsThree Finset.univ Finset.univ) :
    PeelReadback R ⟨Finset.univ.erase deletion.site.atom,
      fun free next => .normalSelect deletion shape free next⟩
      {R.atom deletion.site.atom} := by
  intro free next
  change (insert deletion.site.atom ((selectedAtoms next).map
    (P818.outputAtomEmbedding R.data R.wf (Finset.univ.erase deletion.site.atom) true))).map
      R.atom = _
  rw [Finset.map_insert, Finset.map_map, Finset.insert_eq]
  rfl

private theorem twoNode_readback (twf : T.WellFormed) (R : FreeRemainder T)
    (B : Block T.incidence) (rest : Finset T.incidence.Atom) (v : TwoValid B rest)
    (disjoint : Disjoint B.atoms rest)
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom) :
    PeelReadback R (twoNode twf R B rest v disjoint image) ∅ := by
  unfold twoNode
  dsimp only
  split_ifs with hC
  · exact peelReadback_ofKept R _ _
  · unfold twoONode
    dsimp only
    split_ifs
    · exact peelReadback_ofKept R _ _
    · exact peelReadback_ofKept R _ _

private theorem peelReadback_congr (R : FreeRemainder T) (node : PeelNode R.data R.wf)
    {H H' : Finset T.incidence.Atom} (same : H = H') (readback : PeelReadback R node H) :
    PeelReadback R node H' := fun free next => same ▸ readback free next

private theorem threeNode_readback (R : FreeRemainder T) (B : Block T.incidence)
    (rest : Finset T.incidence.Atom) (v : ThreeValid B rest)
    (disjoint : Disjoint B.atoms rest)
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom) :
    PeelReadback R (threeNode R B rest v disjoint image)
      (if B.select = true then B.atoms else ∅) := by
  have atoms : B.atoms = {R.atom (blockAtom R (Classical.choose_spec v).1 image)} := by
    rw [blockAtom_spec R (Classical.choose_spec v).1 image]
    exact (Classical.choose_spec v).1
  cases hsel : B.select
  · simp only [Bool.false_eq_true, ite_false]
    unfold threeNode
    dsimp only
    split_ifs with hC
    · unfold threeCNode
      simp only [hsel, Bool.false_eq_true, ite_false]
      exact peelReadback_ofKept R _ _
    · unfold threeONode
      dsimp only
      simp only [hsel, Bool.false_eq_true, ite_false]
      exact peelReadback_ofKept R _ _
  · simp only [ite_true]
    unfold threeNode
    dsimp only
    split_ifs with hC
    · unfold threeCNode
      simp only [hsel, ite_true]
      exact peelReadback_congr R _ atoms.symm (peelReadback_collision R _ _ _)
    · unfold threeONode
      dsimp only
      simp only [hsel, ite_true]
      refine peelReadback_congr R _ ?_ (peelReadback_normal R _ _)
      exact (congrArg (fun x => ({R.atom x} : Finset T.incidence.Atom))
        (siteDeletion_atom _ _ _ _ _)).trans atoms.symm

private theorem peelNode_readback (twf : T.WellFormed) (R : FreeRemainder T)
    (B : Block T.incidence) (rest : Finset T.incidence.Atom)
    (valid : B.Valid (Finset.univ \ rest)) (disjoint : Disjoint B.atoms rest)
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom) :
    PeelReadback R (peelNode twf R B rest valid disjoint image)
      (if B.select = true ∧ B.tag = .three then B.atoms else ∅) := by
  have key : ∀ (tag : Tag) (htag : B.tag = tag),
      PeelReadback R (peelNodeOfTag twf R B rest tag htag valid disjoint image)
        (if B.select = true ∧ tag = .three then B.atoms else ∅) := by
    intro tag htag
    cases tag with
    | two =>
        rw [ite_eq_right (fun h => Tag.noConfusion h.2)]
        exact twoNode_readback twf R B rest _ disjoint image
    | three =>
        have hH : (if B.select = true ∧ Tag.three = Tag.three then B.atoms else ∅) =
            (if B.select = true then B.atoms else ∅) := by
          simp only [and_true]
        rw [hH]
        exact threeNode_readback R B rest _ disjoint image
    | isolated =>
        rw [ite_eq_right (fun h => Tag.noConfusion h.2)]
        exact peelReadback_ofKept R _ _
  exact key B.tag rfl

/-- **The selected atoms of a built co-spine.** Read in the target, they are
the atoms of the selected `{3}` blocks among all peeled blocks; the last block
of the reversed plan is the base leaf and contributes none. -/
theorem build_selectedAtoms (twf : T.WellFormed) :
    ∀ (R : FreeRemainder T) (rev : List (Block T.incidence)) (valid : RevValid ∅ rev)
      (image : ∀ x, x ∈ atomsOf rev ↔ x ∈ Set.range R.atom),
      (selectedAtoms (build twf R rev valid image).2).map R.atom =
        selectedBlockAtoms rev.dropLast
  | R, [], valid, image => by
      rw [build_nil]
      exact Finset.map_empty _
  | R, [B], valid, image => by
      rw [build_singleton]
      exact Finset.map_empty _
  | R, B :: B' :: rest, valid, image => by
      rw [build_cons_cons]
      have ih := build_selectedAtoms twf _ (B' :: rest) valid.2.2
        (image_next twf R B (B' :: rest) valid.1 valid.2.1 image)
      rw [peelNode_readback twf R B _ valid.1 valid.2.1 (image_head image) _ _]
      exact congrArg (fun S => (if B.select = true ∧ B.tag = .three then B.atoms else ∅) ∪ S) ih

end Peel

/-! ## The first block of a plan is never a `{3}` block -/

/-- In the initial state of a full molecule every atom has degree four. -/
theorem degreeIn_univ_of_isFull {M : RawIncidence} (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (full : M.IsFull) (a : M.Atom) :
    M.degreeIn Finset.univ a = 4 := by
  have split := M.degreeIn_add_card_fixedPortsIn htop hbottom Finset.univ a
  have empty : M.fixedPortsIn Finset.univ a = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro p member
    have fixed := ((M.mem_fixedPortsIn Finset.univ a p).mp member).2
    rw [M.portForm_univ] at fixed
    have inFixed : M.portEdge p ∈ M.fixedEndEdges := (M.mem_fixedEndEdges _).mpr fixed
    have noFixed : M.fixedEndEdges = ∅ := full
    rw [noFixed] at inFixed
    exact Finset.notMem_empty _ inFixed
  rw [empty, Finset.card_empty, Nat.add_zero] at split
  exact split

private theorem head_not_three {M : RawIncidence} (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (full : M.IsFull)
    {B : Block M} (valid : B.Valid (Finset.univ \ ∅)) : B.tag ≠ .three := by
  intro htag
  unfold Block.Valid at valid
  rw [htag] at valid
  obtain ⟨x, _, degree⟩ := valid
  rw [Finset.sdiff_empty, degreeIn_univ_of_isFull htop hbottom full x] at degree
  exact absurd degree (by norm_num)

/-! ## The refined blocks of one component -/

theorem mem_refinePlanFrom {M : RawIncidence} (select : ℕ → Bool) :
    ∀ (j : ℕ) (mol : M.CutMolecule) (B : Block M),
      B ∈ refinePlanFrom select j mol ↔
        ∃ (k : ℕ) (X : M.CutComponent), mol[k]? = some X ∧
          B ∈ refineComponent (select (j + k)) (j + k) X
  | _, [], B => by simp [refinePlanFrom]
  | j, X :: rest, B => by
      simp only [refinePlanFrom, List.mem_append]
      rw [mem_refinePlanFrom select (j + 1) rest B]
      constructor
      · rintro (h | ⟨k, Y, hY, hB⟩)
        · exact ⟨0, X, rfl, by simpa using h⟩
        · refine ⟨k + 1, Y, by simpa using hY, ?_⟩
          have : j + (k + 1) = j + 1 + k := by omega
          rw [this]
          exact hB
      · rintro ⟨k, Y, hY, hB⟩
        cases k with
        | zero =>
            left
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hY
            subst hY
            simpa using hB
        | succ k =>
            right
            refine ⟨k, Y, by simpa using hY, ?_⟩
            have : j + 1 + k = j + (k + 1) := by omega
            rw [this]
            exact hB

private theorem not_three_of_two {M : RawIncidence} {X : M.CutComponent}
    (two : X.IsTwo) : ¬ X.IsThree := by
  rintro ⟨n, hn, degree⟩
  obtain ⟨m, hm, mTwo⟩ := two
  have same : m = n := by
    have member : m ∈ X.atoms := by rw [hm]; exact Finset.mem_singleton_self m
    rw [hn] at member
    exact Finset.mem_singleton.mp member
  subst same
  have := mTwo.1
  omega

private theorem not_three_of_thirtyThreeA {M : RawIncidence} {X : M.CutComponent}
    (thirtyThreeA : X.IsThirtyThreeA) : ¬ X.IsThree := by
  rintro ⟨n, hn, _⟩
  obtain ⟨m, m', hne, hatoms, _⟩ := thirtyThreeA.1
  rw [hn] at hatoms
  have hm : m ∈ ({n} : Finset M.Atom) := by
    rw [hatoms]
    exact Finset.mem_insert_self m _
  have hm' : m' ∈ ({n} : Finset M.Atom) := by
    rw [hatoms]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self m')
  exact hne ((Finset.mem_singleton.mp hm).trans (Finset.mem_singleton.mp hm').symm)

/-- A selected `{3}` block of a component refines a `{3}` component, with the
same atoms, provided the flag is set only on `{3}` components. -/
private theorem refineComponent_selected_three {M : RawIncidence} (b : Bool) (k : ℕ)
    (X : M.CutComponent) (onlyThree : b = true → X.IsThree) (B : Block M)
    (member : B ∈ refineComponent b k X) (selected : B.select = true)
    (tag : B.tag = .three) : X.IsThree ∧ B.atoms = X.atoms := by
  unfold refineComponent at member
  split_ifs at member with htwo hthree hiso hA
  · simp only [List.mem_singleton] at member
    subst member
    exact absurd selected (by simp)
  · simp only [List.mem_singleton] at member
    subst member
    exact ⟨hthree, rfl⟩
  · simp only [List.mem_singleton] at member
    subst member
    exact absurd selected (by simp)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with member | member
    · subst member
      exact absurd (onlyThree selected) (not_three_of_thirtyThreeA hA)
    · subst member
      exact absurd selected (by simp)
  · simp at member

/-! ## The selection of a word leaf -/

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

theorem normalThreeSelect_iff (output : Output constants input) (leaf : Leaf output.word)
    (i : ℕ) :
    normalThreeSelect output leaf i = true ↔
      ∃ X, (outputMolecule output.word leaf)[i]? = some X ∧ X.IsThree ∧
        InitialGainGoodness.Component.IsNormal (inheritedGain output.word leaf)
          (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take i) X :=
  decide_eq_true_iff

/-- **Only normal `{3}` components are flagged**; in particular never a
`{33A}` component, a `{2}`, `{4}` or `{44}` component. -/
theorem normalThreeSelect_eq_false_of_not_three (output : Output constants input)
    (leaf : Leaf output.word) (i : ℕ) {X : (output.word.target leaf.1).incidence.CutComponent}
    (hX : (outputMolecule output.word leaf)[i]? = some X) (notThree : ¬ X.IsThree) :
    normalThreeSelect output leaf i = false := by
  by_contra flagged
  rw [Bool.not_eq_false, normalThreeSelect_iff] at flagged
  obtain ⟨Y, hY, three, _⟩ := flagged
  rw [hX, Option.some.injEq] at hY
  subst hY
  exact notThree three

theorem normalThreeSelect_thirtyThreeA (output : Output constants input)
    (leaf : Leaf output.word) (i : ℕ) {X : (output.word.target leaf.1).incidence.CutComponent}
    (hX : (outputMolecule output.word leaf)[i]? = some X) (thirtyThreeA : X.IsThirtyThreeA) :
    normalThreeSelect output leaf i = false :=
  normalThreeSelect_eq_false_of_not_three output leaf i hX (not_three_of_thirtyThreeA thirtyThreeA)

/-- The selected atoms of a word leaf's refined co-spine, as the selected
`{3}` blocks of its refined plan except the first (base) block. -/
theorem selectedAtoms_wordSpine (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) :
    selectedAtoms (wordSpine output leaf no33B).2 =
      selectedBlockAtoms
        (refinePlan (normalThreeSelect output leaf) (outputMolecule output.word leaf)).reverse.dropLast := by
  let twf := (output.word.trace leaf.1).target_wellFormed
  let full := targetFull output leaf
  have chrono := chronoValid_refinePlan_run twf.linePathWellFormed twf.parentAcyclic
    ((output.word.target leaf.1).incidence.isRegular_of_isFull full)
    (normalThreeSelect output leaf) leaf.2 Set.univ (output.legal leaf)
    (Blocks.output_shapes output leaf (no33B leaf))
  have readback := build_selectedAtoms twf (FreeRemainder.root _ twf full)
    (refinePlan (normalThreeSelect output leaf) (outputMolecule output.word leaf)).reverse
    (revValid_reverse_of_chronoValid ∅ _ chrono.1) (image_root twf full chrono.2)
  ext a
  have member := Finset.ext_iff.mp readback a
  simp only [Finset.mem_map] at member
  constructor
  · intro selected
    exact member.mp ⟨a, selected, rfl⟩
  · intro selected
    obtain ⟨b, hb, same⟩ := member.mpr selected
    have equal : b = a := same
    rw [← equal]
    exact hb

/-- **Equation (9.66) selects exactly the normal `{3}` components.** An atom
of the leaf's target is a selected site of its refined co-spine iff it is
the atom of a run-output component that is `{3}` and normal in the
classification of `Output.classified`. -/
theorem mem_selectedAtoms_wordSpine (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (a : (output.word.target leaf.1).incidence.Atom) :
    a ∈ selectedAtoms (wordSpine output leaf no33B).2 ↔
      ∃ (i : ℕ) (X : (output.word.target leaf.1).incidence.CutComponent),
        (outputMolecule output.word leaf)[i]? = some X ∧ X.atoms = {a} ∧ X.IsThree ∧
          InitialGainGoodness.Component.IsNormal (inheritedGain output.word leaf)
            (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take i)
            X := by
  let mol := outputMolecule output.word leaf
  let sel := normalThreeSelect output leaf
  let twf := (output.word.trace leaf.1).target_wellFormed
  let full := targetFull output leaf
  have onlyThree : ∀ k (X : (output.word.target leaf.1).incidence.CutComponent),
      mol[k]? = some X → sel k = true → X.IsThree := by
    intro k X hX flagged
    obtain ⟨Y, hY, three, _⟩ := (normalThreeSelect_iff output leaf k).mp flagged
    rw [hX, Option.some.injEq] at hY
    subst hY
    exact three
  rw [selectedAtoms_wordSpine, mem_selectedBlockAtoms, List.dropLast_reverse]
  constructor
  · rintro ⟨B, member, selected, tag, ha⟩
    have inPlan : B ∈ refinePlanFrom sel 0 mol :=
      List.mem_of_mem_tail (List.mem_reverse.mp member)
    obtain ⟨k, X, hX, inComponent⟩ := (mem_refinePlanFrom sel 0 mol B).mp inPlan
    rw [Nat.zero_add] at inComponent
    obtain ⟨three, atoms⟩ := refineComponent_selected_three (sel k) k X
      (onlyThree k X hX) B inComponent selected tag
    have flagged : sel k = true := by
      unfold refineComponent at inComponent
      have notTwo : ¬ X.IsTwo := fun two => not_three_of_two two three
      rw [ite_eq_right notTwo, ite_eq_left three, List.mem_singleton] at inComponent
      rw [inComponent] at selected
      exact selected
    obtain ⟨Y, hY, _, normal⟩ := (normalThreeSelect_iff output leaf k).mp flagged
    rw [hX, Option.some.injEq] at hY
    subst hY
    obtain ⟨n, hn, degree⟩ := three
    have same : a = n := by
      rw [atoms, hn] at ha
      exact Finset.mem_singleton.mp ha
    subst same
    exact ⟨k, X, hX, hn, ⟨a, hn, degree⟩, normal⟩
  · rintro ⟨k, X, hX, atoms, three, normal⟩
    have flagged : sel k = true :=
      (normalThreeSelect_iff output leaf k).mpr ⟨X, hX, three, normal⟩
    let B : Block (output.word.target leaf.1).incidence := ⟨X.atoms, .three, true, k⟩
    have inComponent : B ∈ refineComponent (sel k) k X := by
      unfold refineComponent
      have notTwo : ¬ X.IsTwo := fun two => not_three_of_two two three
      rw [ite_eq_right notTwo, ite_eq_left three, flagged]
      exact List.mem_singleton.mpr rfl
    have inPlan : B ∈ refinePlanFrom sel 0 mol :=
      (mem_refinePlanFrom sel 0 mol B).mpr ⟨k, X, hX, by rw [Nat.zero_add]; exact inComponent⟩
    have chrono := chronoValid_refinePlan_run twf.linePathWellFormed twf.parentAcyclic
      ((output.word.target leaf.1).incidence.isRegular_of_isFull full) sel leaf.2 Set.univ
      (output.legal leaf) (Blocks.output_shapes output leaf (no33B leaf))
    refine ⟨B, ?_, rfl, rfl, ?_⟩
    swap
    · show a ∈ X.atoms
      rw [atoms]
      exact Finset.mem_singleton_self a
    apply List.mem_reverse.mpr
    change B ∈ (refinePlan sel mol).tail
    change B ∈ refinePlanFrom sel 0 mol at inPlan
    have chronoPlan : ChronoValid (output.word.target leaf.1).incidence ∅
        (refinePlanFrom sel 0 mol) := chrono.1
    cases hplan : refinePlanFrom sel 0 mol with
    | nil =>
        rw [hplan] at inPlan
        exact absurd inPlan List.not_mem_nil
    | cons head tail =>
        change B ∈ (refinePlanFrom sel 0 mol).tail
        rw [hplan, List.tail_cons]
        rw [hplan] at inPlan chronoPlan
        rcases List.mem_cons.mp inPlan with same | later
        · exfalso
          have headValid : head.Valid (Finset.univ \ ∅) := chronoPlan.1
          have headTag : head.tag = .three := by rw [← same]
          exact head_not_three twf.atomsHaveTwoTopPorts twf.atomsHaveTwoBottomPorts full
            headValid headTag
        · exact later

end

end Boltzmann.Molecule.MixedFixedRootComposition.Reorder.Word
