module

public import Boltzmann.Estimates.Prop97C12CurrentChoiceTwoGoodnessReferences
public import Boltzmann.Molecule.Section14RecordedOperation
public import Boltzmann.Molecule.Cutting.Prop123Tree
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Choice 2 chronological good-count assembly for current Definition 9.4

Restrict the same original support, prepend the actual earlier components,
and add the distinct block gains in the literal final list. The native
block gains are supplied by the current original-reference producer.
The tree, subcase count, component list and physical parameters remain
those of the original chronological construction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
open Classical
noncomputable section

private theorem good_restrict {M : RawIncidence} {d : ℕ} (epsilon : ℝ)
    {small large : Set (Definition94Variables d M)} (subset : small ⊆ large)
    (links : InitialLinkData M) (layers : LayerData M)
    (earlier : M.CutMolecule) (X : M.CutComponent)
    (good : (GoodnessContext.mk epsilon large links layers).IsGood earlier X) :
    (GoodnessContext.mk epsilon small links layers).IsGood earlier X := by
  have restrict {P : Definition94Variables d M → Prop}
      (h : ∀ z ∈ large, P z) : ∀ z ∈ small, P z := fun z hz => h z (subset hz)
  rcases good with three | pairA | pairB | pair44 | four
  · left
    obtain ⟨shape, n, atoms, fixed, fixedForm, owner, witness⟩ := three
    refine ⟨shape, n, atoms, fixed, fixedForm, owner, ?_⟩
    rcases witness with ⟨n', e', prior, close⟩ | ⟨ei, ej, ends, close⟩
    · left; refine ⟨n', e', prior, ?_⟩
      rcases close with time | ⟨e, free, atN, nonserial, near | linked⟩
      · exact Or.inl (restrict time)
      · exact Or.inr ⟨e, free, atN, nonserial, Or.inl (restrict near)⟩
      · exact Or.inr ⟨e, free, atN, nonserial, Or.inr linked⟩
    · right; refine ⟨ei, ej, ends, ?_⟩
      rcases close with velocity | position | linked
      · exact Or.inl (restrict velocity)
      · exact Or.inr (Or.inl (restrict position))
      · exact Or.inr (Or.inr linked)
  · right; left
    obtain ⟨shape, n1, n2, different, atoms, e1, e7, fixed1, owner1, fixed7, owner7, far⟩ := pairA
    refine ⟨shape, n1, n2, different, atoms, e1, e7, fixed1, owner1, fixed7, owner7, ?_⟩
    rcases far with position | velocity | time | layer
    · exact Or.inl (restrict position)
    · exact Or.inr (Or.inl (restrict velocity))
    · exact Or.inr (Or.inr (Or.inl (restrict time)))
    · exact Or.inr (Or.inr (Or.inr layer))
  · right; right; left
    obtain ⟨shape, n1, n2, different, atoms, c1, c2, ⟨a, member, ei, ej, ends, velocity⟩, time⟩ := pairB
    exact ⟨shape, n1, n2, different, atoms, c1, c2,
      ⟨a, member, ei, ej, ends, restrict velocity⟩, restrict time⟩
  · right; right; right; left
    obtain ⟨shape, n1, n2, different, atoms, e1, e7, free1, owner1, free7, owner7, becomes, position, velocity⟩ := pair44
    exact ⟨shape, n1, n2, different, atoms, e1, e7, free1, owner1, free7, owner7,
      becomes, restrict position, restrict velocity⟩
  · right; right; right; right
    obtain ⟨shape, n, atoms, witness⟩ := four
    refine ⟨shape, n, atoms, ?_⟩
    rcases witness with ⟨n', e', prior, e, free, owner, near | linked⟩ | ⟨ei, ej, ends, close⟩
    · exact Or.inl ⟨n', e', prior, e, free, owner, Or.inl (restrict near)⟩
    · exact Or.inl ⟨n', e', prior, e, free, owner, Or.inr linked⟩
    · right; refine ⟨ei, ej, ends, ?_⟩
      rcases close with velocity | position | linked
      · exact Or.inl (restrict velocity)
      · exact Or.inr (Or.inl (restrict position))
      · exact Or.inr (Or.inr linked)

/-- Restrict the support to actual read states or to additional cluster
subcases while retaining the original component order and good count. -/
theorem prop97_current_choice_two_goodCount_restrict {M : RawIncidence} {d : ℕ} (epsilon : ℝ)
    {small large : Set (Definition94Variables d M)} (subset : small ⊆ large)
    (links : InitialLinkData M) (layers : LayerData M) (pieces : M.CutMolecule) :
    (GoodnessContext.mk epsilon large links layers).goodCount pieces ≤
      (GoodnessContext.mk epsilon small links layers).goodCount pieces := by
  unfold GoodnessContext.goodCount
  simp only [← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro i _ counted
  simp only [decide_eq_true_eq] at counted ⊢
  obtain ⟨X, position, good⟩ := counted
  exact ⟨X, position, good_restrict epsilon subset links layers (pieces.take i) X good⟩

private theorem good_prepend {M : RawIncidence} {d : ℕ} (ctx : GoodnessContext d M)
    (prior earlier : M.CutMolecule) (X : M.CutComponent) (good : ctx.IsGood earlier X) :
    ctx.IsGood (prior ++ earlier) X := by
  have keep {n : M.Atom} {p : M.Port}
      (old : GoodnessContext.EarlierLivePort earlier n p) :
      GoodnessContext.EarlierLivePort (prior ++ earlier) n p := by
    obtain ⟨Y, member, atom, owner, live⟩ := old
    exact ⟨Y, List.mem_append_right _ member, atom, owner, live⟩
  rcases good with three | pairA | pairB | pair44 | four
  · left
    obtain ⟨shape, n, atoms, e, fixed, owner, witness⟩ := three
    refine ⟨shape, n, atoms, e, fixed, owner, ?_⟩
    rcases witness with ⟨n', e', earlier, close⟩ | ends
    · exact Or.inl ⟨n', e', keep earlier, close⟩
    · exact Or.inr ends
  · exact Or.inr (Or.inl pairA)
  · exact Or.inr (Or.inr (Or.inl pairB))
  · exact Or.inr (Or.inr (Or.inr (Or.inl pair44)))
  · right; right; right; right
    obtain ⟨shape, n, atoms, witness⟩ := four
    refine ⟨shape, n, atoms, ?_⟩
    rcases witness with ⟨n', e', earlier, close⟩ | ends
    · exact Or.inl ⟨n', e', keep earlier, close⟩
    · exact Or.inr ends

/-- Good positions of both actual chronological blocks survive their
concatenation, including references to earlier components within a block. -/
theorem prop97_current_choice_two_goodCount_append {M : RawIncidence} {d : ℕ} (ctx : GoodnessContext d M)
    (first second : M.CutMolecule) :
    ctx.goodCount first + ctx.goodCount second ≤ ctx.goodCount (first ++ second) := by
  unfold GoodnessContext.goodCount
  simp only [← List.countP_eq_length_filter, List.length_append, List.range_add,
    List.countP_append, List.countP_map]
  apply Nat.add_le_add
  · apply List.countP_mono_left
    intro i member good
    have bound : i < first.length := List.mem_range.mp member
    simp only [decide_eq_true_eq] at good ⊢
    obtain ⟨X, position, counted⟩ := good
    refine ⟨X, ?_, ?_⟩
    · rwa [List.getElem?_append_left bound]
    · rwa [List.take_append_of_le_length (Nat.le_of_lt bound)]
  · apply List.countP_mono_left
    intro i _ good
    simp only [Function.comp_apply, decide_eq_true_eq] at good ⊢
    obtain ⟨X, position, counted⟩ := good
    refine ⟨X, ?_, ?_⟩
    · rwa [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    · rw [List.take_length_add_append]
      exact good_prepend ctx first (second.take i) X counted

/-- Summing the original block counts gives a lower bound for the one
literal final component list used by the whole operation sequence. -/
theorem prop97_current_choice_two_goodCount_flatten {M : RawIncidence} {d : ℕ} (ctx : GoodnessContext d M)
    (blocks : List M.CutMolecule) :
    (blocks.map ctx.goodCount).sum ≤ ctx.goodCount blocks.flatten := by
  induction blocks with
  | nil => simp [GoodnessContext.goodCount]
  | cons first rest ih =>
      simp only [List.map_cons, List.sum_cons, List.flatten_cons]
      exact (Nat.add_le_add_left ih _).trans (prop97_current_choice_two_goodCount_append ctx first rest.flatten)

/-- Distinct original cluster blocks contribute their full good count on one common support. -/
theorem prop97_current_choice_two_goodCount_indexed {M : RawIncidence} {d n : ℕ} (ctx : GoodnessContext d M)
    (blocks : Fin n → M.CutMolecule) {Q : Type} [Fintype Q] [DecidableEq Q]
    (index : Q ↪ Fin n) (good : ∀ q, 1 ≤ ctx.goodCount (blocks (index q))) :
    Fintype.card Q ≤ ctx.goodCount (List.ofFn blocks).flatten := by
  let indices := (Finset.univ : Finset Q).image index
  have perIndex : ∀ i ∈ indices, 1 ≤ ctx.goodCount (blocks i) := by
    intro i member
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp member
    exact good q
  have bound : indices.card ≤ ∑ i ∈ indices, ctx.goodCount (blocks i) := by
    calc
      indices.card = ∑ _i ∈ indices, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum perIndex
  have full : (∑ i ∈ indices, ctx.goodCount (blocks i)) ≤ ∑ i, ctx.goodCount (blocks i) :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have flat := prop97_current_choice_two_goodCount_flatten ctx (List.ofFn blocks)
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply] at flat
  have card : indices.card = Fintype.card Q := by
    rw [Finset.card_image_of_injective _ index.injective, Finset.card_univ]
  exact card ▸ bound.trans (full.trans flat)

/-- The actual original complete run, with one near/far certificate per
distinct block rank, is a legal operation tree with all gains added. -/
theorem prop97_current_choice_two_cluster_good_tree (M : RawIncidence)
    (R : M.proposition1217Run) (start : R.start = Finset.univ) (complete : R.remaining = ∅)
    (nonempty : (Finset.univ : Finset M.Atom).Nonempty)
    {n : ℕ} (blocks : Fin n → M.proposition1217Run)
    (record : R.steps = (List.ofFn fun i => (blocks i).steps).flatten)
    {Q : Type} [Fintype Q] [DecidableEq Q] (index : Q ↪ Fin n)
    (pairs : Q → M.Edge × M.Edge) {d : ℕ} (epsilon : ℝ)
    (support : Set (Definition94Variables d M)) (links : InitialLinkData M) (layers : LayerData M)
    (good : ∀ q (j : Fin 2),
      1 ≤ (GoodnessContext.mk epsilon (support ∩ nearFarCases d M epsilon (pairs q).1 (pairs q).2 j)
        links layers).goodCount (M.section14RecordedPieces (blocks (index q)).steps)) :
    ∃ tree : OperationTree M (Definition94Variables d M), tree.subCases = 2 ^ Fintype.card Q ∧
      ∀ branch : OperationTree.Branch tree,
        branch.Legal (baseState M support) ∧
        (branch.run (baseState M support)).molecule = M.section14RecordedPieces R.steps ∧
        Fintype.card Q ≤ (GoodnessContext.mk epsilon (branch.run (baseState M support)).restriction links layers).goodCount
          (branch.run (baseState M support)).molecule := by
  let pairList := (Finset.univ : Finset Q).toList.map pairs
  refine ⟨splitTree d M epsilon pairList (OperationTree.ofCuts M _ (R.steps.map Prod.snd) 0), ?_, ?_⟩
  · rw [splitTree_subCases, OperationTree.subCases_eq_one_of_isCuttingSequence _
      (OperationTree.ofCuts_isCuttingSequence M _ _ 0), mul_one]
    simp only [pairList, List.length_map, Finset.length_toList, Finset.card_univ]
  · intro branch
    obtain ⟨restricted, subset, cases, run, legal⟩ := splitTree_branch d M epsilon pairList
      (R.steps.map Prod.snd) branch [CutComponent.whole M] support
    have cut := M.section14_recorded_complete_operation (Definition94Variables d M) R
      (start.symm ▸ nonempty) complete restricted
    have whole : CutComponent.remainderOf M R.start = CutComponent.whole M := by rw [start]; rfl
    dsimp only at cut
    rw [whole] at cut
    have output : branch.run (baseState M support) = ⟨M.section14RecordedPieces R.steps, restricted⟩ :=
      run.trans cut.2
    refine ⟨legal.mpr cut.1, congrArg OperationTree.State.molecule output, ?_⟩
    rw [output]
    let ctx : GoodnessContext d M := ⟨epsilon, restricted, links, layers⟩
    have blockGood (q : Q) : 1 ≤ ctx.goodCount (M.section14RecordedPieces (blocks (index q)).steps) := by
      have pairMember : pairs q ∈ pairList :=
        List.mem_map.mpr ⟨q, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
      obtain ⟨j, included⟩ := cases (pairs q) pairMember
      exact (good q j).trans (prop97_current_choice_two_goodCount_restrict epsilon
        (small := restricted) (large := support ∩ nearFarCases d M epsilon (pairs q).1 (pairs q).2 j)
        (fun _ member => ⟨subset member, included member⟩) links layers _)
    have count := prop97_current_choice_two_goodCount_indexed ctx (fun i => M.section14RecordedPieces (blocks i).steps) index blockGood
    have components : M.section14RecordedPieces R.steps =
        (List.ofFn fun i => M.section14RecordedPieces (blocks i).steps).flatten := by
      rw [record]
      simp only [section14RecordedPieces, List.map_flatten, List.map_ofFn]
      rfl
    rwa [components]

end
end Boltzmann.Molecule.RawIncidence
