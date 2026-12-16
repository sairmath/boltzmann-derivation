module

public import Boltzmann.Estimates.MixedFixedRootCompositionReorderWordShapes
public import Boltzmann.Estimates.MixedFixedRootCompositionReorderWordCount
public import Boltzmann.Molecule.ActualDeletedFreeCutEdges

/-!
# The unselected terminals of an actual word leaf

Locked arXiv:2408.07818v3, (9.54) and the count `K = #¬N{3}` used with
Proposition 9.9 after (9.75) (printed pp. 86–89, 94–95), Definition 9.4(2)
(`#ee`, p. 83).

For a produced `Proposition97Qualified.Output` without `{33B}` components, the
number of complete terminal components of a word leaf's refined co-spine that
are not selected is at most `2 · #¬N{3}` plus the number of empty ends of the
leaf's target (`card_unselectedTerminals_le`); the empty-end count is the
`GoodnessContext.emptyEndCount` of `badCount`.

The proof:

* an actual fixed output has no empty edge, and an actual free output has
  exactly the empty edges of its input (the existing allocation law and
  `freeCutEmptyOriginalEquiv`);
* a leaf with a whole shape has at most one component with an atom, and its
  atom-free components inject into its empty edges;
* the refined plan has at most one block per normal `{3}` component and at
  most two per other component.

No estimate is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.Reorder.Word

open Classical
open HardSphere HardSphere.Proposition97Qualified
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers
open RawIncidence RawIncidence.CutComponent
open Blocks

noncomputable section

/-! ## Empty edges of the actual outputs -/

/-- An actual fixed output has no empty edge. -/
theorem emptyEndCount_fixedOutput (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) :
    GoodnessContext.emptyEndCount (generalCutOutputData data wf selection false).incidence = 0 := by
  unfold GoodnessContext.emptyEndCount
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro edge _ empty
  have emptyWhole : (generalCutData data wf selection).incidence.edgeForm
      (generalCutOutputEdgeEquiv data wf selection false edge).val = .emptyEnd :=
    (generalCutOutputEdgeEquiv_edgeForm data wf selection false edge).trans empty
  have free := generalCutEdgeFree_of_emptyEnd data wf selection
    (generalCutOutputEdgeEquiv data wf selection false edge).val emptyWhole
  have fixed := generalCutOutputEdgeEquiv_allocation data wf selection false edge
  rw [decide_eq_true free] at fixed
  cases fixed

private theorem emptyEndCount_eq_card (M : RawIncidence) :
    GoodnessContext.emptyEndCount M =
      Fintype.card {edge : M.Edge // M.edgeForm edge = .emptyEnd} := by
  unfold GoodnessContext.emptyEndCount
  rw [Fintype.card_subtype]
  rfl

/-- An actual free output has exactly the empty edges of its input. -/
theorem emptyEndCount_freeOutput (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) :
    GoodnessContext.emptyEndCount (generalCutOutputData data wf selection true).incidence =
      GoodnessContext.emptyEndCount data.incidence := by
  rw [emptyEndCount_eq_card, emptyEndCount_eq_card]
  exact Fintype.card_congr (ActualDeletedFreeCutEdges.freeCutEmptyOriginalEquiv data wf selection)

/-! ## Components of a leaf -/

/-- An atom of a complete component determines it. -/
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

/-- A bond joins the complete components of its two atoms. -/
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

/-- The atom-free complete components inject into the empty edges. -/
theorem card_atomFreeComponents_le (data : MoleculeData) (wf : data.WellFormed) :
    (Finset.univ.filter (fun c : data.incidence.MoleculeComponent =>
        ¬ ∃ a, a ∈ data.atomsInMoleculeComponents {c})).card ≤
      GoodnessContext.emptyEndCount data.incidence := by
  unfold GoodnessContext.emptyEndCount
  apply Finset.card_le_card_of_injOn (fun c => Quotient.out c)
  · intro c member
    have atomFree := (Finset.mem_filter.mp member).2
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, RawIncidence.edgeFinset, Finset.mem_univ,
      true_and]
    by_contra nonempty
    obtain ⟨port, hport⟩ := (data.incidence.edge_ne_emptyEnd_iff_exists_port
      wf.linePathWellFormed (Quotient.out c)).mp nonempty
    apply atomFree
    refine ⟨data.incidence.portAtom port, (data.mem_atomsInMoleculeComponents_iff {c} _).mpr
      ⟨Quotient.out c, data.incidence.portSide port, ?_, ?_⟩⟩
    · change data.incidence.moleculeComponentOfEdge (Quotient.out c) ∈ ({c} : Finset _)
      rw [Finset.mem_singleton]
      exact Quotient.out_eq c
    · exact (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, rfl, hport⟩
  · intro first _ second _ same
    exact Quotient.out_inj.mp same

/-- A leaf with a whole shape has at most one complete component with an atom. -/
theorem card_atomComponents_le_one (data : MoleculeData) (wf : data.WellFormed)
    (shape : LeafShape data) :
    (Finset.univ.filter (fun c : data.incidence.MoleculeComponent =>
        ∃ a, a ∈ data.atomsInMoleculeComponents {c})).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro first firstMember second secondMember
  obtain ⟨a, aMember⟩ := (Finset.mem_filter.mp firstMember).2
  obtain ⟨b, bMember⟩ := (Finset.mem_filter.mp secondMember).2
  rw [component_eq_of_atom data wf aMember, component_eq_of_atom data wf bMember]
  have single (n : data.incidence.Atom) (one : (Finset.univ : Finset data.incidence.Atom) = {n})
      (x : data.incidence.Atom) : x = n := by
    have member := Finset.mem_univ x
    rw [one] at member
    exact Finset.mem_singleton.mp member
  have pair {m n : data.incidence.Atom} (whole : (Finset.univ : Finset data.incidence.Atom) = {m, n})
      {p : data.incidence.Port} (owner : data.incidence.portAtom p = m)
      (sees : data.incidence.SeesAtom p n) :
      data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts a =
        data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts b := by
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
  rcases shape with empty | ⟨n, one, _⟩ | ⟨n, one, _⟩ | ⟨n, one, _⟩ | thirtyThreeA | fortyFour
  · exact absurd (Finset.mem_univ a) (by rw [empty]; exact Finset.notMem_empty a)
  · rw [single n one a, single n one b]
  · rw [single n one a, single n one b]
  · rw [single n one a, single n one b]
  · obtain ⟨m, n, _, whole, ⟨p, _, owner, _, _, _, sees, _⟩, _, _⟩ := thirtyThreeA.1
    exact pair whole owner sees
  · obtain ⟨m, n, _, whole, ⟨p, _, owner, _, _, _, sees, _⟩, _, _⟩ := fortyFour
    exact pair whole owner sees

/-- **A leaf with a whole shape has at most one complete component beyond its
empty edges.** -/
theorem card_moleculeComponent_le (data : MoleculeData) (wf : data.WellFormed)
    (shape : LeafShape data) :
    Fintype.card data.incidence.MoleculeComponent ≤
      1 + GoodnessContext.emptyEndCount data.incidence := by
  rw [← Finset.card_univ, ← Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset data.incidence.MoleculeComponent))
    (fun c => ∃ a, a ∈ data.atomsInMoleculeComponents {c})]
  exact Nat.add_le_add (card_atomComponents_le_one data wf shape)
    (card_atomFreeComponents_le data wf)

/-- An atom-free leaf has only its empty-edge components. -/
theorem card_moleculeComponent_le_of_atomFree (data : MoleculeData) (wf : data.WellFormed)
    (atomFree : (Finset.univ : Finset data.incidence.Atom) = ∅) :
    Fintype.card data.incidence.MoleculeComponent ≤
      GoodnessContext.emptyEndCount data.incidence := by
  have none : (Finset.univ.filter (fun c : data.incidence.MoleculeComponent =>
      ∃ a, a ∈ data.atomsInMoleculeComponents {c})).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    rintro c _ ⟨a, _⟩
    exact absurd (Finset.mem_univ a) (by rw [atomFree]; exact Finset.notMem_empty a)
  rw [← Finset.card_univ, ← Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset data.incidence.MoleculeComponent))
    (fun c => ∃ a, a ∈ data.atomsInMoleculeComponents {c}), none, Nat.zero_add]
  exact card_atomFreeComponents_le data wf

/-! ## The terminals of a built co-spine -/

section Build

variable {T : MoleculeData}

/-- **The terminals of a built co-spine**: one per block, plus the empty
edges of the remainder. -/
theorem build_terminalCount_le (twf : T.WellFormed) :
    ∀ (R : FreeRemainder T) (rev : List (Block T.incidence)) (valid : RevValid ∅ rev)
      (image : ∀ x, x ∈ atomsOf rev ↔ x ∈ Set.range R.atom),
      AllLeafShapes (build twf R rev valid image).1 →
      terminalCount (build twf R rev valid image).1 ≤
        rev.length + GoodnessContext.emptyEndCount R.data.incidence
  | R, [], valid, image, _ => by
      rw [build_nil]
      have atomFree : (Finset.univ : Finset R.data.incidence.Atom) = ∅ := by
        ext a
        simp only [Finset.mem_univ, Finset.notMem_empty, iff_false]
        intro _
        have member := (image (R.atom a)).mpr ⟨a, rfl⟩
        simp [atomsOf] at member
      change Fintype.card R.data.incidence.MoleculeComponent ≤ 0 + _
      rw [Nat.zero_add]
      exact card_moleculeComponent_le_of_atomFree R.data R.wf atomFree
  | R, [B], valid, image, shapes => by
      rw [build_singleton] at shapes ⊢
      exact card_moleculeComponent_le R.data R.wf shapes
  | R, B :: B' :: rest, valid, image, shapes => by
      rw [build_cons_cons] at shapes ⊢
      obtain ⟨freeShapes, leafShape⟩ := shapes
      have ih := build_terminalCount_le twf _ (B' :: rest) valid.2.2
        (image_next twf R B (B' :: rest) valid.1 valid.2.1 image) freeShapes
      have leaf := card_moleculeComponent_le _
        (generalCutOutputData_wellFormed R.data R.wf
          (peelNode twf R B (∅ ∪ atomsOf (B' :: rest)) valid.1 valid.2.1
            (image_head image)).selection false) leafShape
      rw [emptyEndCount_fixedOutput] at leaf
      have empties := emptyEndCount_freeOutput R.data R.wf
        (peelNode twf R B (∅ ∪ atomsOf (B' :: rest)) valid.1 valid.2.1 (image_head image)).selection
      change terminalCount _ + Fintype.card _ ≤ _
      refine le_trans (Nat.add_le_add ih leaf) ?_
      change (B' :: rest).length + GoodnessContext.emptyEndCount
          (generalCutOutputData R.data R.wf _ true).incidence + (1 + 0) ≤ _
      rw [empties]
      simp only [List.length_cons]
      omega

end Build

/-! ## The refined plan -/

private theorem not_two_of_three {M : RawIncidence} {X : M.CutComponent} (three : X.IsThree) :
    ¬ X.IsTwo := by
  rintro ⟨m, hm, mTwo⟩
  obtain ⟨n, hn, degree⟩ := three
  have same : m = n := by
    have member : m ∈ X.atoms := by rw [hm]; exact Finset.mem_singleton_self m
    rw [hn] at member
    exact Finset.mem_singleton.mp member
  subst same
  have two := mTwo.1
  omega

private theorem length_refineComponent_le {M : RawIncidence} (select : Bool) (k : ℕ)
    (X : M.CutComponent) : (refineComponent select k X).length ≤ 2 := by
  unfold refineComponent
  split_ifs <;> simp

private theorem length_refineComponent_three {M : RawIncidence} (select : Bool) (k : ℕ)
    {X : M.CutComponent} (three : X.IsThree) : (refineComponent select k X).length = 1 := by
  unfold refineComponent
  rw [ite_eq_right (not_two_of_three three), ite_eq_left three]
  rfl

/-- One block per selected (`{3}`) component and at most two per other component. -/
private theorem length_refinePlanFrom_add_le {M : RawIncidence} (select : ℕ → Bool) :
    ∀ (i : ℕ) (mol : M.CutMolecule),
      (∀ (j : ℕ) (X : M.CutComponent), mol[j]? = some X → select (i + j) = true → X.IsThree) →
      (refinePlanFrom select i mol).length +
          ∑ j ∈ Finset.range mol.length, (if select (i + j) = true then 1 else 0) ≤
        2 * mol.length
  | _, [], _ => by simp [refinePlanFrom]
  | i, X :: rest, three => by
      have head : (refineComponent (select i) i X).length +
          (if select (i + 0) = true then 1 else 0) ≤ 2 := by
        rw [Nat.add_zero]
        by_cases flag : select i = true
        · rw [ite_eq_left flag, length_refineComponent_three _ _ (three 0 X rfl (by simpa using flag))]
        · rw [ite_eq_right flag]
          exact length_refineComponent_le _ _ X
      have tail := length_refinePlanFrom_add_le select (i + 1) rest (by
        intro j Y hY flagged
        refine three (j + 1) Y (by simpa using hY) ?_
        rw [show i + (j + 1) = i + 1 + j by omega]
        exact flagged)
      have shift : ∑ j ∈ Finset.range rest.length, (if select (i + (j + 1)) = true then 1 else 0) =
          ∑ j ∈ Finset.range rest.length, (if select (i + 1 + j) = true then 1 else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show i + (j + 1) = i + 1 + j by omega]
      simp only [refinePlanFrom, List.length_append, List.length_cons]
      rw [Finset.sum_range_succ', shift]
      omega

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **The refined plan of a word leaf has at most `normalThreeCount + 2 · #¬N{3}`
blocks.** -/
theorem length_refinePlan_le (output : Output constants input) (leaf : Leaf output.word) :
    (refinePlan (normalThreeSelect output leaf) (outputMolecule output.word leaf)).length ≤
      normalThreeCount output leaf + 2 * notNormalThreeCount output leaf := by
  have bound := length_refinePlanFrom_add_le (normalThreeSelect output leaf) 0
    (outputMolecule output.word leaf) (by
      intro j X hX flagged
      rw [Nat.zero_add] at flagged
      obtain ⟨Y, hY, three, _⟩ := (normalThreeSelect_iff output leaf j).mp flagged
      rw [hX, Option.some.injEq] at hY
      subst hY
      exact three)
  have total := normalThreeCount_add_notNormalThreeCount output leaf
  have count : ∑ j ∈ Finset.range (outputMolecule output.word leaf).length,
      (if normalThreeSelect output leaf (0 + j) = true then 1 else 0) =
        normalThreeCount output leaf := by
    unfold normalThreeCount
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.zero_add]
  rw [count] at bound
  change (refinePlanFrom (normalThreeSelect output leaf) 0 (outputMolecule output.word leaf)).length
    ≤ _
  omega

/-! ## The word -/

/-- **At most `2 · #¬N{3} + #ee` terminals of a word leaf's refined co-spine
are unselected**, where `#ee` is the leaf target's empty-end count of
`badCount`. -/
theorem card_unselectedTerminals_le (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) :
    ((Finset.univ : Finset (TerminalComponent (wordSpine output leaf no33B).1)) \
        selectedTerminalComponents (wordSpine output leaf no33B).2).card ≤
      2 * notNormalThreeCount output leaf +
        GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence := by
  let twf := (output.word.trace leaf.1).target_wellFormed
  let full := targetFull output leaf
  have regular := (output.word.target leaf.1).incidence.isRegular_of_isFull full
  have chrono := chronoValid_refinePlan_run twf.linePathWellFormed twf.parentAcyclic regular
    (normalThreeSelect output leaf) leaf.2 Set.univ (output.legal leaf)
    (Blocks.output_shapes output leaf (no33B leaf))
  have shapes := build_allLeafShapes twf full (FreeRemainder.root _ twf full)
    (refinePlan (normalThreeSelect output leaf) (outputMolecule output.word leaf)).reverse
    (revValid_reverse_of_chronoValid ∅ _ chrono.1) (image_root twf full chrono.2)
    (seesFaithful_root twf full) (portsComplete_root twf full)
    (fun B member isolated => isolatedWitness_of_mem_refinePlan _ _ B
      (List.mem_reverse.mp member) isolated)
  have terminals := build_terminalCount_le twf (FreeRemainder.root _ twf full)
    (refinePlan (normalThreeSelect output leaf) (outputMolecule output.word leaf)).reverse
    (revValid_reverse_of_chronoValid ∅ _ chrono.1) (image_root twf full chrono.2) shapes
  rw [List.length_reverse] at terminals
  have plan := length_refinePlan_le output leaf
  have selected := card_selectedTerminalComponents_wordSpine output leaf no33B
  have partition := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (selectedTerminalComponents (wordSpine output leaf no33B).2))
  rw [Finset.card_univ, card_terminalComponent] at partition
  change terminalCount (wordSpine output leaf no33B).1 ≤ _ at terminals
  change _ ≤ _ + GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence at terminals
  omega

end

end Boltzmann.Molecule.MixedFixedRootComposition.Reorder.Word
