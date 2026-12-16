module

public import Boltzmann.Estimates.Prop97C12RecLargeChoiceTwoComponent
public import Boltzmann.Estimates.Prop97C12CurrentChoiceTwoGoodnessCounts
public import Mathlib.Data.List.OfFn

/-!
# Choice 2 on several layer components: certified chains and the tree (cc, P12.11)

Locked arXiv:2408.07818v3, proof of Proposition 12.5, Choice 2 (printed
pp. 133-134): "By applying the above process to each component `Q'` of `Q`,
we obtain `#good ≥ Y` [...] and `#{4} ≤ X`", together with the splitting of
Proposition 12.2(4) into two sub-cases for every cyclic cluster.

* `Chain`: consecutive original runs from a state `S` to a state `T`, with
  a family of blocks certified by a near/far pair of edges.
* `Chain.append`, `Chain.empty`; `Setup.exists_chain`: one component.
* `exists_multi_chain`: several components cut one after the other; each is
  untouched when its turn comes (`fresh_compl`), so the component runs chain.
* `Chain.tree`: a complete chain (from all atoms to none) is a legal
  operation tree with `2 ^ |Q|` sub-cases, along each of whose branches the
  final molecule is the recorded pieces and at least `|Q|` of them are good,
  by NATIVE's current Definition 9.4 reader
  `prop97_current_choice_two_cluster_good_tree`.

Nonclaims: no word, leaf, inherited gain, count of Four beyond the chain sum,
or payment statement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Combinatorics

noncomputable section

namespace C12ChoiceTwo

/-- A chain of original runs from `S` to `T` with near/far certified blocks. -/
structure Chain (data : MoleculeData) {d : ℕ} (epsilon : ℝ)
    (support : Set (Definition94Variables d data.incidence)) (S T : Finset data.incidence.Atom) where
  blocks : List data.incidence.proposition1217Run
  states : ℕ → Finset data.incidence.Atom
  states_zero : states 0 = S
  states_length : states blocks.length = T
  start : ∀ i : Fin blocks.length, (blocks.get i).start = states i.1
  finish : ∀ i : Fin blocks.length, (blocks.get i).remaining = states (i.1 + 1)
  shapes : ∀ R ∈ blocks, ∀ entry ∈ R.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
    data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsFour entry.1 entry.2 ∨
      data.incidence.PieceIsThirtyThreeA entry.1 entry.2
  Q : Type
  [fintype : Fintype Q]
  [decEq : DecidableEq Q]
  index : Q ↪ Fin blocks.length
  pairs : Q → data.incidence.Edge × data.incidence.Edge
  good : ∀ q (links : InitialLinkData data.incidence) (layers : LayerData data.incidence) (j : Fin 2),
    1 ≤ (GoodnessContext.mk epsilon (support ∩ nearFarCases d data.incidence epsilon
      (pairs q).1 (pairs q).2 j) links layers).goodCount
        (data.incidence.section14RecordedPieces (blocks.get (index q)).steps)

attribute [instance] Chain.fintype Chain.decEq

namespace Chain

variable {data : MoleculeData} {d : ℕ} {epsilon : ℝ} {support : Set (Definition94Variables d data.incidence)}

/-- The number of Four pieces of a chain. -/
def fourTotal {S T : Finset data.incidence.Atom} (C : Chain data epsilon support S T) : ℕ :=
  (C.blocks.map fun R => R.fourCount).sum

/-- The empty chain. -/
def empty (S : Finset data.incidence.Atom) : Chain data epsilon support S S where
  blocks := []
  states _ := S
  states_zero := rfl
  states_length := rfl
  start i := i.elim0
  finish i := i.elim0
  shapes _ member := absurd member List.not_mem_nil
  Q := Empty
  index := ⟨fun q => q.elim, fun q => q.elim⟩
  pairs q := q.elim
  good q := q.elim

theorem fourTotal_empty (S : Finset data.incidence.Atom) :
    (empty (data := data) (epsilon := epsilon) (support := support) S).fourTotal = 0 := rfl

/-- A chain with an equal target. -/
def castTarget {S T T' : Finset data.incidence.Atom} (C : Chain data epsilon support S T)
    (h : T = T') : Chain data epsilon support S T' where
  blocks := C.blocks
  states := C.states
  states_zero := C.states_zero
  states_length := C.states_length.trans h
  start := C.start
  finish := C.finish
  shapes := C.shapes
  Q := C.Q
  index := C.index
  pairs := C.pairs
  good := C.good

/-- A chain with an equal source. -/
def castSource {S S' T : Finset data.incidence.Atom} (C : Chain data epsilon support S T)
    (h : S = S') : Chain data epsilon support S' T where
  blocks := C.blocks
  states := C.states
  states_zero := C.states_zero.trans h
  states_length := C.states_length
  start := C.start
  finish := C.finish
  shapes := C.shapes
  Q := C.Q
  index := C.index
  pairs := C.pairs
  good := C.good

/-- Two chains concatenate. -/
def append {S T U : Finset data.incidence.Atom} (C₁ : Chain data epsilon support S T)
    (C₂ : Chain data epsilon support T U) : Chain data epsilon support S U where
  blocks := C₁.blocks ++ C₂.blocks
  states i := if i < C₁.blocks.length then C₁.states i else C₂.states (i - C₁.blocks.length)
  states_zero := by
    by_cases pos : 0 < C₁.blocks.length
    · simp only [ite_eq_left pos]; exact C₁.states_zero
    · have zero : C₁.blocks.length = 0 := by omega
      simp only [ite_eq_right pos, Nat.zero_sub]
      rw [C₂.states_zero, ← C₁.states_length, zero, C₁.states_zero]
  states_length := by
    simp only [List.length_append]
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
    exact C₂.states_length
  start i := by
    have bound : i.1 < C₁.blocks.length + C₂.blocks.length := by
      simpa only [List.length_append] using i.2
    change ((C₁.blocks ++ C₂.blocks)[i.1]'i.2).start = _
    by_cases left : i.1 < C₁.blocks.length
    · have value : (C₁.blocks[i.1]'left).start = C₁.states i.1 := C₁.start ⟨i.1, left⟩
      simp only [List.getElem_append_left left, ite_eq_left left]
      exact value
    · have right : i.1 - C₁.blocks.length < C₂.blocks.length := by omega
      have value : (C₂.blocks[i.1 - C₁.blocks.length]'right).start =
          C₂.states (i.1 - C₁.blocks.length) := C₂.start ⟨i.1 - C₁.blocks.length, right⟩
      simp only [List.getElem_append_right (Nat.le_of_not_lt left), ite_eq_right left]
      exact value
  finish i := by
    have bound : i.1 < C₁.blocks.length + C₂.blocks.length := by
      simpa only [List.length_append] using i.2
    change ((C₁.blocks ++ C₂.blocks)[i.1]'i.2).remaining = _
    by_cases left : i.1 < C₁.blocks.length
    · have value : (C₁.blocks[i.1]'left).remaining = C₁.states (i.1 + 1) := C₁.finish ⟨i.1, left⟩
      simp only [List.getElem_append_left left]
      rw [value]
      by_cases next : i.1 + 1 < C₁.blocks.length
      · simp only [ite_eq_left next]
      · have edge : i.1 + 1 = C₁.blocks.length := by omega
        rw [ite_eq_right next, edge, Nat.sub_self, C₁.states_length, C₂.states_zero]
    · have right : i.1 - C₁.blocks.length < C₂.blocks.length := by omega
      have value : (C₂.blocks[i.1 - C₁.blocks.length]'right).remaining =
          C₂.states (i.1 - C₁.blocks.length + 1) := C₂.finish ⟨i.1 - C₁.blocks.length, right⟩
      have next : ¬ i.1 + 1 < C₁.blocks.length := by omega
      simp only [List.getElem_append_right (Nat.le_of_not_lt left), ite_eq_right next]
      rw [value]
      congr 1
      omega
  shapes R member := by
    rcases List.mem_append.mp member with left | right
    · exact C₁.shapes R left
    · exact C₂.shapes R right
  Q := C₁.Q ⊕ C₂.Q
  index := {
    toFun := Sum.elim
      (fun q => ⟨(C₁.index q).1, by rw [List.length_append]; have := (C₁.index q).2; omega⟩)
      (fun q => ⟨C₁.blocks.length + (C₂.index q).1, by
        rw [List.length_append]; have := (C₂.index q).2; omega⟩)
    inj' := by
      intro x y same
      have values := congrArg Fin.val same
      rcases x with x | x <;> rcases y with y | y
      · simp only [Sum.elim_inl] at values
        exact congrArg Sum.inl (C₁.index.injective (Fin.ext values))
      · simp only [Sum.elim_inl, Sum.elim_inr] at values
        have := (C₁.index x).2
        omega
      · simp only [Sum.elim_inl, Sum.elim_inr] at values
        have := (C₁.index y).2
        omega
      · simp only [Sum.elim_inr] at values
        exact congrArg Sum.inr (C₂.index.injective (Fin.ext (by omega))) }
  pairs := Sum.elim C₁.pairs C₂.pairs
  good q := by
    rcases q with q | q
    · intro links layers j
      change 1 ≤ (GoodnessContext.mk epsilon (support ∩ nearFarCases d data.incidence epsilon
        (C₁.pairs q).1 (C₁.pairs q).2 j) links layers).goodCount (data.incidence.section14RecordedPieces
          ((C₁.blocks ++ C₂.blocks)[(C₁.index q).1]'(by
            rw [List.length_append]; have := (C₁.index q).2; omega)).steps)
      simp only [List.getElem_append_left (C₁.index q).2]
      exact C₁.good q links layers j
    · intro links layers j
      change 1 ≤ (GoodnessContext.mk epsilon (support ∩ nearFarCases d data.incidence epsilon
        (C₂.pairs q).1 (C₂.pairs q).2 j) links layers).goodCount (data.incidence.section14RecordedPieces
          ((C₁.blocks ++ C₂.blocks)[C₁.blocks.length + (C₂.index q).1]'(by
            rw [List.length_append]; have := (C₂.index q).2; omega)).steps)
      simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact C₂.good q links layers j

theorem fourTotal_append {S T U : Finset data.incidence.Atom} (C₁ : Chain data epsilon support S T)
    (C₂ : Chain data epsilon support T U) :
    (C₁.append C₂).fourTotal = C₁.fourTotal + C₂.fourTotal := by
  simp only [fourTotal, append, List.map_append, List.sum_append]

theorem card_append {S T U : Finset data.incidence.Atom} (C₁ : Chain data epsilon support S T)
    (C₂ : Chain data epsilon support T U) :
    Fintype.card (C₁.append C₂).Q = Fintype.card C₁.Q + Fintype.card C₂.Q := by
  change Fintype.card (C₁.Q ⊕ C₂.Q) = _
  exact Fintype.card_sum

/-- **The Choice 2 tree.**  A complete chain is a legal operation tree with
`2 ^ |Q|` sub-cases; along each branch the final molecule is the recorded
pieces of the concatenated run, of which at least `|Q|` are good. -/
theorem tree (C : Chain data epsilon support Finset.univ ∅)
    (nonempty : (Finset.univ : Finset data.incidence.Atom).Nonempty)
    (links : InitialLinkData data.incidence) (layers : LayerData data.incidence) :
    ∃ R : data.incidence.proposition1217Run,
      R.start = Finset.univ ∧ R.remaining = ∅ ∧ R.steps = (C.blocks.map fun B => B.steps).flatten ∧
      R.fourCount = C.fourTotal ∧
      ∃ tree : OperationTree data.incidence (Definition94Variables d data.incidence),
        tree.subCases = 2 ^ Fintype.card C.Q ∧
        ∀ branch : OperationTree.Branch tree,
          branch.Legal (baseState data.incidence support) ∧
          (branch.run (baseState data.incidence support)).molecule =
            data.incidence.section14RecordedPieces R.steps ∧
          Fintype.card C.Q ≤ (GoodnessContext.mk epsilon
            (branch.run (baseState data.incidence support)).restriction links layers).goodCount
              (branch.run (baseState data.incidence support)).molecule := by
  let blocks : Fin C.blocks.length → data.incidence.proposition1217Run := fun i => C.blocks.get i
  obtain ⟨R, rStart, rEnd, rSteps⟩ := data.incidence.section14_concat_rank_blocks C.blocks.length
    C.states blocks C.start C.finish
  have flat : (List.ofFn fun i => (blocks i).steps).flatten = (C.blocks.map fun B => B.steps).flatten := by
    congr 1
    exact List.ofFn_getElem_eq_map C.blocks (fun B => B.steps)
  have start : R.start = Finset.univ := rStart.trans C.states_zero
  have finish : R.remaining = ∅ := rEnd.trans C.states_length
  refine ⟨R, start, finish, rSteps.trans flat, ?_, ?_⟩
  · unfold proposition1217Run.fourCount fourTotal
    rw [rSteps, flat, List.countP_flatten, List.map_map]
    rfl
  · exact data.incidence.prop97_current_choice_two_cluster_good_tree R start finish nonempty blocks rSteps C.index
      C.pairs epsilon support links layers (fun q j => C.good q links layers j)

end Chain

namespace Setup

variable {data : MoleculeData} (X : Setup data)

/-- The cluster of the line of a port of an atom of the component is a cluster
of the component. -/
theorem portLine_mem {a : data.incidence.Atom} (aIn : a ∈ X.atoms)
    (h : data.layers.atomLayer a = X.layer) {p : data.incidence.Port}
    (pa : data.incidence.portAtom p = a) :
    data.exactLayerClusterOfLine X.layer (X.portLine h p pa) ∈ X.D.clusters := by
  have aOn : data.incidence.AtomOnLine a (X.portLine h p pa).1 := ⟨p, pa, rfl⟩
  cases kind : data.incidence.atomKind a with
  | C =>
      rw [X.portLine_cluster_C h kind pa]
      exact X.ownerOf_mem aIn h
  | O =>
      obtain ⟨oneMem, twoMem⟩ := X.sides_mem aIn h kind
      rcases cluster_of_line_at_O data X.wf X.layer ⟨⟨a, kind⟩, h⟩ _ aOn with side | side
      · rw [side]; exact oneMem
      · rw [side]; exact twoMem

/-- **Freshness after other components.**  Removing layer atoms outside the
component leaves every segment of the component intact. -/
theorem fresh_compl (E : Finset data.incidence.Atom)
    (separated : ∀ x ∈ E, data.layers.atomLayer x = X.layer ∧ x ∉ X.atoms) :
    X.Fresh (Finset.univ \ E) := by
  intro a aIn p pa x onSegment
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun xE => ?_⟩
  obtain ⟨xLayer, notIn⟩ := separated x xE
  obtain ⟨h, _⟩ := X.mem_atoms.mp aIn
  obtain ⟨q, qx, same⟩ := (data.incidence.mem_segmentAtoms _ x).mp onSegment
  have on : data.incidence.AtomOnLine x (X.portLine h p pa).1 :=
    ⟨q, qx, (data.incidence.lineOfEdge_eq_of_sameMaximalOvSegment same).symm⟩
  exact notIn (X.line_atoms _ (X.portLine_mem aIn h pa) xLayer on).1

/-- **One component as a chain**, from a state where it is untouched. -/
theorem exists_chain (full : data.IsFull) (regular : data.incidence.IsRegular)
    (noTwo : data.incidence.NoTwoOvSegments) {S : Finset data.incidence.Atom}
    (fresh : X.Fresh S) (inside : X.atoms ⊆ S)
    {d : ℕ} (epsilon : ℝ) (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (support : Set (Definition94Variables d data.incidence))
    (contacts : ∀ state ∈ support, ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    ∃ C : Chain data epsilon support S (S \ X.atoms),
      C.fourTotal ≤ 1 ∧ Fintype.card C.Q = Fintype.card X.Cyclic := by
  obtain ⟨blocks, chained, four, shapes, first, second, _, _, good⟩ :=
    X.component_run full regular noTwo fresh inside epsilon presentations support contacts
  have lengthEq : (List.ofFn blocks).length = X.size := List.length_ofFn
  have getEq (i : Fin (List.ofFn blocks).length) :
      (List.ofFn blocks).get i = blocks (Fin.cast lengthEq i) := by
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    rfl
  let C : Chain data epsilon support S (S \ X.atoms) := {
    blocks := List.ofFn blocks
    states := X.state S
    states_zero := X.state_zero S
    states_length := by rw [lengthEq]; exact X.state_final S
    start := fun i => by rw [getEq]; exact (chained _).1
    finish := fun i => by rw [getEq]; exact (chained _).2
    shapes := fun R member => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
      exact shapes i
    Q := X.Cyclic
    index := X.cyclicIndex.trans (Fin.castOrderIso lengthEq.symm).toEquiv.toEmbedding
    pairs := fun q => (data.incidence.portEdge (first q).port, data.incidence.portEdge (second q).port)
    good := fun q links layers j => by
      have get : (List.ofFn blocks).get
          ((X.cyclicIndex.trans (Fin.castOrderIso lengthEq.symm).toEquiv.toEmbedding) q) =
          blocks (X.cyclicIndex q) := by
        rw [getEq]
        congr 1
      rw [get]
      exact good q links layers j }
  refine ⟨C, ?_, rfl⟩
  have sum : C.fourTotal = ∑ i, (blocks i).fourCount := by
    change ((List.ofFn blocks).map fun R => R.fourCount).sum = _
    rw [List.map_ofFn, List.sum_ofFn]
    rfl
  rw [sum]
  exact four

end Setup

/-- The atoms of a list of components. -/
def unionAtoms {data : MoleculeData} (Xs : List (Setup data)) : Finset data.incidence.Atom :=
  (Xs.map Setup.atoms).foldr (· ∪ ·) ∅

/-- **Several components**, cut one after the other from the atoms left after
removing `E`. -/
theorem exists_multi_chain {data : MoleculeData} (full : data.IsFull)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    {d : ℕ} (epsilon : ℝ) (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (support : Set (Definition94Variables d data.incidence))
    (contacts : ∀ state ∈ support, ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    ∀ (Xs : List (Setup data)) (E : Finset data.incidence.Atom),
      (∀ X ∈ Xs, ∀ x ∈ E, data.layers.atomLayer x = X.layer ∧ x ∉ X.atoms) →
      Xs.Pairwise (fun X Y => ∀ x ∈ X.atoms, data.layers.atomLayer x = Y.layer ∧ x ∉ Y.atoms) →
      ∃ C : Chain data epsilon support (Finset.univ \ E) (Finset.univ \ (E ∪ unionAtoms Xs)),
        C.fourTotal ≤ Xs.length ∧ Fintype.card C.Q = (Xs.map fun X => Fintype.card X.Cyclic).sum := by
  intro Xs
  induction Xs with
  | nil =>
      intro E _ _
      have target : Finset.univ \ E = Finset.univ \ (E ∪ unionAtoms ([] : List (Setup data))) := by
        simp [unionAtoms]
      exact ⟨(Chain.empty (Finset.univ \ E)).castTarget target, by
        simp [Chain.fourTotal, Chain.castTarget, Chain.empty], by
        simp [Chain.castTarget, Chain.empty]⟩
  | cons X rest ih =>
      intro E separatedE pairwise
      obtain ⟨headSeparated, restPairwise⟩ := List.pairwise_cons.mp pairwise
      have xSeparated := separatedE X List.mem_cons_self
      have inside : X.atoms ⊆ Finset.univ \ E := by
        intro x xIn
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun xE => ?_⟩
        exact (xSeparated x xE).2 xIn
      obtain ⟨C₁, four₁, card₁⟩ := X.exists_chain full regular noTwo (X.fresh_compl E xSeparated)
        inside epsilon presentations support contacts
      have restSeparated : ∀ Y ∈ rest, ∀ x ∈ E ∪ X.atoms,
          data.layers.atomLayer x = Y.layer ∧ x ∉ Y.atoms := by
        intro Y yMem x xMem
        rcases Finset.mem_union.mp xMem with xE | xX
        · exact separatedE Y (List.mem_cons_of_mem _ yMem) x xE
        · exact headSeparated Y yMem x xX
      obtain ⟨C₂, four₂, card₂⟩ := ih (E ∪ X.atoms) restSeparated restPairwise
      have middle : (Finset.univ \ E) \ X.atoms = Finset.univ \ (E ∪ X.atoms) := by
        ext a
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or]
      have last : Finset.univ \ (E ∪ X.atoms ∪ unionAtoms rest) =
          Finset.univ \ (E ∪ unionAtoms (X :: rest)) := by
        simp only [unionAtoms, List.map_cons, List.foldr_cons, Finset.union_assoc]
      refine ⟨(C₁.castTarget middle).append (C₂.castTarget last), ?_, ?_⟩
      · rw [Chain.fourTotal_append]
        change C₁.fourTotal + C₂.fourTotal ≤ (X :: rest).length
        rw [List.length_cons]
        omega
      · rw [Chain.card_append]
        change Fintype.card C₁.Q + Fintype.card C₂.Q = _
        rw [card₁, card₂, List.map_cons, List.sum_cons]

end C12ChoiceTwo

end

end Boltzmann.HardSphere.Proposition97Qualified
