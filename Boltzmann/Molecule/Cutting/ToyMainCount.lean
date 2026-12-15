module

public import Boltzmann.Molecule.Cutting.ToyMainInvariant
public import Boltzmann.Molecule.Cutting.ToyUpCount

/-!
# Actual ordered output counts of the main toy algorithms

Locked source: arXiv:2408.07818v3, printed pages 102--113, equations
(11.3) and (11.7). The existing refinements are expanded into their actual
successive surviving carriers. Counts use the existing `toyUpCount`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- Record each refined piece in its actual pre-cut carrier. The focus and
anchor are retained as bookkeeping; only the remaining carrier is cut. -/
def toyRefinementEntries {M : RawIncidence} (st : UpState M) :
    List (Finset M.Atom) → List (UpState M × Finset M.Atom)
  | [] => []
  | A :: rest => (st, A) :: toyRefinementEntries
      { st with remaining := st.remaining \ A } rest

/-- The actual ordered refined outputs of one main operation. -/
def ToyMainAction.entries {M : RawIncidence} (op : ToyMainAction M)
    (st : UpState M) : List (UpState M × Finset M.Atom) :=
  toyRefinementEntries st op.refinement

/-- Concatenate the ordered refinements in the actual main execution order. -/
def toyMainEntries {M : RawIncidence}
    (steps : List (ToyMainState M × ToyMainAction M)) :
    List (UpState M × Finset M.Atom) :=
  steps.flatMap fun entry => entry.2.entries entry.1.up

/-- Existing piece counts add over concatenated actual output lists. -/
theorem toyUpCount_append (M : RawIncidence)
    (P : Finset M.Atom → Finset M.Atom → Prop)
    (xs ys : List (UpState M × Finset M.Atom)) :
    M.toyUpCount P (xs ++ ys) = M.toyUpCount P xs + M.toyUpCount P ys := by
  simp [toyUpCount]

/-- Singleton pieces cannot have the existing two-atom `{33}` shape. -/
theorem toy_singleton_not_thirtyThree (M : RawIncidence)
    (S : Finset M.Atom) (n : M.Atom) : ¬ M.PieceIsThirtyThree S {n} := by
  intro h
  have := M.card_eq_two_of_pieceIsThirtyThree h
  simp at this

/-- The existing degree-three and degree-four singleton shapes are disjoint. -/
theorem toy_three_not_four (M : RawIncidence) {S A : Finset M.Atom}
    (h : M.PieceIsThree S A) : ¬ M.PieceIsFour S A := by
  obtain ⟨n, rfl, hn⟩ := h
  rintro ⟨m, heq, hm⟩
  have : n = m := Finset.singleton_injective heq
  subst m
  omega

/-- A `{33}` piece is neither a singleton `{3}` nor a singleton `{4}`. -/
theorem toy_thirtyThree_not_singleton_shapes (M : RawIncidence)
    {S A : Finset M.Atom} (h : M.PieceIsThirtyThree S A) :
    ¬ M.PieceIsThree S A ∧ ¬ M.PieceIsFour S A := by
  have hc := M.card_eq_two_of_pieceIsThirtyThree h
  constructor
  · intro h3
    have := M.card_eq_one_of_pieceIsThree h3
    omega
  · intro h4
    have := M.card_eq_one_of_pieceIsFour h4
    omega

/-- Every legal lower normalization macro contributes one actual `{33}`
and no actual `{4}`, including its specified ordered triple refinement. -/
theorem ToyGreedyAction.Legal.refinement_counts {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {st : UpState M} {D : Finset M.Atom} {op : ToyGreedyAction M}
    (h : op.Legal st.remaining D) :
    M.toyUpCount M.PieceIsThirtyThree ((ToyMainAction.lowerGreedy op).entries st) = 1 ∧
    M.toyUpCount M.PieceIsFour ((ToyMainAction.lowerGreedy op).entries st) = 0 := by
  cases op with
  | pair r s =>
      have h33 := M.toy_greedyPair_shape hpath hacyclic hC h
      have h4 := (M.toy_thirtyThree_not_singleton_shapes h33).2
      simp [ToyMainAction.entries, ToyMainAction.refinement, ToyGreedyAction.refinement,
        toyRefinementEntries, toyUpCount, h33, h4]
  | triple r s t =>
      obtain ⟨h3, h33⟩ := M.toy_greedyTriple_refinement_shape hpath hacyclic hC h104 h
      have h4r := M.toy_three_not_four h3
      have h4st := (M.toy_thirtyThree_not_singleton_shapes h33).2
      have h33r := M.toy_singleton_not_thirtyThree st.remaining r
      simp [ToyMainAction.entries, ToyMainAction.refinement, ToyGreedyAction.refinement,
        toyRefinementEntries, toyUpCount, Finset.sdiff_singleton_eq_erase,
        h33r, h33, h4r, h4st]

/-- The split upper/lower pair produces two actual `{3}` pieces. Removing
its lower degree-three atom first lowers the upper degree from four to three. -/
theorem toy_upperSplitPair_shapes (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {S : Finset M.Atom} {n m : M.Atom}
    (hn : n ∈ S) (hm : m ∈ S) (hne : n ≠ m)
    (hadj : M.BondAdjacent n m) (hn4 : M.degreeIn S n = 4)
    (hm3 : M.degreeIn S m = 3) :
    M.PieceIsThree S {m} ∧ M.PieceIsThree (S.erase m) {n} := by
  refine ⟨M.pieceIsThree_of_degreeIn_eq_three hpath (M.isRegular_of_isCMolecule hC) hm3,
    M.pieceIsThree_of_degreeIn_eq_three hpath (M.isRegular_of_isCMolecule hC) ?_⟩
  have := M.toy_adjacent_degree_erase hpath hacyclic hC h104 hm hn hne hadj.symm
  omega

/-- The actual two singleton outputs of a split pair contribute two `{3}`,
zero `{33}`, and zero `{4}`. -/
theorem toy_upperSplitPair_counts (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {st : UpState M} {n m : M.Atom}
    (hn : n ∈ st.remaining) (hm : m ∈ st.remaining) (hne : n ≠ m)
    (hadj : M.BondAdjacent n m) (hn4 : M.degreeIn st.remaining n = 4)
    (hm3 : M.degreeIn st.remaining m = 3) :
    M.toyUpCount M.PieceIsThree ((ToyMainAction.upperSplitPair n m).entries st) = 2 ∧
    M.toyUpCount M.PieceIsThirtyThree ((ToyMainAction.upperSplitPair n m).entries st) = 0 ∧
    M.toyUpCount M.PieceIsFour ((ToyMainAction.upperSplitPair n m).entries st) = 0 := by
  obtain ⟨hm3, hn3⟩ := M.toy_upperSplitPair_shapes hpath hacyclic hC h104
    hn hm hne hadj hn4 hm3
  have hm4 := M.toy_three_not_four hm3
  have hn4 := M.toy_three_not_four hn3
  simp [ToyMainAction.entries, ToyMainAction.refinement, toyRefinementEntries,
    toyUpCount, Finset.sdiff_singleton_eq_erase, hm3, hn3, hm4, hn4,
    toy_singleton_not_thirtyThree]

/-- A degree-three upper/lower cross pair contributes one actual `{33}`
and no `{4}`. -/
theorem toy_upperPair_counts (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) {st : UpState M} {n m : M.Atom}
    (hn : n ∈ st.remaining) (hm : m ∈ st.remaining) (hne : n ≠ m)
    (hadj : M.BondAdjacent n m) (hn3 : M.degreeIn st.remaining n = 3)
    (hm3 : M.degreeIn st.remaining m = 3) :
    M.toyUpCount M.PieceIsThirtyThree ((ToyMainAction.upperPair n m).entries st) = 1 ∧
    M.toyUpCount M.PieceIsFour ((ToyMainAction.upperPair n m).entries st) = 0 := by
  have h33 := M.toy_pieceIsThirtyThree_of_adjacent hpath hacyclic hC hn hm hne hadj hn3 hm3
  have h4 := (M.toy_thirtyThree_not_singleton_shapes h33).2
  simp [ToyMainAction.entries, ToyMainAction.refinement, toyRefinementEntries,
    toyUpCount, h33, h4]

/-- A final lower degree-three singleton contributes no `{33}` or `{4}`. -/
theorem toy_lowerSingle_counts (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {st : UpState M} {n : M.Atom} (hn3 : M.degreeIn st.remaining n = 3) :
    M.toyUpCount M.PieceIsThirtyThree ((ToyMainAction.lowerSingle n).entries st) = 0 ∧
    M.toyUpCount M.PieceIsFour ((ToyMainAction.lowerSingle n).entries st) = 0 := by
  have h3 := M.pieceIsThree_of_degreeIn_eq_three hpath (M.isRegular_of_isCMolecule hC) hn3
  have h4 := M.toy_three_not_four h3
  simp [ToyMainAction.entries, ToyMainAction.refinement, toyRefinementEntries,
    toyUpCount, toy_singleton_not_thirtyThree, h4]

-- `tauto` is needed in only one of the cases that `| _ =>` covers.
set_option linter.unusedTactic false in
/-- Running all internal refinements leaves exactly the macro cut carrier. -/
theorem ToyMainAction.refinement_remaining {M : RawIncidence}
    (op : ToyMainAction M) (S : Finset M.Atom) :
    op.refinement.foldl (fun T A => T \ A) S = S \ op.atoms := by
  cases op with
  | lowerGreedy op =>
      cases op <;>
        ext a <;>
        simp [ToyMainAction.refinement, ToyMainAction.atoms,
          ToyGreedyAction.refinement, ToyGreedyAction.atoms, and_assoc]
  | _ =>
      ext a
      simp [ToyMainAction.refinement, ToyMainAction.atoms]
      <;> tauto

/-- The outer transition and its ordered inner refinements have exactly the
same final surviving atoms. -/
theorem ToyMainStep.refinement_remaining {M : RawIncidence} {kind : ToyMainKind}
    {U D X : Finset M.Atom} {st st' : ToyMainState M} {op : ToyMainAction M}
    (h : M.ToyMainStep kind U D X st op st') :
    op.refinement.foldl (fun T A => T \ A) st.up.remaining = st'.up.remaining := by
  rw [op.refinement_remaining, h.remaining_eq]

/-- The main operation labels that produce one `{33}` after refinement. -/
def ToyMainAction.isPairOrGreedy {M : RawIncidence} : ToyMainAction M → Bool
  | .upperPair _ _ | .lowerGreedy _ => true
  | _ => false

/-- Only an upper singleton operation can produce an actual `{4}` output. -/
noncomputable def ToyMainAction.isFourEvent {M : RawIncidence}
    (op : ToyMainAction M) (st : UpState M) : Bool :=
  match op with
  | .upperSingle n => decide (M.PieceIsFour st.remaining {n})
  | _ => false

/-- Local count accounting is proved from the actual legal step and actual
upper pair degrees. The degree premise concerns only a surviving upper atom;
it is not a scalar output-count assumption. -/
theorem ToyMainStep.refinement_counts {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {kind : ToyMainKind} {U D X : Finset M.Atom}
    {st st' : ToyMainState M} {op : ToyMainAction M}
    (h : M.ToyMainStep kind U D X st op st') (hdis : Disjoint U D)
    (hf : st.up.focus ⊆ st.up.remaining ∩ U)
    (hupper3 : ∀ n m, op = .upperPair n m → M.degreeIn st.up.remaining n = 3) :
    M.toyUpCount M.PieceIsThirtyThree (op.entries st.up) =
      (if op.isPairOrGreedy then 1 else 0) ∧
    M.toyUpCount M.PieceIsFour (op.entries st.up) =
      (if op.isFourEvent st.up then 1 else 0) := by
  have ne {n m : M.Atom} (hn : n ∈ st.up.focus) (hm : m ∈ st.up.remaining ∩ D) :
      n ≠ m := by
    intro heq
    exact Finset.disjoint_left.mp hdis (Finset.mem_inter.mp (hf hn)).2
      (heq ▸ (Finset.mem_inter.mp hm).2)
  cases h with
  | upperPair _ hn hm hadj hm3 _ =>
      have hs := M.toy_upperPair_counts hpath hacyclic hC
        (Finset.mem_inter.mp (hf hn.1)).1 (Finset.mem_inter.mp hm).1
        (ne hn.1 hm) hadj (hupper3 _ _ rfl) hm3
      exact hs
  | upperSplitPair _ hn hm hadj hm3 hn4 =>
      have hs := M.toy_upperSplitPair_counts hpath hacyclic hC h104
        (Finset.mem_inter.mp (hf hn.1)).1 (Finset.mem_inter.mp hm).1
        (ne hn.1 hm) hadj hn4 hm3
      exact hs.2
  | greedy _ hop => exact hop.refinement_counts hpath hacyclic hC h104
  | finalLowerSingle _ _ _ _ _ hn3 => exact M.toy_lowerSingle_counts hpath hC hn3
  | upperSingle =>
      simp [ToyMainAction.entries, ToyMainAction.refinement, toyRefinementEntries,
        toyUpCount_cons, toyUpCount_nil, toy_singleton_not_thirtyThree, ToyMainAction.isPairOrGreedy,
        ToyMainAction.isFourEvent]
  | cutTwoPlus =>
      simp [ToyMainAction.entries, ToyMainAction.refinement, toyRefinementEntries,
        toyUpCount_cons, toyUpCount_nil, toy_singleton_not_thirtyThree, ToyMainAction.isPairOrGreedy,
        ToyMainAction.isFourEvent]
  | chooseI | choosePlus | choosePlusAny | resumeUpper | nextAnchor | beginFinalLower =>
      simp [ToyMainAction.entries, ToyMainAction.refinement, toyRefinementEntries,
        toyUpCount, ToyMainAction.isPairOrGreedy, ToyMainAction.isFourEvent]

/-- Equation (11.3)'s output accounting: the actual refined `{33}` count is
exactly the number of cross-pair and greedy events. The actual `{4}` count
is exactly the number of degree-four upper singleton outputs. -/
theorem ToyMainRun.refinement_counts {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {kind : ToyMainKind} {U D X : Finset M.Atom}
    {st fin : ToyMainState M}
    {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun kind U D X st steps fin) (hdis : Disjoint U D)
    (hf : st.up.focus ⊆ st.up.remaining ∩ U)
    (hupper3 : ∀ entry ∈ steps, ∀ n m, entry.2 = .upperPair n m →
      M.degreeIn entry.1.up.remaining n = 3) :
    M.toyUpCount M.PieceIsThirtyThree (toyMainEntries steps) =
      (steps.filter fun entry => entry.2.isPairOrGreedy).length ∧
    M.toyUpCount M.PieceIsFour (toyMainEntries steps) =
      (steps.filter fun entry => entry.2.isFourEvent entry.1.up).length := by
  induction run with
  | nil => simp [toyMainEntries, toyUpCount]
  | @cons st st' fin op steps hstep _ ih =>
      have hlocal := hstep.refinement_counts hpath hacyclic hC h104 hdis hf
        (fun n m heq => hupper3 (st, op) (by simp) n m heq)
      have htail := ih (hstep.focus_subset hdis hf)
        (fun entry hmem => hupper3 entry (List.mem_cons_of_mem _ hmem))
      simp only [toyMainEntries, List.flatMap_cons, toyUpCount_append]
      rw [hlocal.1, hlocal.2]
      change _ + M.toyUpCount M.PieceIsThirtyThree (toyMainEntries steps) = _ ∧
        _ + M.toyUpCount M.PieceIsFour (toyMainEntries steps) = _
      rw [htail.1, htail.2]
      cases hp : op.isPairOrGreedy <;> cases h4 : op.isFourEvent st.up <;>
        simp [hp, h4, Nat.add_comm]

/-- A singleton is an actual `{4}` precisely when its surviving degree is four. -/
theorem toy_singleton_four_iff_degree (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (S : Finset M.Atom) (n : M.Atom) :
    M.PieceIsFour S {n} ↔ M.degreeIn S n = 4 := by
  constructor
  · rintro ⟨m, heq, hm⟩
    have : n = m := Finset.singleton_injective heq
    subst m
    rwa [M.pieceDegree_eq_degreeIn hpath (M.isRegular_of_isCMolecule hC) (by simp)] at hm
  · exact M.pieceIsFour_of_degreeIn_eq_four hpath (M.isRegular_of_isCMolecule hC)

/-- The four-output accounting does not require the separate upper-pair
three-degree invariant. The two distinct atoms alone exclude a singleton. -/
theorem ToyMainStep.refinement_four_count {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {kind : ToyMainKind} {U D X : Finset M.Atom}
    {st st' : ToyMainState M} {op : ToyMainAction M}
    (h : M.ToyMainStep kind U D X st op st') (hdis : Disjoint U D)
    (hf : st.up.focus ⊆ st.up.remaining ∩ U) :
    M.toyUpCount M.PieceIsFour (op.entries st.up) =
      (if op.isFourEvent st.up then 1 else 0) := by
  by_cases hp : ∃ n m, op = .upperPair n m
  · obtain ⟨n, m, rfl⟩ := hp
    cases h with
    | upperPair _ hn hm _ _ _ =>
        have hne : n ≠ m := by
          intro heq
          exact Finset.disjoint_left.mp hdis (Finset.mem_inter.mp (hf hn.1)).2
            (heq ▸ (Finset.mem_inter.mp hm).2)
        have h4 : ¬ M.PieceIsFour st.up.remaining {n, m} := by
          intro h4
          have hc := M.card_eq_one_of_pieceIsFour h4
          rw [Finset.card_pair hne] at hc
          omega
        simp [ToyMainAction.entries, ToyMainAction.refinement, toyRefinementEntries,
          toyUpCount, h4, ToyMainAction.isFourEvent]
  · exact (h.refinement_counts hpath hacyclic hC h104 hdis hf
      (fun n m heq => False.elim (hp ⟨n, m, heq⟩))).2

/-- The actual `{4}` output count equals the number of actual upper singleton
cuts made at degree four. This equality needs no upper-pair degree assumption. -/
theorem ToyMainRun.refinement_four_count {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {kind : ToyMainKind} {U D X : Finset M.Atom}
    {st fin : ToyMainState M}
    {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun kind U D X st steps fin) (hdis : Disjoint U D)
    (hf : st.up.focus ⊆ st.up.remaining ∩ U) :
    M.toyUpCount M.PieceIsFour (toyMainEntries steps) =
      (steps.filter fun entry => entry.2.isFourEvent entry.1.up).length := by
  induction run with
  | nil => simp [toyMainEntries, toyUpCount]
  | @cons st st' fin op steps hstep _ ih =>
      have hlocal := hstep.refinement_four_count hpath hacyclic hC h104 hdis hf
      have htail := ih (hstep.focus_subset hdis hf)
      simp only [toyMainEntries, List.flatMap_cons, toyUpCount_append]
      rw [hlocal]
      change _ + M.toyUpCount M.PieceIsFour (toyMainEntries steps) = _
      rw [htail]
      cases h4 : op.isFourEvent st.up <;> simp [h4, Nat.add_comm]

end Boltzmann.Molecule.RawIncidence
