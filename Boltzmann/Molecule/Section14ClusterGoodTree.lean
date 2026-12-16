module

public import Boltzmann.Molecule.Section14GoodCountConcatenation
public import Boltzmann.Molecule.Section14RecordedOperation
public import Boltzmann.Molecule.Cutting.Prop123Tree
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Joint cyclic-cluster splitting gives the sum of original good gains

Use the published nested near/far operation tree. Each branch restricts
the original support to one subcase for each cyclic cluster. The proved
support monotonicity and chronological concatenation retain one good
position per distinct cluster rank in the same final component list.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
open Classical
noncomputable section

/-- Distinct original cluster blocks contribute their full good count on one common support. -/
theorem section14_goodCount_indexed {M : RawIncidence} {d n : ℕ} (ctx : GoodnessContext d M)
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
  have flat := section14_goodCount_flatten ctx (List.ofFn blocks)
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply] at flat
  have card : indices.card = Fintype.card Q := by
    rw [Finset.card_image_of_injective _ index.injective, Finset.card_univ]
  exact card ▸ bound.trans (full.trans flat)

/-- The actual original complete run, with one near/far certificate per
distinct block rank, is a legal operation tree with all gains added. -/
theorem section14_cluster_good_tree (M : RawIncidence)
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
      exact (good q j).trans (section14_goodCount_restrict epsilon
        (small := restricted) (large := support ∩ nearFarCases d M epsilon (pairs q).1 (pairs q).2 j)
        (fun _ member => ⟨subset member, included member⟩) links layers _)
    have count := section14_goodCount_indexed ctx (fun i => M.section14RecordedPieces (blocks i).steps) index blockGood
    have components : M.section14RecordedPieces R.steps =
        (List.ofFn fun i => M.section14RecordedPieces (blocks i).steps).flatten := by
      rw [record]
      simp only [section14RecordedPieces, List.map_flatten, List.map_ofFn]
      rfl
    rwa [components]

end
end Boltzmann.Molecule.RawIncidence
