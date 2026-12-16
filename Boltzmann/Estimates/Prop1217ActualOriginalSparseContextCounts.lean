module

public import Boltzmann.Estimates.Prop1217ActualSparseContextGoodCount
public import Boltzmann.Estimates.Prop1217ActualOriginalSparseCellGood

/-!
# Actual analytic component counts on original sparse cells

The original metadata and SAME actual prefix, cut and tally supply the
genuine support-wide component classification.  On each nonempty sparse
cell, occupied slots inject into actual good components and the Four
count is exactly the recorded one.  Hence the analytic good/Four gain
dominates the sparse gain on this same branch and actual history.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- The SAME actual component counts consume the sparse witnesses,
with native metadata produced entirely from the original readers. -/
theorem q1217_actual_original_sparse_context_counts
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    (A : Finset target.incidence.Atom) (side : Bool) {d : ℕ} (D : source.incidence.SplittingData d)
    (originalLinks : ∀ e f : source.incidence.BottomEnd,
      D.initialLink e.val f.val ↔ Sym2.mk e f ∈ source.links.linkPairFinset)
    (originalLayers : ∀ n : source.incidence.Atom, D.layer n = (source.layers.atomLayer n).val)
    (regular : target.incidence.IsRegular)
    (T : (generalCutOutputData target trace.target_wellFormed A side).incidence.proposition1217Tally) :
    let data := generalCutOutputData target trace.target_wellFormed A side
    let actual := p1218_actual_output_splittingData target trace.target_wellFormed A side
      (q1218_actual_prefix_splittingData trace D)
    (∀ sa ∈ T.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
      data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2) →
    ∀ (k : ℕ) (index : Fin (q1217ActualSparseWitnessSplitting actual T k).numCases)
      (state : Definition73AllEdgeRealAssociatedVariables d data.incidence),
      (q1217ActualSparseWitnessSplitting actual T k).Part index state →
      let code := (Fintype.equivFin (q1217ActualSparseWitnessCode T k)).symm index
      let ctx : GoodnessContext d data.incidence := ⟨D.eps,
        {z | (q1217ActualSparseWitnessSplitting actual T k).Part index z}, data.links, data.layers⟩
      ctx.OnlyGoodNormalBad (q1217TallyComponents T) ∧
        q1217SparseWitnessCount code ≤ ctx.goodCount (q1217TallyComponents T) ∧
        GoodnessContext.fourCount (q1217TallyComponents T) = T.fourCount ∧
        proposition1217Gain d (q1217SparseWitnessCount code) T.fourCount ≤
          proposition1217Gain d (ctx.goodCount (q1217TallyComponents T))
            (GoodnessContext.fourCount (q1217TallyComponents T)) := by
  intro data actual shapes k index state part code ctx
  let wf := generalCutOutputData_wellFormed target trace.target_wellFormed A side
  have nativeRegular := generalCutOutputData_isRegular target trace.target_wellFormed A regular side
  obtain ⟨epsilon, links, layers⟩ :=
    q1217_actual_original_goodness_metadata trace A side D originalLinks originalLayers
  have count := q1217_actual_sparse_count_le_context_good wf.linePathWellFormed wf.parentAcyclic
    nativeRegular actual T ctx epsilon.symm (fun p q => links _ _) layers shapes code ⟨state, part⟩
    (fun z member => q1217_actual_sparse_witness_part_admissible actual T k index z member)
  have four := q1217_actual_tally_context_four_count wf.linePathWellFormed wf.parentAcyclic nativeRegular T
  refine ⟨q1217_actual_tally_only_good_normal_bad wf.linePathWellFormed wf.parentAcyclic
    nativeRegular T ctx shapes, count, four, ?_⟩
  rw [four]
  have realCount : (q1217SparseWitnessCount code : ℝ) ≤
      (ctx.goodCount (q1217TallyComponents T) : ℝ) := by exact_mod_cast count
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left realCount
    (div_nonneg (upsilon_pos d).le (by norm_num))) _

end Boltzmann.HardSphere
