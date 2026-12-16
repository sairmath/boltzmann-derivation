module

public import Boltzmann.Estimates.Prop1217ActualSparseInitialChargeCount
public import Boltzmann.Estimates.Prop1217ActualFreeUnarySingleGainBudget

/-!
# Sparse budgets for one already selected final branch

The actual initial sparse cell supplies its large/small dichotomy. The
SAME final branch's retained good-position map pays the large branch;
its actual charge survival pays the small raw good-or-33A union. Both are
read on this final molecule and restriction, with its freshly computed
corrected bad indices and the SAME selected gain ends.

These consumers construct no refinement tree. In particular they can be
called inside the already selected completed uniform exception tree.
The actual half-band gain factor also pays the retained original unaries
on that SAME Sound output, through the existing one-factor producer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

noncomputable section

private theorem initial_old_good_le_final_corrected
    {data : MoleculeData} {d : ℕ} (gain : InitialGainSet data)
    (ctx : GoodnessContext d data.incidence) (T : data.incidence.proposition1217Tally)
    (output : OperationTree.State data.incidence (Definition94Variables d data.incidence))
    (index : ℕ → ℕ) (increasing : StrictMono index)
    (kept : ∀ j Y, (q1217TallyComponents T)[j]? = some Y →
      InitialGainGoodness.Component.IsGood gain ctx ((q1217TallyComponents T).take j) Y →
        ∃ Z, output.molecule[index j]? = some Z ∧
          InitialGainGoodness.Component.IsGood gain
            ({ ctx with restriction := output.restriction } : GoodnessContext d data.incidence)
            (output.molecule.take (index j)) Z) :
    ctx.goodCount (q1217TallyComponents T) ≤
      (q1217ActualRefinementGoodPositions gain ctx output).card := by
  classical
  have imageSubset : (ctx.goodIndices (q1217TallyComponents T)).image index ⊆
      q1217ActualRefinementGoodPositions gain ctx output := by
    intro position member
    obtain ⟨j, goodPosition, rfl⟩ := Finset.mem_image.mp member
    dsimp only [GoodnessContext.goodIndices] at goodPosition
    obtain ⟨Y, atY, oldGood⟩ := (Finset.mem_filter.mp goodPosition).2
    obtain ⟨Z, atZ, corrected⟩ := kept j Y atY
      (InitialGainGoodness.Component.good_of_old gain ctx oldGood)
    dsimp only [q1217ActualRefinementGoodPositions]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (List.getElem?_eq_some_iff.mp atZ).1, Z, atZ, corrected⟩
  have cardinal := Finset.card_le_card imageSubset
  rw [Finset.card_image_of_injective _ increasing.injective] at cardinal
  exact (ctx.goodCount_eq_card_goodIndices (q1217TallyComponents T)).trans_le cardinal

/-- Consume the actual initial sparse cell and the SAME final branch's
Sound, charge survival and retained-position callback. The large branch
is transported to final corrected good; the small branch pays its raw
union by final corrected good plus the exact NEW bad count. -/
theorem q1217_actual_same_branch_sparse_budget
    {data : MoleculeData} {d : ℕ} (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (gain : InitialGainSet data)
    (D : data.incidence.SplittingData d) (T : data.incidence.proposition1217Tally)
    (ctx : GoodnessContext d data.incidence) (epsilon : ctx.epsilon = D.eps)
    (links : ∀ p q : data.incidence.Port,
      D.initialLink (data.incidence.portEdge p) (data.incidence.portEdge q) →
        LinksEdges ctx.links (data.incidence.portEdge p) (data.incidence.portEdge q))
    (layers : ∀ n : data.incidence.Atom, D.layer n = (ctx.layers.atomLayer n).val)
    (shapes : ∀ sa ∈ T.steps,
      data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
      data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2)
    (k : ℕ) (index : Fin (q1217ActualSparseWitnessSplitting D T k).numCases)
    (point : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (pointMember : point ∈ ctx.restriction)
    (cell : ∀ z ∈ ctx.restriction, (q1217ActualSparseWitnessSplitting D T k).Part index z)
    (output : OperationTree.State data.incidence (Definition94Variables d data.incidence))
    (sound : output.molecule.Sound)
    (charge : (q1217ActualRefinementChargedPositions gain ctx
      ⟨q1217TallyComponents T, ctx.restriction⟩).card ≤
        (q1217ActualRefinementChargedPositions gain ctx output).card)
    (kept : ∃ position : ℕ → ℕ, StrictMono position ∧ ∀ j Y,
      (q1217TallyComponents T)[j]? = some Y →
      InitialGainGoodness.Component.IsGood gain ctx ((q1217TallyComponents T).take j) Y →
        ∃ Z, output.molecule[position j]? = some Z ∧
          InitialGainGoodness.Component.IsGood gain
            ({ ctx with restriction := output.restriction } : GoodnessContext d data.incidence)
            (output.molecule.take (position j)) Z) :
    let outputCtx : GoodnessContext d data.incidence := { ctx with restriction := output.restriction }
    let finalCorrected := (q1217ActualRefinementGoodPositions gain ctx output).card
    let bad := q1217FinalBadIndices data gain outputCtx output.molecule
    let initialCharge := (q1217ActualRefinementChargedPositions gain ctx
      ⟨q1217TallyComponents T, ctx.restriction⟩).card
    let rawUnion := T.steps.countP (fun sa => decide
      (data.incidence.IsGoodPiece sa.1 sa.2
        (q1217_actual_tally_splittingData (q1217PhysicalStateData D point) T) ∨
          data.incidence.PieceIsThirtyThreeA sa.1 sa.2))
    ctx.goodCount (q1217TallyComponents T) ≤ finalCorrected ∧
    finalCorrected ≤ outputCtx.goodCount output.molecule + gain.ends.card ∧
    ((k ≤ ctx.goodCount (q1217TallyComponents T) ∧ k ≤ finalCorrected ∧
      k ≤ outputCtx.goodCount output.molecule + gain.ends.card) ∨
      (rawUnion ≤ initialCharge ∧ rawUnion ≤ finalCorrected + bad.card ∧
        rawUnion ≤ outputCtx.goodCount output.molecule + gain.ends.card + bad.card)) := by
  classical
  intro outputCtx finalCorrected bad initialCharge rawUnion
  obtain ⟨position, increasing, retained⟩ := kept
  have transported : ctx.goodCount (q1217TallyComponents T) ≤ finalCorrected :=
    initial_old_good_le_final_corrected gain ctx T output position increasing retained
  have corrected : finalCorrected ≤ outputCtx.goodCount output.molecule + gain.ends.card :=
    q1217_corrected_good_count_le_single_gain wf gain ctx output sound
  have decomposition : (q1217ActualRefinementChargedPositions gain ctx output).card ≤
      finalCorrected + bad.card := q1217_actual_refinement_charge_count_bound gain ctx output
  have sparse := q1217_actual_sparse_initial_charge_dichotomy wf.linePathWellFormed
    wf.parentAcyclic regular gain D T ctx epsilon links layers shapes k index point pointMember cell
  refine ⟨transported, corrected, ?_⟩
  rcases sparse with many | captured
  · exact Or.inl ⟨many, many.trans transported, (many.trans transported).trans corrected⟩
  · have final : rawUnion ≤ finalCorrected + bad.card :=
      captured.trans (charge.trans decomposition)
    exact Or.inr ⟨captured, final, final.trans (Nat.add_le_add_right corrected bad.card)⟩

/-- The SAME actual half-band gain factor pays the corrected-good
increase and the real retained unary count of this already selected
Sound output. No unary-count success premise or new tree is introduced. -/
theorem q1217_actual_same_branch_sparse_single_gain
    (source : InitialGainMolecule) (target : LabeledMolecule)
    (trace : ODeletionPrefix source.molecule.data target.data)
    (lowest : target.data.layers.bounds.ellLo = 1)
    {refinement : target.data.layers.Refinement} (empty : refinement.deleted = ∅)
    (ordered : ∀ a b, target.data.incidence.Parent a b →
      (refinement.thinLayer b).Le (refinement.thinLayer a))
    {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper target refinement gamma K) :
    let A := refinement.atomsThinIcc (layerSelectionLowestThin target.data.layers.bounds) sel.zetaU
    let F := generalCutOutputData target.data target.wellFormed A true
    let gain := q1217ActualOutputGain target.data target.wellFormed A
      (q1218ActualInitialGain trace source.gain) true
    ∀ {d : ℕ} (ctx : GoodnessContext d F.incidence)
      (output : OperationTree.State F.incidence (Definition94Variables d F.incidence))
      (_sound : output.molecule.Sound) (_positive : 0 < ctx.epsilon) (_small : ctx.epsilon ≤ 1),
    let outputCtx : GoodnessContext d F.incidence := { ctx with restriction := output.restriction }
    (q1217ActualRefinementGoodPositions gain ctx output).card ≤
      outputCtx.goodCount output.molecule + gain.ends.card ∧
    Real.rpow ctx.epsilon
        (proposition1217Gain d (outputCtx.goodCount output.molecule)
          (GoodnessContext.fourCount output.molecule)) * gain.factor d ctx.epsilon ≤
      Real.rpow ctx.epsilon
        (proposition1217Gain d (q1217ActualRefinementGoodPositions gain ctx output).card
          (GoodnessContext.fourCount output.molecule) +
            upsilon d / 2 * ((q1217HalfGainOnlyRetained source target trace sel).card : ℝ)) := by
  intro A F gain d ctx output sound positive small outputCtx
  refine ⟨q1217_corrected_good_count_le_single_gain
    (generalCutOutputData_wellFormed target.data target.wellFormed A true)
      gain ctx output sound, ?_⟩
  exact q1217_actual_free_corrected_good_unary_single_gain source target trace
    lowest empty ordered sel ctx output sound positive small
      (GoodnessContext.fourCount output.molecule)

end
end Boltzmann.HardSphere
