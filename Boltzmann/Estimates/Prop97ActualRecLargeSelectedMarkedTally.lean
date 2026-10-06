module

public import Boltzmann.Estimates.Prop97ActualRecLargeThinMarkedSource
public import Boltzmann.Estimates.Prop97ActualRecLargeMarkedUpTally
public import Boltzmann.Estimates.Prop1217ActualTallyOperation
public import Boltzmann.Molecule.ActualODeletionNoTwo

/-!
# The actual marked complete tally after recLarge thin selection

Consume the same original rank/root payment and upper-only prefix once.
The true printed component-count layer has an immediate admissible successor;
its actual fiber is a forest and the interval split is literal. Execute the
existing marked UP once, then retain the real recorded complete tally and
its single operation branch. No seed-index cardinality is used as gain.
The genuinely small-bottom alternative is retained for the cyclic consumer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.HardSphere.Proposition97Qualified
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem recLarge_immediate_admissible_thin
    (bounds : LayerBounds) (Gamma : ℕ) (thin : ThinLayer bounds)
    (admissible : thin.index < Gamma + 2)
    (belowTop : thin.Lt ⟨bounds.top, Gamma + 1⟩) :
    ∃ plus : ThinLayer bounds,
      plus.index < Gamma + 2 ∧ thin.Lt plus ∧ plus.Le ⟨bounds.top, Gamma + 1⟩ ∧
      ∀ xi : ThinLayer bounds, xi.index < Gamma + 2 → xi.Le plus →
        xi.Le thin ∨ xi = plus := by
  by_cases nextIndex : thin.index < Gamma + 1
  · let plus : ThinLayer bounds := ⟨thin.layer, thin.index + 1⟩
    have valid : plus.index < Gamma + 2 := by dsimp only [plus]; omega
    have strict : thin.Lt plus := Or.inr ⟨rfl, Nat.lt_succ_self _⟩
    have top : plus.Le ⟨bounds.top, Gamma + 1⟩ := by
      have upper := AtomLayer.le_upper thin.layer
      change thin.layer.val < bounds.ellHi ∨
        (thin.layer.val = bounds.ellHi ∧ thin.index + 1 ≤ Gamma + 1)
      omega
    refine ⟨plus, valid, strict, top, ?_⟩
    intro xi _xiValid upper
    by_cases lower : xi.Le thin
    · exact Or.inl lower
    · apply Or.inr
      apply (ThinLayer.ext_iff' xi plus).mpr
      simp only [ThinLayer.Le] at upper lower
      dsimp only [plus] at upper ⊢
      omega
  · have layerBefore : thin.layer.val < bounds.ellHi := by
      change thin.layer.val < bounds.ellHi ∨
        (thin.layer.val = bounds.ellHi ∧ thin.index < Gamma + 1) at belowTop
      omega
    let nextLayer : AtomLayer bounds := ⟨thin.layer.val + 1,
      Finset.mem_Icc.mpr ⟨(AtomLayer.lower_le thin.layer).trans (Nat.le_succ _), by omega⟩⟩
    let plus : ThinLayer bounds := ⟨nextLayer, 0⟩
    have valid : plus.index < Gamma + 2 := by dsimp only [plus]; omega
    have strict : thin.Lt plus := Or.inl (Nat.lt_succ_self _)
    have top : plus.Le ⟨bounds.top, Gamma + 1⟩ := by
      change thin.layer.val + 1 < bounds.ellHi ∨
        (thin.layer.val + 1 = bounds.ellHi ∧ 0 ≤ Gamma + 1)
      omega
    refine ⟨plus, valid, strict, top, ?_⟩
    intro xi xiValid upper
    by_cases lower : xi.Le thin
    · exact Or.inl lower
    · apply Or.inr
      apply (ThinLayer.ext_iff' xi plus).mpr
      simp only [ThinLayer.Le] at upper lower
      dsimp only [plus, nextLayer] at upper ⊢
      omega

private theorem recLarge_immediate_interval_split
    (N : LabeledMolecule) (R : N.data.layers.Refinement) (Gamma : ℕ)
    (cap : ∀ atom, R.index atom ≤ Gamma + 1)
    (bot thin plus : ThinLayer N.data.layers.bounds)
    (lower : bot.Le thin) (strict : thin.Lt plus)
    (immediate : ∀ xi : ThinLayer N.data.layers.bounds, xi.index < Gamma + 2 →
      xi.Le plus → xi.Le thin ∨ xi = plus) :
    R.atomsThinIcc bot plus = R.atomsAtThin plus ∪ R.atomsThinIcc bot thin := by
  ext atom
  rw [Finset.mem_union, R.mem_atomsThinIcc, R.mem_atomsAtThin, R.mem_atomsThinIcc]
  constructor
  · intro member
    have valid : (R.thinLayer atom).index < Gamma + 2 := by
      change R.index atom < Gamma + 2
      have bound := cap atom
      omega
    rcases immediate (R.thinLayer atom) valid member.2.2 with before | same
    · exact Or.inr ⟨member.1, member.2.1, before⟩
    · exact Or.inl ⟨member.1, same⟩
  · rintro (atPlus | inThin)
    · refine ⟨atPlus.1, ?_, ?_⟩
      · rw [atPlus.2]
        exact ThinLayer.le_trans lower (ThinLayer.le_of_lt strict)
      · rw [atPlus.2]
        exact ThinLayer.le_refl plus
    · exact ⟨inThin.1, inThin.2.1,
        ThinLayer.le_trans inThin.2.2 (ThinLayer.le_of_lt strict)⟩

private theorem recLarge_immediate_upper_forest
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (one : AtomLayer M.data.layers.bounds) (L Gamma : ℕ) (K : LayerSelectionConstants)
    (indices : ∀ layer : AtomLayer N.data.layers.bounds,
      (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ)
    (actual : q97ActualRecLargeUpperThinSource M N trace one L Gamma K indices)
    (thin plus : ThinLayer N.data.layers.bounds)
    (lower : (⟨AtomLayer.cast trace.bounds_eq one, 0⟩ : ThinLayer N.data.layers.bounds).Le thin)
    (strict : thin.Lt plus) :
    N.data.incidence.IsForestIn N.wellFormed.bondOrientation
      ((actualGlobalThinRefinement N.data N.wellFormed indices).atomsAtThin plus) := by
  let R := actualGlobalThinRefinement N.data N.wellFormed indices
  let originalPlus := AtomLayer.cast trace.bounds_eq.symm plus.layer
  have same : AtomLayer.cast trace.bounds_eq originalPlus = plus.layer := by
    apply Subtype.ext
    simp only [originalPlus, AtomLayer.val_cast]
  have after : (⟨AtomLayer.cast trace.bounds_eq one, 0⟩ : ThinLayer N.data.layers.bounds).Lt plus :=
    ThinLayer.lt_of_le_of_lt lower strict
  have location : one.val < plus.layer.val ∨
      (one.val = plus.layer.val ∧ 0 < plus.index) := by
    simpa only [ThinLayer.Lt, AtomLayer.val_cast] using after
  by_cases upper : one.val < originalPlus.val
  · have forest := actual.upperForest originalPlus upper plus.index
    rw [same] at forest
    exact forest
  · have layerSame : plus.layer = AtomLayer.cast trace.bounds_eq one := by
      apply Subtype.ext
      simp only [originalPlus, AtomLayer.val_cast] at upper
      simp only [AtomLayer.val_cast]
      omega
    have positive : 1 ≤ plus.index := by
      simp only [originalPlus, AtomLayer.val_cast] at upper
      omega
    have absent : R.atomsAtThin plus = ∅ := by
      change R.atomsAtThin ⟨plus.layer, plus.index⟩ = ∅
      rw [layerSame]
      exact (actual.unrefined one (Nat.le_refl _)).2.2 plus.index positive
    change N.data.incidence.IsForestIn N.wellFormed.bondOrientation (R.atomsAtThin plus)
    rw [absent]
    exact N.data.incidence.toy_isForestIn_empty N.wellFormed.bondOrientation

private theorem recLarge_marked_raw_gain
    (d : ℕ) {five component good four : ℝ}
    (credit : component / 4 ≤ good)
    (fourBound : four ≤ five⁻¹ * component) :
    (upsilon d / 8 - (d : ℝ) * five⁻¹) * component ≤
      upsilon d / 2 * good - (d : ℝ) * four := by
  have weighted := mul_le_mul_of_nonneg_left credit
    (div_nonneg (upsilon_pos d).le (by norm_num : (0 : ℝ) ≤ 2))
  have debt := mul_le_mul_of_nonneg_left fourBound (Nat.cast_nonneg d)
  nlinarith only [weighted, debt]

/-- The genuine common/source packet is selected once. In its large-bottom
branch execute the real marked UP on the SAME adjacent thin interval once.
The other branch remains the real small-bottom component alternative. -/
theorem q97_actual_recLarge_selected_marked_tally_source
    {parameters : MoleculeData.Definition320Parameters}
    (source : InitialGainMolecule) (N : LabeledMolecule)
    (trace : ODeletionPrefix source.molecule.data N.data)
    (sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (one : AtomLayer source.molecule.data.layers.bounds)
    (d L : ℕ) (K : LayerSelectionConstants) (cEight : ℝ) (constants : CombinationConstants)
    (lowest : source.molecule.data.layers.bounds.ellLo = 1)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ L)
    (clauseB : ∀ layer, source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
    (forests : ∀ layer,
      source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
    (gammaPositive : 1 ≤ parameters.recollisionCap)
    (eightTwo : 2 ≤ cEight)
    (fiveThin : 10 * ((L * (parameters.recollisionCap + 2) : ℕ) : ℝ) ≤ K.cFive)
    (sixGrowth : 10 * K.cFive ^ (L * (parameters.recollisionCap + 2) + 1) + 1 ≤ K.cSix)
    (sevenGrowth : 2 * K.cSix ^ (parameters.recollisionCap + 1) *
      K.cFive ^ (L * (parameters.recollisionCap + 2) + 1) ≤ K.cSeven)
    (scale : 4 * K.cSeven ^ L * K.cSix ^ (parameters.recollisionCap + 1) *
      K.cFive ^ (L * (parameters.recollisionCap + 2)) ≤ cEight)
    (tenPower : K.cTen = (cEight ^ 100) ^ 100)
    (twelvePower : K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100)
    (rootPayment : 9 * K.cTwelve ≤ constants.cTwelve)
    (gainSmall : source.gain.ends.card < 8 * source.molecule.definition71Rho)
    (rootSmall : (source.molecule.data.layers.rootLineNumber : ℝ) <
      constants.cTwelve⁻¹ * (source.definition71Rho : ℝ))
    (oneLower : K.cSix⁻¹ ^ one.val * (K.cTen⁻¹ *
        (source.molecule.definition71Rho : ℝ)) <
      (layerSelectionLayerRecollisions source.molecule.data.layers
        source.molecule.wellFormed.bondOrientation one : ℝ))
    (tail : ∀ later : AtomLayer source.molecule.data.layers.bounds, one.val < later.val →
      (layerSelectionLayerRecollisions source.molecule.data.layers
        source.molecule.wellFormed.bondOrientation later : ℝ) ≤
        K.cSix⁻¹ * (layerSelectionLayerRecollisions source.molecule.data.layers
          source.molecule.wellFormed.bondOrientation one : ℝ))
    (indices : ∀ layer : AtomLayer N.data.layers.bounds,
      (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ)
    (actual : q97ActualRecLargeUpperThinSource source.molecule N trace one L
      parameters.recollisionCap K indices) :
    let R := actualGlobalThinRefinement N.data N.wellFormed indices
    let bot : ThinLayer N.data.layers.bounds := ⟨AtomLayer.cast trace.bounds_eq one, 0⟩
    let top : ThinLayer N.data.layers.bounds := ⟨N.data.layers.bounds.top, parameters.recollisionCap + 1⟩
    let X := q97ActualRecLargeCyclicSeedFamily source.molecule N trace one
    let Nz := fun thin => N.data.incidence.p1211ComponentNumber (R.atomsThinIcc bot thin) X
    let r : ℝ := layerSelectionLayerRecollisions source.molecule.data.layers
      source.molecule.wellFormed.bondOrientation one
    (Nz bot : ℝ) < K.cFive⁻¹ * r ∨
      ∃ thin plus : ThinLayer N.data.layers.bounds,
        thin.index < parameters.recollisionCap + 2 ∧ bot.Le thin ∧ thin.Lt plus ∧
        plus.index < parameters.recollisionCap + 2 ∧ plus.Le top ∧
        N.data.incidence.IsForestIn N.wellFormed.bondOrientation (R.atomsAtThin plus) ∧
        R.atomsThinIcc bot plus = R.atomsAtThin plus ∪ R.atomsThinIcc bot thin ∧
        K.cFive⁻¹ ^ p1211ThinDepth N.data.layers.bounds parameters.recollisionCap bot thin * r ≤
          (Nz thin : ℝ) ∧
        let A := R.atomsThinIcc bot plus
        let F := (N.data.p1211MarkedFreeOutput N.wellFormed A X).incidence
        ∃ (markedRun : F.p1210Run) (T : F.proposition1217Tally),
          markedRun.finalState.remaining = ∅ ∧ T.start = Finset.univ ∧
          T.steps = F.proposition1218UpCutSteps
            (q97ActualP1210RecordedEntries markedRun 0 markedRun.length) ∧
          T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
          (T.fourCount : ℝ) ≤ (Nz plus : ℝ) ∧
          (Nz plus : ℝ) < K.cFive⁻¹ * (Nz thin : ℝ) ∧
          (Nz thin : ℝ) / 4 ≤ (T.toproposition1217Run.thirtyThreeACount : ℝ) ∧
          (upsilon d / 8 - (d : ℝ) * K.cFive⁻¹) * (Nz thin : ℝ) ≤
            proposition1217Gain d T.toproposition1217Run.thirtyThreeACount T.fourCount ∧
          (∀ (physicalDimension : ℕ) (D : F.SplittingData physicalDimension),
            T.goodCount D = F.toyUpCount (fun S C => F.IsGoodPiece S C D)
              (q97ActualP1210RecordedEntries markedRun 0 markedRun.length)) ∧
          (∀ (W : Type) (restriction : Set W),
            let tree := OperationTree.ofCuts F W (T.steps.map Prod.snd) 0
            let branch := OperationTree.branchOfCuts F W (T.steps.map Prod.snd) 0
            let state : OperationTree.State F W :=
              ⟨CutMolecule.optional (CutComponent.remainderOf F Finset.univ), restriction⟩
            tree.IsCuttingSequence ∧ tree.subCases = 1 ∧ branch.Legal state ∧
              branch.run state = ⟨q1217TallyComponents T, restriction⟩) := by
  intro R bot top X Nz r
  obtain ⟨cyclicSeeds, branch⟩ := q97_actual_recLarge_thin_marked_count_source
    (parameters := parameters) source N trace one d L K cEight constants lowest highest
    clauseB forests gammaPositive eightTwo fiveThin sixGrowth sevenGrowth scale tenPower twelvePower
    rootPayment gainSmall rootSmall oneLower tail indices actual
  rcases branch with small | selected
  · exact Or.inl small
  · obtain ⟨thin, valid, lower, belowTop, count, after⟩ := selected
    obtain ⟨plus, plusValid, strict, topBound, immediate⟩ :=
      recLarge_immediate_admissible_thin N.data.layers.bounds parameters.recollisionCap thin valid belowTop
    have split := recLarge_immediate_interval_split N R parameters.recollisionCap actual.cap
      bot thin plus lower strict immediate
    have forest := recLarge_immediate_upper_forest source.molecule N trace one L
      parameters.recollisionCap K indices actual thin plus lower strict
    obtain ⟨markedRun, T, terminal, start, cuts, noB, no44, four, credit, good⟩ :=
      q97_actual_marked_cut_current_tally_of_upper_forest N.data N.wellFormed actual.full
        (trace.noTwoOvSegments sourceNoTwo) R (R.atomsThinIcc bot plus) X
        (fun cluster => (cyclicSeeds cluster).2) bot thin plus forest
        (fun first _firstAlive second _secondAlive related => actual.ordered first second related)
        split strict
    have shrink : (Nz plus : ℝ) < K.cFive⁻¹ * (Nz thin : ℝ) :=
      (after plus plusValid strict topBound).1.trans_le (after plus plusValid strict topBound).2
    have rawGain := recLarge_marked_raw_gain d credit (four.trans shrink.le)
    refine Or.inr ⟨thin, plus, valid, lower, strict, plusValid, topBound, forest, split,
      count, markedRun, T, terminal, start, cuts, noB, no44, four, shrink, credit, rawGain, good, ?_⟩
    intro W restriction
    have operation := q1217_actual_tally_operation W T restriction
    simpa only [start] using operation

end
end Boltzmann.HardSphere
