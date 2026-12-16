module

public import Boltzmann.Estimates.Prop1217Remark102NoneOriginalGain
public import Boltzmann.Estimates.Prop1217Remark102FreeOriginalLinks
public import Boltzmann.Estimates.Prop1213ActualHalfNoneOuterBudget
public import Boltzmann.Molecule.Cutting.Prop1215ActualThinBandGeometry
public import Boltzmann.Molecule.Cutting.Prop1218ActualFreeReplayGoodB

/-!
# Original none-branch gain on one actual complete whole tally

Choose the free band and complementary UP/DOWN construction before D or
OWN replacement. Their literal concatenation preserves the real counted
Remark 10.2 good pieces, with source-derived total Four cost. Recover the
original C4 and C11 bounds on that same whole tally, with actual history,
original phases and original D.initialLink. No integral construction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutComponents
open scoped BigOperators

private theorem no_pairs {M : RawIncidence} (T : M.proposition1217Tally)
    (shapes : ∀ sa ∈ T.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
      M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) :
    T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 := by
  constructor
  · apply List.countP_eq_zero.mpr
    intro sa recorded counted
    have pair := of_decide_eq_true counted
    have double := M.pieceIsPairOfDegree_of_pieceIsThirtyThree pair.1
    rcases shapes sa recorded with two | three | four | pairA
    · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsTwo two) double
    · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsThree three) double
    · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsFour four) double
    · exact pair.2 pairA
  · apply List.countP_eq_zero.mpr
    intro sa recorded counted
    have pair := of_decide_eq_true counted
    have double := M.pieceIsPairOfDegree_of_pieceIsFortyFour pair
    rcases shapes sa recorded with two | three | four | pairA
    · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsTwo two) double
    · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsThree three) double
    · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsFour four) double
    · exact M.false_of_pieceIsPairOfDegree (M.pieceIsPairOfDegree_of_pieceIsThirtyThree pairA.1) double (by decide)

private theorem final_coefficient {cFour cEight : ℝ} (fourOne : 1 ≤ cFour)
    (order : cFour ≤ cEight) :
    (((cEight ^ 100) ^ 100) ^ 100)⁻¹ ≤ cFour⁻¹ * cEight⁻¹ := by
  have fourPositive : 0 < cFour := zero_lt_one.trans_le fourOne
  have eightPositive : 0 < cEight := fourPositive.trans_le order
  have eightOne : 1 ≤ cEight := fourOne.trans order
  have nineOne : 1 ≤ cEight ^ 100 := one_le_pow₀ eightOne
  have tenOne : 1 ≤ (cEight ^ 100) ^ 100 := one_le_pow₀ nineOne
  have square : cEight ^ 2 ≤ cEight ^ 100 := pow_le_pow_right₀ eightOne (by norm_num)
  have next : cEight ^ 100 ≤ (cEight ^ 100) ^ 100 := le_self_pow₀ nineOne (by norm_num)
  have last : (cEight ^ 100) ^ 100 ≤ ((cEight ^ 100) ^ 100) ^ 100 := le_self_pow₀ tenOne (by norm_num)
  have product : cFour * cEight ≤ ((cEight ^ 100) ^ 100) ^ 100 := by
    have weighted := mul_le_mul_of_nonneg_right order eightPositive.le
    nlinarith [square.trans (next.trans last)]
  have inverse := inv_anti₀ (mul_pos fourPositive eightPositive) product
  simpa only [mul_inv_rev, mul_comm] using inverse


/-- The actual source-selected none branch has the original gain on one
complete WHOLE tally, chosen before physical D and OWN replacement. The
root-scale premise is only the original numerical constant hierarchy. -/
theorem q1217_actual_half_none_remark102_whole_gain
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data)
    (chosenLayers : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosenLayers,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (ordered : ∀ a b, N.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (zeroClosed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (zero : ∀ layer : AtomLayer M.data.layers.bounds,
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)))
    {K : LayerSelectionConstants} (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel) (absent : lower.zetaD = none)
    (five : 2 * K.cFive⁻¹ ≤ 1) (six : 32 ≤ K.cSix)
    (reduction : q1213OriginalReduction M K) (L : ℕ) (layerCap : M.data.layers.bounds.ellHi ≤ L)
    (thin : K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤ K.cSix⁻¹ ^ (parameters.recollisionCap + 2))
    (hierarchy : (3 * (parameters.recollisionCap : ℝ) + 14) * K.cFive ≤ K.cSix)
    (rootScale : K.cTwelve⁻¹ * (4 * K.cSeven ^ L * K.cSix ^ (parameters.recollisionCap + 1)) ≤ K.cFive⁻¹)
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments)
    (full : N.data.IsFull)
    (forestUpper : N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation
      (R.atomsAtThin sel.zetaU)) :
    let lowest : N.data.layers.bounds.ellLo = 1 := trace.bounds_eq ▸ member.1
    let A := R.atomsThinIcc (layerSelectionLowestThin N.data.layers.bounds) sel.zetaU
    let closed : ∀ {ancestor descendant : N.data.incidence.Atom}, ancestor ∈ A →
      N.data.incidence.IsDescendant descendant ancestor → descendant ∈ A :=
        q1217_actual_half_band_descendant_closed N.data R empty ordered sel.zetaU
    let free := generalCutOutputData N.data N.wellFormed A true
    let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
    let decode := fun a : free.incidence.Atom => (atoms a).val
    ∃ (bandT : free.incidence.proposition1217Tally)
      (P : N.data.incidence.proposition1217Run) (Q T : N.data.incidence.proposition1217Tally),
      bandT.start = Finset.univ ∧ bandT.thirtyThreeBCount = 0 ∧ bandT.fortyFourCount = 0 ∧
      P.start = Finset.univ ∧ P.remaining = Aᶜ ∧
      P.steps = bandT.steps.map (fun sa => (Finset.univ \ (A \ sa.1.image decode), sa.2.image decode)) ∧
      Q.start = Aᶜ ∧ T.start = Finset.univ ∧ T.steps = P.steps ++ Q.steps ∧ T.fortyFourCount = 0 ∧
      (T.fourCount : ℝ) ≤ 6 * K.cFive⁻¹ * (lower.rhoThird : ℝ) ∧
      ∀ (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet N)))
        (d : ℕ) (D : N.data.incidence.SplittingData d)
        (_reductionOne : ∀ H : Finset N.data.incidence.Atom, H ⊆ Finset.univ →
          ∀ B : Finset N.data.incidence.Atom, B ⊆ H →
            N.data.incidence.PieceIsThirtyThreeA H B → N.data.incidence.IsGoodPiece H B D)
        (cTwo cThree cFour : ℝ) (_threePower : cThree = cTwo ^ 100)
        (_fourPower : cFour = cThree ^ 100) (_fivePower : K.cFive = cFour ^ 100)
        (_large : max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo)
        (cEight : ℝ) (_eightOrder : K.cFive ≤ cEight)
        (_scale : 4 * K.cSeven ^ L * K.cSix ^ (parameters.recollisionCap + 1) *
          K.cFive ^ (L * (parameters.recollisionCap + 2)) ≤ cEight),
        let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
        let nativeLinks := q1217Remark102Links free.incidence
          (q1217ActualFreeEffectivePairs N lowest A closed candidate)
        let originalLinks := q1217Remark102Links N.data.incidence
          (initialLinkReplacementBottomPairs N lowest candidate)
        let good := q1217Remark102GoodCount D T originalLinks
        (∀ sa ∈ T.steps, N.data.incidence.PieceIsThirtyThree sa.1 sa.2 →
          N.data.incidence.IsGoodPiece sa.1 sa.2 (q1217_actual_tally_splittingData D T)) ∧
        q1217Remark102GoodCount nativeD bandT nativeLinks ≤ good ∧
        (lower.rhoThird : ℝ) / 64 ≤ (good : ℝ) ∧
        cFour⁻¹ * (lower.rhoThird : ℝ) ≤ proposition1217Gain d good T.fourCount ∧
        (((cEight ^ 100) ^ 100) ^ 100)⁻¹ * (M.definition71Rho : ℝ) ≤
          proposition1217Gain d good T.fourCount := by
  intro lowest A closed free atoms decode
  obtain ⟨bandT, bandStart, bandBudget, _coarseBand, shapes, bandGain⟩ :=
    q1217_actual_half_none_remark102_original_gain M N member trace chosenLayers budget R empty cap ordered
      zeroClosed positive zero sel lower absent five six reduction L layerCap thin hierarchy regular noTwo full forestUpper
  obtain ⟨bandNoB, bandNo44⟩ := no_pairs bandT shapes
  have loHi := layerSelectionLowestThin_le N.data.layers.bounds sel.zetaU
  obtain ⟨_, _, inside, _⟩ := q1215_actual_thin_band_partition N.data.incidence R empty
    (layerSelectionLowestThin N.data.layers.bounds) sel.zetaU loHi
  obtain ⟨noTop, noBottom⟩ := q1215_actual_thin_band_no_fixed_sides N.data.incidence R
    N.wellFormed.linePathWellFormed full empty ordered
    (layerSelectionLowestThin N.data.layers.bounds) sel.zetaU loHi
  have convex := q1215_actual_thin_band_parent_convex N.data.incidence R empty ordered
    (layerSelectionLowestThin N.data.layers.bounds) sel.zetaU
  have composition := q1215_actual_band_source_composition N.data N.wellFormed regular noTwo
    Aᶜ (R.atomsThinIoi sel.zetaU) inside noTop noBottom
  dsimp only at composition
  rw [compl_compl] at composition
  obtain ⟨nativeT, P, Q, T, _nativeStart, _nativeNoB, _nativeNo44, pStart, pEnd, pSteps,
    qStart, _qSteps, _qNoB, _qNo44, tStart, tSteps, _initial, no44, exactCost,
    nativeBudget, _wholeBudget, _rawGain, _wholeShapes, located⟩ := composition bandT bandStart bandNo44
  have freeCost := q1213_actual_half_none_four_budget M N member trace chosenLayers budget R empty cap
    ordered zeroClosed positive zero sel lower absent (by linarith) reduction L layerCap thin hierarchy
  have castBand : (bandT.fourCount : ℝ) ≤
      (N.data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \
        proposition1213Y R N.wellFormed.bondOrientation (q1213BoundaryLines N sel.boundary)
          sel.lineSet none sel.zetaU) : ℝ) +
      (N.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) : ℝ) := by exact_mod_cast bandBudget
  have outerCost := q1213_actual_half_none_outer_budget M N member trace chosenLayers budget R empty cap
    ordered zeroClosed positive sel lower absent (by linarith) reduction L layerCap thin hierarchy rootScale Aᶜ
  have castNative : (nativeT.fourCount : ℝ) ≤
      (N.data.incidence.bondComponentNumber (R.atomsThinIoi sel.zetaU) : ℝ) +
      ((Finset.univ.filter (fun component : N.data.incidence.BondComponent Finset.univ =>
        (∀ atom ∈ N.data.incidence.toyBondComponentAtoms Finset.univ component,
          N.data.incidence.degreeIn Finset.univ atom = 4) ∧
        N.data.incidence.toyBondComponentAtoms Finset.univ component ⊆ Aᶜ)).card : ℝ) := by exact_mod_cast nativeBudget
  have wholeCost : (T.fourCount : ℝ) ≤ 6 * K.cFive⁻¹ * (lower.rhoThird : ℝ) := by
    rw [exactCost, Nat.cast_add]
    linarith
  refine ⟨bandT, P, Q, T, bandStart, bandNoB, bandNo44, pStart, pEnd, pSteps,
    qStart, tStart, tSteps, no44, wholeCost, ?_⟩
  intro candidate d D reductionOne cTwo cThree cFour threePower fourPower fivePower large cEight eightOrder scale
    nativeD nativeLinks originalLinks good
  have pGoodB := p1218_actual_free_replay_original_goodB N.data N.wellFormed regular A convex
    (q1217_actual_tally_splittingData D T) bandT P bandNo44 pSteps
    (fun sa recorded shape => False.elim ((List.countP_eq_zero.mp bandNoB sa recorded) (decide_eq_true shape)))
  have allPairs : ∀ sa ∈ T.steps, N.data.incidence.PieceIsThirtyThree sa.1 sa.2 →
      N.data.incidence.IsGoodPiece sa.1 sa.2 (q1217_actual_tally_splittingData D T) := by
    intro sa recorded shape
    by_cases pairA : N.data.incidence.PieceIsThirtyThreeA sa.1 sa.2
    · have originalGood := reductionOne sa.1 (Finset.subset_univ _) sa.2 (T.piece_subset sa recorded) pairA
      have physical : N.data.incidence.GoodThirtyThreeA sa.1 sa.2 D := by
        by_contra absentA
        exact N.data.incidence.not_isNormalPiece_of_isGoodPiece originalGood (Or.inr (Or.inr ⟨pairA, absentA⟩))
      exact Or.inr (Or.inl physical)
    · exact pGoodB sa (located sa recorded ⟨shape, pairA⟩).1 ⟨shape, pairA⟩
  have replay : T.steps = bandT.steps.map
      (fun sa => (Finset.univ \ (A \ sa.1.image decode), sa.2.image decode)) ++ Q.steps := by rw [tSteps, pSteps]
  have preserve := q1217_actual_free_remark102_goodCount N.data N.wellFormed regular A convex D reductionOne
    bandT T Q.steps bandNoB bandNo44 replay nativeLinks originalLinks
    (q1217_actual_free_remark102_original_links N lowest A closed candidate)
  obtain ⟨bandCount, _bandGain, _bandOriginal⟩ := bandGain candidate d D reductionOne
    cTwo cThree cFour threePower fourPower fivePower large cEight eightOrder scale
  have castPreserve : (q1217Remark102GoodCount nativeD bandT nativeLinks : ℝ) ≤ (good : ℝ) := by exact_mod_cast preserve
  have pureCount : (lower.rhoThird : ℝ) / 64 ≤ (good : ℝ) := bandCount.trans castPreserve
  have coefficient : cFour⁻¹ ≤ upsilon d / 128 - 100 * (d : ℝ) * K.cFive⁻¹ := by
    rw [fivePower, fourPower, threePower]
    exact q1217_half_none_constants_original_powers d large
  have weightedCount := mul_le_mul_of_nonneg_left pureCount
    (show 0 ≤ upsilon d / 2 from div_nonneg (upsilon_pos d).le (by norm_num))
  have invFive := LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cFive
  have rhoNonnegative : (0 : ℝ) ≤ (lower.rhoThird : ℝ) := Nat.cast_nonneg _
  have numeric : (T.fourCount : ℝ) ≤ 100 * K.cFive⁻¹ * (lower.rhoThird : ℝ) := by nlinarith
  have cost := mul_le_mul_of_nonneg_left numeric (Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℝ))
  have weightedCoefficient := mul_le_mul_of_nonneg_right coefficient rhoNonnegative
  have gain : cFour⁻¹ * (lower.rhoThird : ℝ) ≤ proposition1217Gain d good T.fourCount := by
    unfold proposition1217Gain
    nlinarith
  have nativeCap : N.data.layers.bounds.ellHi ≤ L := by rw [← trace.bounds_eq]; exact layerCap
  have selectedScale := (q1213_half_scale_uniform lowest L nativeCap sel lower).trans scale
  have sourceDensity := q1213_actual_half_original_density M N member trace R K sel lower (by linarith) cEight selectedScale
  have twoOne : 1 ≤ cTwo := le_trans (by norm_num) ((le_max_left _ _).trans large)
  have fourOne : 1 ≤ cFour := by
    rw [fourPower, threePower]
    exact one_le_pow₀ (one_le_pow₀ twoOne)
  have fourFive : cFour ≤ K.cFive := by
    rw [fivePower]
    exact le_self_pow₀ fourOne (by norm_num)
  have finalCoefficient := final_coefficient fourOne (fourFive.trans eightOrder)
  have weighted := mul_le_mul_of_nonneg_right finalCoefficient (Nat.cast_nonneg M.definition71Rho)
  have retained := mul_le_mul_of_nonneg_left sourceDensity (inv_nonneg.mpr (zero_le_one.trans fourOne))
  have fullDensity : (((cEight ^ 100) ^ 100) ^ 100)⁻¹ * (M.definition71Rho : ℝ) ≤
      cFour⁻¹ * (lower.rhoThird : ℝ) := by
    apply le_trans ?_ retained
    simpa only [mul_assoc] using weighted
  exact ⟨allPairs, preserve, pureCount, gain, fullDensity.trans gain⟩

end Boltzmann.HardSphere
