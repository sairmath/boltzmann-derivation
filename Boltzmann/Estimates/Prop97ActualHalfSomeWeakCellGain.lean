module

public import Boltzmann.Estimates.Prop97ActualEmptyBandStaticTally
public import Boltzmann.Estimates.Prop97ActualEmptyContextStaticGain
public import Boltzmann.Estimates.Prop97ActualLeafReplacementGainReadback
public import Boltzmann.Estimates.Prop97ActualHalfSomeWeakCellWord
public import Boltzmann.Estimates.Prop97ActualHalfSomeWeakCoarseSupportCount
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeWeakPhysicalSource
public import Boltzmann.Estimates.Prop97ActualPrefixComponentEmptyBudget
public import Boltzmann.Estimates.Prop1217OptionTwoOriginalPowerConstants
public import Boltzmann.Estimates.Prop1213InitialGainActualFourBudgetSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainActualSourceSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainOriginalHalfUpperSourceClauses
public import Boltzmann.Estimates.Prop1217ActualCertifiedChargeRefinementSourceClauses
public import Boltzmann.Estimates.Prop1217ActualPrimitivePortCellSplittingSourceClauses
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop1217ActualUniformDenseOwnedPairFamilySourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorNonweakProfileTalliesSourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeNonweakPhysicalSourceSourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeWeakPhysicalSourceSourceClauses
public import Boltzmann.Estimates.Prop97ActualLeafPhaseWordAssemblySourceClauses
public import Boltzmann.Estimates.Prop97ActualPrefixComponentEmptyBudgetSourceClauses
public import Boltzmann.Estimates.Prop97ActualThirtyThreeBLowerNoWeakSourceClauses

/-!
The genuine bounded-error SOME weak algorithm chooses its complete tally
once, before the physical datum. A genuine point of the original coarse support pays all of its installed
fine cells, including empty fine restrictions. The same uniform witnesses
pay actual Four and original prefix EMPTY debt. Original empty coarse
supports are still outside this packet; it is not a full Output.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

namespace Proposition97Qualified

private theorem weak_power_payments (d : ℕ) (cTwo cThree cFour cEight : ℝ)
    (K : LayerSelectionConstants) (constants : CombinationConstants)
    (threePower : cThree = cTwo ^ 100) (fourPower : cFour = cThree ^ 100)
    (fivePower : K.cFive = cFour ^ 100)
    (large : max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo)
    (eightOrder : K.cFive ≤ cEight) (eightTwo : 2 ≤ cEight)
    (tenPower : K.cTen = (cEight ^ 100) ^ 100)
    (twelvePower : K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100)
    (twelveBound : 9 * K.cTwelve ≤ constants.cTwelve)
    (thirteenBound : 34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve ≤ constants.cThirteen) :
    0 < cFour ∧
      2 * ((d : ℝ) - 1) * cEight * cFour ≤ K.cTen ∧
      18 * cEight * cFour ≤ constants.cThirteen := by
  have two : 2 ≤ cTwo := (le_max_left _ _).trans large
  have twoOne : 1 ≤ cTwo := by linarith
  have twoPositive : 0 < cTwo := by linarith
  have threeOne : 1 ≤ cThree := by
    rw [threePower]
    exact one_le_pow₀ twoOne
  have fourOne : 1 ≤ cFour := by
    rw [fourPower]
    exact one_le_pow₀ threeOne
  have twoThree : cTwo ≤ cThree := by
    rw [threePower]
    exact le_self_pow₀ twoOne (by norm_num)
  have threeFour : cThree ≤ cFour := by
    rw [fourPower]
    exact le_self_pow₀ threeOne (by norm_num)
  have fourFive : cFour ≤ K.cFive := by
    rw [fivePower]
    exact le_self_pow₀ fourOne (by norm_num)
  have fourEight := fourFive.trans eightOrder
  have twoEight := twoThree.trans (threeFour.trans fourEight)
  have uPositive := upsilon_pos d
  have uSmall := upsilon_lt_one d
  have uSquare : upsilon d ^ 2 ≤ 1 := by nlinarith only [uPositive, uSmall]
  have uCube := mul_le_mul_of_nonneg_left uSquare uPositive.le
  have denominatorPositive : 0 < upsilon d ^ 3 / 512 := by positivity
  have denominatorSmall : upsilon d ^ 3 / 512 ≤ 1 := by
    nlinarith only [uCube, uSmall]
  have baseBound : 2 + 11 * (d : ℝ) ≤ cTwo * (upsilon d ^ 3 / 512) :=
    (div_le_iff₀ denominatorPositive).mp ((le_max_right _ _).trans large)
  have baseUpper := mul_le_mul_of_nonneg_left denominatorSmall twoPositive.le
  have dimensionNonnegative : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have debtEight : (d : ℝ) - 1 ≤ cEight := by
    nlinarith only [baseBound, baseUpper, dimensionNonnegative, twoEight]
  have eightOne : 1 ≤ cEight := by linarith
  have eightNonnegative : 0 ≤ cEight := by linarith
  have cubic : ((d : ℝ) - 1) * cEight * cFour ≤ cEight ^ 3 := by
    have first := mul_le_mul_of_nonneg_right debtEight eightNonnegative
    have second := mul_le_mul first fourEight (zero_le_one.trans fourOne)
      (mul_nonneg eightNonnegative eightNonnegative)
    nlinarith only [second]
  have fourth : 2 * cEight ^ 3 ≤ cEight ^ 4 := by
    have weighted := mul_le_mul_of_nonneg_right eightTwo (pow_nonneg eightNonnegative 3)
    nlinarith only [weighted]
  have fourthTen : cEight ^ 4 ≤ K.cTen := by
    rw [tenPower, ← pow_mul]
    exact pow_le_pow_right₀ eightOne (by norm_num)
  have squareTwelve : cEight ^ 2 ≤ K.cTwelve := by
    rw [twelvePower, ← pow_mul, ← pow_mul, ← pow_mul]
    exact pow_le_pow_right₀ eightOne (by norm_num)
  have productSquare := mul_le_mul_of_nonneg_left fourEight eightNonnegative
  have powerOne : (1 : ℝ) ≤ (3 : ℝ) ^ (d + 1) := one_le_pow₀ (by norm_num)
  have coefficient : (2 : ℝ) ≤ 34 * (3 : ℝ) ^ (d + 1) := by
    nlinarith only [powerOne]
  have doubleTwelve := mul_le_mul_of_nonneg_right coefficient constants.cTwelve_pos.le
  refine ⟨zero_lt_one.trans_le fourOne, ?_, ?_⟩
  · nlinarith only [cubic, fourth, fourthTen]
  · nlinarith only [productSquare, squareTwelve, twelveBound, thirteenBound, doubleTwelve]

private theorem selected_steps_le_total (M : LabeledMolecule)
    (chosen : Finset (AtomLayer M.data.layers.bounds)) (steps : ℕ)
    (selected : (steps : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
        (M.data.layers.atomsAt layer)) :
    steps ≤ layerSelectionTotalRecollisions M.data.layers M.wellFormed.bondOrientation := by
  have bounded : (∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
        (M.data.layers.atomsAt layer)) ≤
      ∑ layer : AtomLayer M.data.layers.bounds,
        M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
          (M.data.layers.atomsAt layer) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ chosen)
      (fun layer _ _ => M.data.incidence.recollisionNumber_nonneg
        M.wellFormed.bondOrientation _)
  have total : (∑ layer : AtomLayer M.data.layers.bounds,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
        (M.data.layers.atomsAt layer)) =
      (layerSelectionTotalRecollisions M.data.layers M.wellFormed.bondOrientation : ℤ) := by
    unfold layerSelectionTotalRecollisions layerSelectionLayerRecollisions
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro layer _
    exact M.data.incidence.recollisionNumber_eq_natCast_toNat M.wellFormed.bondOrientation _
  exact_mod_cast selected.trans (bounded.trans_eq total)

private theorem weak_loss_payments {s bare rho sigma delta cFour cEight ten thirteen : ℝ}
    (sNonnegative : 0 ≤ s) (deltaNonnegative : 0 ≤ delta)
    (fourPositive : 0 < cFour) (tenPositive : 0 < ten) (thirteenPositive : 0 < thirteen)
    (bareUpper : bare ≤ cEight * s) (rhoUpper : rho ≤ 9 * bare)
    (sigmaUpper : sigma ≤ ten⁻¹ * bare)
    (tenPayment : 2 * delta * cEight * cFour ≤ ten)
    (thirteenPayment : 18 * cEight * cFour ≤ thirteen) :
    delta * sigma ≤ cFour⁻¹ * s / 2 ∧ thirteen⁻¹ * rho ≤ cFour⁻¹ * s / 2 := by
  have denominatorPositive : 0 < 2 * cFour := by positivity
  have sigmaCoefficient : delta * cEight / ten ≤ 1 / (2 * cFour) := by
    apply (div_le_div_iff₀ tenPositive denominatorPositive).mpr
    nlinarith only [tenPayment]
  have rhoCoefficient : 9 * cEight / thirteen ≤ 1 / (2 * cFour) := by
    apply (div_le_div_iff₀ thirteenPositive denominatorPositive).mpr
    nlinarith only [thirteenPayment]
  constructor
  · calc
      delta * sigma ≤ delta * (ten⁻¹ * bare) :=
        mul_le_mul_of_nonneg_left sigmaUpper deltaNonnegative
      _ ≤ delta * (ten⁻¹ * (cEight * s)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left bareUpper (inv_pos.mpr tenPositive).le) deltaNonnegative
      _ = (delta * cEight / ten) * s := by ring
      _ ≤ (1 / (2 * cFour)) * s := mul_le_mul_of_nonneg_right sigmaCoefficient sNonnegative
      _ = cFour⁻¹ * s / 2 := by ring
  · calc
      thirteen⁻¹ * rho ≤ thirteen⁻¹ * (9 * bare) :=
        mul_le_mul_of_nonneg_left rhoUpper (inv_pos.mpr thirteenPositive).le
      _ ≤ thirteen⁻¹ * (9 * (cEight * s)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bareUpper (by norm_num))
          (inv_pos.mpr thirteenPositive).le
      _ = (9 * cEight / thirteen) * s := by ring
      _ ≤ (1 / (2 * cFour)) * s := mul_le_mul_of_nonneg_right rhoCoefficient sNonnegative
      _ = cFour⁻¹ * s / 2 := by ring

private theorem weak_final_payment {u sigma delta reward rhoFee good four empty roots : ℝ}
    (deltaNonnegative : 0 ≤ delta)
    (fourNonnegative : 0 ≤ four)
    (nativeGain : reward ≤ u / 2 * good - (delta + 1) * four)
    (emptyBudget : empty ≤ roots + sigma)
    (sigmaPayment : delta * sigma ≤ reward / 2)
    (rhoPayment : rhoFee ≤ reward / 2) :
    rhoFee ≤ u / 2 * good + delta * (roots - (four + empty)) := by
  have weighted := mul_le_mul_of_nonneg_left emptyBudget deltaNonnegative
  nlinarith only [nativeGain, weighted, sigmaPayment, rhoPayment, fourNonnegative]

/-- A real original fallback point pays all installed fine cells of the
same uniform tally, even empty fine cells. T is chosen before D/input,
and the coarse point precedes the replacement/leaf quantifier. -/
theorem q97_actual_some_weak_uniform_installed_coarse_support_nine_fifty_one_of_source_clauses_with_budget_layers
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (gain : InitialGainSet M.data)
    (lowestSource : M.data.layers.bounds.ellLo = 1)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (lifespans : M.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (one : AtomLayer M.data.layers.bounds)
    (budgetLayers : Finset (AtomLayer M.data.layers.bounds)) (trace : ODeletionPrefix M.data N.data)
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ budgetLayers,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom : N.data.incidence.Atom, R.index atom ≤ parameters.recollisionCap + 1)
    (ordered : ∀ first second : N.data.incidence.Atom, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first))
    (forests : ∀ layer : AtomLayer M.data.layers.bounds, layer ∈ (Finset.univ.filter
        (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)) → ∀ k : ℕ,
      N.data.incidence.IsForestIn N.wellFormed.bondOrientation
        (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩))
    (zero : ∀ layer : AtomLayer M.data.layers.bounds,
      N.data.incidence.tr129BondClosedIn (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))
          (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ∧
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)))
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel)
    (sameCutoff : sel.layerOne = AtomLayer.cast trace.bounds_eq one)
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments)
    (full : N.data.IsFull)
    (reduction : q1213OriginalReduction M K) (L : ℕ)
    (layerCap : M.data.layers.bounds.ellHi ≤ L)
    (six : 2 ≤ K.cSix)
    (fiveThin : 10 * ((L * (parameters.recollisionCap + 2) : ℕ) : ℝ) ≤ K.cFive)
    (sixGrowth : 10 * K.cFive ^ (L * (parameters.recollisionCap + 2) + 1) + 1 ≤ K.cSix)
    (sevenGrowth : 2 * K.cSix ^ (parameters.recollisionCap + 1) *
      K.cFive ^ (L * (parameters.recollisionCap + 2) + 1) ≤ K.cSeven)
    (hierarchy : (3 * (parameters.recollisionCap : ℝ) + 14) * K.cFive ≤ K.cSix)
    (cEight : ℝ) (eightOrder : K.cFive ≤ cEight) (eightTwo : 2 ≤ cEight)
    (scale : 4 * K.cSeven ^ L * K.cSix ^ (parameters.recollisionCap + 1) *
      K.cFive ^ (L * (parameters.recollisionCap + 2)) ≤ cEight)
    (tenPower : K.cTen = (cEight ^ 100) ^ 100)
    (twelvePower : K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100)
    (d : ℕ) (dimension : 2 ≤ d) (cTwo cThree cFour : ℝ)
    (threePower : cThree = cTwo ^ 100) (fourPower : cFour = cThree ^ 100)
    (fivePower : K.cFive = cFour ^ 100)
    (large : max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo)
    (constants : CombinationConstants) (twelveBound : 9 * K.cTwelve ≤ constants.cTwelve)
    (thirteenBound : 34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve ≤ constants.cThirteen)
    (gainSmall : gain.ends.card < 8 * M.definition71Rho)
    (lowerLayer : ThinLayer N.data.layers.bounds) (selected : lower.zetaD = some lowerLayer) :
    let Y := proposition1213Y R N.wellFormed.bondOrientation
      (q1213BoundaryLines N sel.boundary) sel.lineSet (some lowerLayer) sel.zetaU
    let V := N.data.incidence.definition1214LayerV N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    let G := N.data.incidence.definition1214LayerG N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    ∃ T : N.data.incidence.proposition1217Tally,
      T.start = Finset.univ ∧ T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      (T.fourCount : ℝ) ≤ 100 * K.cFive⁻¹ * (lower.rhoThird : ℝ) + (G : ℝ) ∧
      (∀ sa ∈ T.steps, N.data.incidence.PieceIsTwo sa.1 sa.2 ∨
        N.data.incidence.PieceIsThree sa.1 sa.2 ∨ N.data.incidence.PieceIsFour sa.1 sa.2 ∨
        N.data.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      q1215SingletonsOn N.data.incidence T.steps V ∧
      (∀ {family : Family} (originalD : M.data.incidence.SplittingData d)
        (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) family d originalD.eps),
      let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace
        (R.atomsThinIcc lowerLayer sel.zetaU) originalD
      ∀ (partMeasurable : ∀ code : Fin splitting.numCases,
          MeasurableSet {state | splitting.Part code state})
        (phases : Fin splitting.numCases → CutStaged d (.leaf N.data N.wellFormed))
        (code : Fin splitting.numCases) (_phaseLeaf : phases code = .leaf)
        (branch : (CutStaged.normalize (phases code)).Branch),
      let word := actualNonweakProfileAssembledWord gain input.full trace splitting partMeasurable phases
      let originalLeaf := actualNonweakProfileAssembledLeaf gain input.full trace splitting
        partMeasurable phases code branch
      (∀ x ∈ input.support ∩ originalCell input word originalLeaf,
        q97ActualProfileWeakDominance (parameters := parameters) trace R sel lower lowerLayer
          originalD cTwo cThree
          (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full x)) →
      (input.support ∩ originalCell input word originalLeaf).Nonempty →
      ∃ x ∈ input.support ∩ originalCell input word originalLeaf,
        q97ActualProfileWeakDominance (parameters := parameters) trace R sel lower lowerLayer
          originalD cTwo cThree
          (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full x) ∧
      ∀ (replacements : ∀ old : Leaf word,
          Option (word.target old.1).incidence.proposition1217Tally)
        (_wholeReplacements : ∀ old tally, replacements old = some tally → tally.start = Finset.univ)
        (leaf : Leaf (actualLeafWeakWitnessWord input word originalD replacements))
        (_sameOld : actualLeafWeakWitnessOldLeaf input word originalD replacements leaf = originalLeaf)
        (_replaced : replacements originalLeaf = some T),
      let next := actualLeafWeakWitnessWord input word originalD replacements
      leaf.2.Legal (initialState (next.target leaf.1)) ∧
        GainPaidOnce (epsilon := originalD.eps) next leaf ∧ Classified input next leaf ∧
        badCount next leaf = T.fourCount + GoodnessContext.emptyEndCount N.data.incidence ∧
        NineFiftyOne constants.toConstants input next leaf) := by
  intro Y V G
  obtain ⟨T, whole, noB, no44, four, shapes, singletons, _physical⟩ :=
    q1217_actual_some_weak_uniform_physical_source_of_source_clauses_with_budget_layers M N lowestSource
      clauseB sourceForests one budgetLayers trace
      budget R empty cap ordered forests zero positive sel lower sameCutoff regular noTwo full
      reduction L layerCap lowerLayer selected six fiveThin sixGrowth sevenGrowth hierarchy
      cEight eightOrder scale tenPower twelvePower
  refine ⟨T, whole, noB, no44, four, shapes, singletons, ?_⟩
  intro family originalD input splitting partMeasurable phases code phaseLeaf branch word originalLeaf
    dominance coarsePresent
  obtain ⟨x, member, weak, counts⟩ :=
    q97_actual_profile_weak_fallback_installed_coarse_support_count_of_input
      M N gain trace R empty ordered sel lower lowerLayer selected regular noTwo full
      d originalD input cTwo cThree T whole shapes singletons partMeasurable phases code phaseLeaf
      branch dominance coarsePresent
  refine ⟨x, member, weak, ?_⟩
  intro replacements wholeReplacements leaf sameOld replaced next
  obtain ⟨legal, paid, _output, classified, bad, goodLower⟩ :=
    counts replacements wholeReplacements leaf sameOld replaced
  have smallG := weak.1
  change (G : ℝ) ≤ cThree⁻¹ * (lower.rhoThird : ℝ) at smallG
  have sNonnegative : (0 : ℝ) ≤ lower.rhoThird := Nat.cast_nonneg _
  have fourBound : (T.fourCount : ℝ) ≤
      (cThree⁻¹ + 100 * K.cFive⁻¹) * (lower.rhoThird : ℝ) := by
    nlinarith only [four, smallG]
  have coefficient : cFour⁻¹ ≤ upsilon d / 4 * cTwo⁻¹ -
      (d : ℝ) * (cThree⁻¹ + 100 * K.cFive⁻¹) := by
    rw [fivePower, fourPower, threePower]
    exact q1217_option2_constants_original_powers d large
  have weightedCoefficient := mul_le_mul_of_nonneg_right coefficient sNonnegative
  have weightedGood := mul_le_mul_of_nonneg_left goodLower
    (div_nonneg (upsilon_pos d).le (by norm_num : (0 : ℝ) ≤ 4))
  have weightedFour := mul_le_mul_of_nonneg_left fourBound (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have nativeGain : cFour⁻¹ * (lower.rhoThird : ℝ) ≤
      upsilon d / 2 * (goodComponentCount input next leaf : ℝ) - (d : ℝ) * T.fourCount := by
    nlinarith only [weightedCoefficient, weightedGood, weightedFour]
  have lowest : N.data.layers.bounds.ellLo = 1 := trace.bounds_eq ▸ lowestSource
  have currentCap : N.data.layers.bounds.ellHi ≤ L := by rwa [← trace.bounds_eq]
  have actualScale := (q1213_half_scale_uniform lowest L currentCap sel lower).trans scale
  have bareUpper := q1213_half_original_density lower six
  rw [q1213_actual_prefix_original_rho M N trace
    sourceForests] at bareUpper
  have barePaid : (M.definition71Rho : ℝ) ≤ cEight * (lower.rhoThird : ℝ) :=
    bareUpper.trans (mul_le_mul_of_nonneg_right actualScale sNonnegative)
  have rhoUpper : ((⟨M, gain⟩ : InitialGainMolecule).definition71Rho : ℝ) ≤
      9 * (M.definition71Rho : ℝ) := by
    rw [InitialGainMolecule.definition71Rho_eq, Nat.cast_add]
    exact_mod_cast (show M.definition71Rho + gain.ends.card ≤ 9 * M.definition71Rho by omega)
  have steps := selected_steps_le_total M
    budgetLayers trace.stepCount budget
  have sigmaUpper : (trace.stepCount : ℝ) ≤ K.cTen⁻¹ * (M.definition71Rho : ℝ) := by
    have bound : (trace.stepCount : ℝ) ≤
        layerSelectionTotalRecollisions M.data.layers M.wellFormed.bondOrientation := by
      exact_mod_cast steps
    exact bound.trans reduction.recollisions_le
  have rootRead : rootCard (⟨M, gain⟩ : InitialGainMolecule) = M.data.layers.rootLineNumber := by
    change (M.data.layers.linesCrossingAt M.data.layers.bounds.top).card = _
    rw [LayerData.linesCrossingAt_top_eq_rootLines]
    rfl
  have emptyBudget := q97_actual_prefix_component_empty_budget_of_source_clauses
    (⟨M, gain⟩ : InitialGainMolecule) clauseB
    lifespans trace
  dsimp only at emptyBudget
  have emptyNat : GoodnessContext.emptyEndCount N.data.incidence ≤
      rootCard (⟨M, gain⟩ : InitialGainMolecule) + trace.stepCount := by
    rw [rootRead]
    omega
  have emptyUpper : (GoodnessContext.emptyEndCount N.data.incidence : ℝ) ≤
      (rootCard (⟨M, gain⟩ : InitialGainMolecule) : ℝ) + (trace.stepCount : ℝ) := by
    exact_mod_cast emptyNat
  have deltaNonnegative : 0 ≤ (d : ℝ) - 1 := by
    have dimensionReal : (2 : ℝ) ≤ d := by exact_mod_cast dimension
    linarith only [dimensionReal]
  obtain ⟨fourPositive, tenPayment, thirteenPayment⟩ := weak_power_payments d cTwo cThree cFour
    cEight K constants threePower fourPower fivePower large eightOrder eightTwo tenPower
    twelvePower twelveBound thirteenBound
  obtain ⟨sigmaPayment, rhoPayment⟩ := weak_loss_payments sNonnegative deltaNonnegative
    fourPositive (zero_lt_one.trans_le K.one_le_cTen) constants.cThirteen_pos barePaid rhoUpper
    sigmaUpper tenPayment thirteenPayment
  have nativeGain' : cFour⁻¹ * (lower.rhoThird : ℝ) ≤
      upsilon d / 2 * (goodComponentCount input next leaf : ℝ) -
        (((d : ℝ) - 1) + 1) * T.fourCount := by
    simpa only [sub_add_cancel] using nativeGain
  have componentPaid := weak_final_payment deltaNonnegative
    (Nat.cast_nonneg T.fourCount : (0 : ℝ) ≤ T.fourCount) nativeGain' emptyUpper
    sigmaPayment rhoPayment
  have goodLe : goodComponentCount input next leaf ≤ goodCount input next leaf := by
    unfold goodCount
    omega
  have totalGood := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr goodLe)
    (div_nonneg (upsilon_pos d).le (by norm_num : (0 : ℝ) ≤ 2))
  have lossNonnegative : 0 ≤ errorLoss constants.toConstants family (⟨M, gain⟩ : InitialGainMolecule) := by
    cases family with
    | regular => exact le_refl 0
    | error => exact mul_nonneg (zero_le_one.trans constants.cStar_one) (Nat.cast_nonneg _)
  refine ⟨legal, paid, classified, bad, ?_⟩
  unfold NineFiftyOne
  rw [bad]
  rw [Nat.cast_add]
  nlinarith only [componentPaid, totalGood, lossNonnegative]

/-- The original filtered-budget entry projects the same execution core once. -/
theorem q97_actual_some_weak_uniform_installed_coarse_support_nine_fifty_one_of_source_clauses
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (gain : InitialGainSet M.data)
    (lowestSource : M.data.layers.bounds.ellLo = 1)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (lifespans : M.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (one : AtomLayer M.data.layers.bounds) (trace : ODeletionPrefix M.data N.data)
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ (Finset.univ.filter
        (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)),
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom : N.data.incidence.Atom, R.index atom ≤ parameters.recollisionCap + 1)
    (ordered : ∀ first second : N.data.incidence.Atom, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first))
    (forests : ∀ layer : AtomLayer M.data.layers.bounds, layer ∈ (Finset.univ.filter
        (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)) → ∀ k : ℕ,
      N.data.incidence.IsForestIn N.wellFormed.bondOrientation
        (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩))
    (zero : ∀ layer : AtomLayer M.data.layers.bounds,
      N.data.incidence.tr129BondClosedIn (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))
          (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ∧
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)))
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel)
    (sameCutoff : sel.layerOne = AtomLayer.cast trace.bounds_eq one)
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments)
    (full : N.data.IsFull)
    (reduction : q1213OriginalReduction M K) (L : ℕ)
    (layerCap : M.data.layers.bounds.ellHi ≤ L)
    (six : 2 ≤ K.cSix)
    (fiveThin : 10 * ((L * (parameters.recollisionCap + 2) : ℕ) : ℝ) ≤ K.cFive)
    (sixGrowth : 10 * K.cFive ^ (L * (parameters.recollisionCap + 2) + 1) + 1 ≤ K.cSix)
    (sevenGrowth : 2 * K.cSix ^ (parameters.recollisionCap + 1) *
      K.cFive ^ (L * (parameters.recollisionCap + 2) + 1) ≤ K.cSeven)
    (hierarchy : (3 * (parameters.recollisionCap : ℝ) + 14) * K.cFive ≤ K.cSix)
    (cEight : ℝ) (eightOrder : K.cFive ≤ cEight) (eightTwo : 2 ≤ cEight)
    (scale : 4 * K.cSeven ^ L * K.cSix ^ (parameters.recollisionCap + 1) *
      K.cFive ^ (L * (parameters.recollisionCap + 2)) ≤ cEight)
    (tenPower : K.cTen = (cEight ^ 100) ^ 100)
    (twelvePower : K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100)
    (d : ℕ) (dimension : 2 ≤ d) (cTwo cThree cFour : ℝ)
    (threePower : cThree = cTwo ^ 100) (fourPower : cFour = cThree ^ 100)
    (fivePower : K.cFive = cFour ^ 100)
    (large : max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo)
    (constants : CombinationConstants) (twelveBound : 9 * K.cTwelve ≤ constants.cTwelve)
    (thirteenBound : 34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve ≤ constants.cThirteen)
    (gainSmall : gain.ends.card < 8 * M.definition71Rho)
    (lowerLayer : ThinLayer N.data.layers.bounds) (selected : lower.zetaD = some lowerLayer) :
    let Y := proposition1213Y R N.wellFormed.bondOrientation
      (q1213BoundaryLines N sel.boundary) sel.lineSet (some lowerLayer) sel.zetaU
    let V := N.data.incidence.definition1214LayerV N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    let G := N.data.incidence.definition1214LayerG N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    ∃ T : N.data.incidence.proposition1217Tally,
      T.start = Finset.univ ∧ T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      (T.fourCount : ℝ) ≤ 100 * K.cFive⁻¹ * (lower.rhoThird : ℝ) + (G : ℝ) ∧
      (∀ sa ∈ T.steps, N.data.incidence.PieceIsTwo sa.1 sa.2 ∨
        N.data.incidence.PieceIsThree sa.1 sa.2 ∨ N.data.incidence.PieceIsFour sa.1 sa.2 ∨
        N.data.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      q1215SingletonsOn N.data.incidence T.steps V ∧
      (∀ {family : Family} (originalD : M.data.incidence.SplittingData d)
        (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) family d originalD.eps),
      let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace
        (R.atomsThinIcc lowerLayer sel.zetaU) originalD
      ∀ (partMeasurable : ∀ code : Fin splitting.numCases,
          MeasurableSet {state | splitting.Part code state})
        (phases : Fin splitting.numCases → CutStaged d (.leaf N.data N.wellFormed))
        (code : Fin splitting.numCases) (_phaseLeaf : phases code = .leaf)
        (branch : (CutStaged.normalize (phases code)).Branch),
      let word := actualNonweakProfileAssembledWord gain input.full trace splitting partMeasurable phases
      let originalLeaf := actualNonweakProfileAssembledLeaf gain input.full trace splitting
        partMeasurable phases code branch
      (∀ x ∈ input.support ∩ originalCell input word originalLeaf,
        q97ActualProfileWeakDominance (parameters := parameters) trace R sel lower lowerLayer
          originalD cTwo cThree
          (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full x)) →
      (input.support ∩ originalCell input word originalLeaf).Nonempty →
      ∃ x ∈ input.support ∩ originalCell input word originalLeaf,
        q97ActualProfileWeakDominance (parameters := parameters) trace R sel lower lowerLayer
          originalD cTwo cThree
          (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full x) ∧
      ∀ (replacements : ∀ old : Leaf word,
          Option (word.target old.1).incidence.proposition1217Tally)
        (_wholeReplacements : ∀ old tally, replacements old = some tally → tally.start = Finset.univ)
        (leaf : Leaf (actualLeafWeakWitnessWord input word originalD replacements))
        (_sameOld : actualLeafWeakWitnessOldLeaf input word originalD replacements leaf = originalLeaf)
        (_replaced : replacements originalLeaf = some T),
      let next := actualLeafWeakWitnessWord input word originalD replacements
      leaf.2.Legal (initialState (next.target leaf.1)) ∧
        GainPaidOnce (epsilon := originalD.eps) next leaf ∧ Classified input next leaf ∧
        badCount next leaf = T.fourCount + GoodnessContext.emptyEndCount N.data.incidence ∧
        NineFiftyOne constants.toConstants input next leaf) := by
  exact q97_actual_some_weak_uniform_installed_coarse_support_nine_fifty_one_of_source_clauses_with_budget_layers (parameters := parameters) M N gain
    lowestSource clauseB sourceForests lifespans one
    (Finset.univ.filter (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val))
    trace budget R empty cap ordered forests zero positive (K := K) sel lower sameCutoff
    regular noTwo full reduction L layerCap six fiveThin sixGrowth sevenGrowth hierarchy
    cEight eightOrder eightTwo scale tenPower twelvePower d dimension cTwo cThree cFour
    threePower fourPower fivePower large constants twelveBound thirteenBound gainSmall lowerLayer selected

/-- The previous nonempty-fine-cell entry is the same core's projection;
its actual point proves nonemptiness of the original coarse support. -/
theorem q97_actual_some_weak_uniform_installed_nine_fifty_one_of_source_clauses
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (gain : InitialGainSet M.data)
    (lowestSource : M.data.layers.bounds.ellLo = 1)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (lifespans : M.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (one : AtomLayer M.data.layers.bounds) (trace : ODeletionPrefix M.data N.data)
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ (Finset.univ.filter
        (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)),
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom : N.data.incidence.Atom, R.index atom ≤ parameters.recollisionCap + 1)
    (ordered : ∀ first second : N.data.incidence.Atom, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first))
    (forests : ∀ layer : AtomLayer M.data.layers.bounds, layer ∈ (Finset.univ.filter
        (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)) → ∀ k : ℕ,
      N.data.incidence.IsForestIn N.wellFormed.bondOrientation
        (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩))
    (zero : ∀ layer : AtomLayer M.data.layers.bounds,
      N.data.incidence.tr129BondClosedIn (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))
          (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ∧
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)))
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel)
    (sameCutoff : sel.layerOne = AtomLayer.cast trace.bounds_eq one)
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments)
    (full : N.data.IsFull)
    (reduction : q1213OriginalReduction M K) (L : ℕ)
    (layerCap : M.data.layers.bounds.ellHi ≤ L)
    (six : 2 ≤ K.cSix)
    (fiveThin : 10 * ((L * (parameters.recollisionCap + 2) : ℕ) : ℝ) ≤ K.cFive)
    (sixGrowth : 10 * K.cFive ^ (L * (parameters.recollisionCap + 2) + 1) + 1 ≤ K.cSix)
    (sevenGrowth : 2 * K.cSix ^ (parameters.recollisionCap + 1) *
      K.cFive ^ (L * (parameters.recollisionCap + 2) + 1) ≤ K.cSeven)
    (hierarchy : (3 * (parameters.recollisionCap : ℝ) + 14) * K.cFive ≤ K.cSix)
    (cEight : ℝ) (eightOrder : K.cFive ≤ cEight) (eightTwo : 2 ≤ cEight)
    (scale : 4 * K.cSeven ^ L * K.cSix ^ (parameters.recollisionCap + 1) *
      K.cFive ^ (L * (parameters.recollisionCap + 2)) ≤ cEight)
    (tenPower : K.cTen = (cEight ^ 100) ^ 100)
    (twelvePower : K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100)
    (d : ℕ) (dimension : 2 ≤ d) (cTwo cThree cFour : ℝ)
    (threePower : cThree = cTwo ^ 100) (fourPower : cFour = cThree ^ 100)
    (fivePower : K.cFive = cFour ^ 100)
    (large : max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo)
    (constants : CombinationConstants) (twelveBound : 9 * K.cTwelve ≤ constants.cTwelve)
    (thirteenBound : 34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve ≤ constants.cThirteen)
    (gainSmall : gain.ends.card < 8 * M.definition71Rho)
    (lowerLayer : ThinLayer N.data.layers.bounds) (selected : lower.zetaD = some lowerLayer) :
    let Y := proposition1213Y R N.wellFormed.bondOrientation
      (q1213BoundaryLines N sel.boundary) sel.lineSet (some lowerLayer) sel.zetaU
    let V := N.data.incidence.definition1214LayerV N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    let G := N.data.incidence.definition1214LayerG N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    ∃ T : N.data.incidence.proposition1217Tally,
      T.start = Finset.univ ∧ T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      (T.fourCount : ℝ) ≤ 100 * K.cFive⁻¹ * (lower.rhoThird : ℝ) + (G : ℝ) ∧
      (∀ sa ∈ T.steps, N.data.incidence.PieceIsTwo sa.1 sa.2 ∨
        N.data.incidence.PieceIsThree sa.1 sa.2 ∨ N.data.incidence.PieceIsFour sa.1 sa.2 ∨
        N.data.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      q1215SingletonsOn N.data.incidence T.steps V ∧
      (∀ {family : Family} (originalD : M.data.incidence.SplittingData d)
        (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) family d originalD.eps),
      let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace
        (R.atomsThinIcc lowerLayer sel.zetaU) originalD
      ∀ (partMeasurable : ∀ code : Fin splitting.numCases,
          MeasurableSet {state | splitting.Part code state})
        (phases : Fin splitting.numCases → CutStaged d (.leaf N.data N.wellFormed))
        (code : Fin splitting.numCases) (_phaseLeaf : phases code = .leaf)
        (branch : (CutStaged.normalize (phases code)).Branch),
      let word := actualNonweakProfileAssembledWord gain input.full trace splitting partMeasurable phases
      let originalLeaf := actualNonweakProfileAssembledLeaf gain input.full trace splitting
        partMeasurable phases code branch
      (∀ x ∈ input.support ∩ originalCell input word originalLeaf,
        q97ActualProfileWeakDominance (parameters := parameters) trace R sel lower lowerLayer
          originalD cTwo cThree
          (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full x)) →
      ∀ (replacements : ∀ old : Leaf word,
          Option (word.target old.1).incidence.proposition1217Tally)
        (_wholeReplacements : ∀ old tally, replacements old = some tally → tally.start = Finset.univ)
        (leaf : Leaf (actualLeafWeakWitnessWord input word originalD replacements))
        (_sameOld : actualLeafWeakWitnessOldLeaf input word originalD replacements leaf = originalLeaf)
        (_replaced : replacements originalLeaf = some T),
      let next := actualLeafWeakWitnessWord input word originalD replacements
      let ctx := goodnessContext input next leaf
      ctx.restriction.Nonempty →
        leaf.2.Legal (initialState (next.target leaf.1)) ∧
        GainPaidOnce (epsilon := originalD.eps) next leaf ∧ Classified input next leaf ∧
        badCount next leaf = T.fourCount + GoodnessContext.emptyEndCount N.data.incidence ∧
        NineFiftyOne constants.toConstants input next leaf) := by
  intro Y V G
  obtain ⟨T, whole, noB, no44, four, shapes, singletons, packet⟩ :=
    q97_actual_some_weak_uniform_installed_coarse_support_nine_fifty_one_of_source_clauses
      M N gain lowestSource clauseB sourceForests lifespans one trace budget R empty cap ordered forests
      zero positive sel lower sameCutoff regular noTwo full reduction L layerCap six fiveThin sixGrowth
      sevenGrowth hierarchy cEight eightOrder eightTwo scale tenPower twelvePower d dimension cTwo
      cThree cFour threePower fourPower fivePower large constants twelveBound thirteenBound
      gainSmall lowerLayer selected
  refine ⟨T, whole, noB, no44, four, shapes, singletons, ?_⟩
  intro family originalD input splitting partMeasurable phases code phaseLeaf branch word originalLeaf
    dominance replacements wholeReplacements leaf sameOld replaced next ctx present
  obtain ⟨point, pointMember⟩ := present
  obtain ⟨_raw, context⟩ := actual_leaf_weak_witness_word_replaced_context input word originalD
    replacements leaf T (by rw [sameOld]; exact replaced)
  rw [sameOld] at context
  dsimp only [ctx, next] at pointMember
  erw [context] at pointMember
  obtain ⟨_current, ⟨x, member, _currentRead⟩, _pointRead⟩ := pointMember.1
  obtain ⟨_coarsePoint, _coarseMember, _weak, leaves⟩ :=
    packet originalD input partMeasurable phases code phaseLeaf branch dominance ⟨x, member⟩
  exact leaves replacements wholeReplacements leaf sameOld replaced

/-- Legacy bounded-error entry projects the SAME natural-family tally once. -/
theorem q97_actual_some_weak_uniform_installed_nine_fifty_one
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFErrorRepresentativeBounded parameters)
    (one : AtomLayer M.data.layers.bounds) (trace : ODeletionPrefix M.data N.data)
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ (Finset.univ.filter
        (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)),
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom : N.data.incidence.Atom, R.index atom ≤ parameters.recollisionCap + 1)
    (ordered : ∀ first second : N.data.incidence.Atom, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first))
    (forests : ∀ layer : AtomLayer M.data.layers.bounds, layer ∈ (Finset.univ.filter
        (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)) → ∀ k : ℕ,
      N.data.incidence.IsForestIn N.wellFormed.bondOrientation
        (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩))
    (zero : ∀ layer : AtomLayer M.data.layers.bounds,
      N.data.incidence.tr129BondClosedIn (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))
          (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ∧
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)))
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel)
    (sameCutoff : sel.layerOne = AtomLayer.cast trace.bounds_eq one)
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments)
    (full : N.data.IsFull)
    (reduction : q1213OriginalReduction M K) (L : ℕ)
    (layerCap : M.data.layers.bounds.ellHi ≤ L)
    (six : 2 ≤ K.cSix)
    (fiveThin : 10 * ((L * (parameters.recollisionCap + 2) : ℕ) : ℝ) ≤ K.cFive)
    (sixGrowth : 10 * K.cFive ^ (L * (parameters.recollisionCap + 2) + 1) + 1 ≤ K.cSix)
    (sevenGrowth : 2 * K.cSix ^ (parameters.recollisionCap + 1) *
      K.cFive ^ (L * (parameters.recollisionCap + 2) + 1) ≤ K.cSeven)
    (hierarchy : (3 * (parameters.recollisionCap : ℝ) + 14) * K.cFive ≤ K.cSix)
    (cEight : ℝ) (eightOrder : K.cFive ≤ cEight) (eightTwo : 2 ≤ cEight)
    (scale : 4 * K.cSeven ^ L * K.cSix ^ (parameters.recollisionCap + 1) *
      K.cFive ^ (L * (parameters.recollisionCap + 2)) ≤ cEight)
    (tenPower : K.cTen = (cEight ^ 100) ^ 100)
    (twelvePower : K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100)
    (d : ℕ) (dimension : 2 ≤ d) (cTwo cThree cFour : ℝ)
    (threePower : cThree = cTwo ^ 100) (fourPower : cFour = cThree ^ 100)
    (fivePower : K.cFive = cFour ^ 100)
    (large : max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo)
    (constants : CombinationConstants) (twelveBound : 9 * K.cTwelve ≤ constants.cTwelve)
    (thirteenBound : 34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve ≤ constants.cThirteen)
    (gainSmall : gain.ends.card < 8 * M.definition71Rho)
    (lowerLayer : ThinLayer N.data.layers.bounds) (selected : lower.zetaD = some lowerLayer) :
    let Y := proposition1213Y R N.wellFormed.bondOrientation
      (q1213BoundaryLines N sel.boundary) sel.lineSet (some lowerLayer) sel.zetaU
    let V := N.data.incidence.definition1214LayerV N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    let G := N.data.incidence.definition1214LayerG N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    ∃ T : N.data.incidence.proposition1217Tally,
      T.start = Finset.univ ∧ T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      (T.fourCount : ℝ) ≤ 100 * K.cFive⁻¹ * (lower.rhoThird : ℝ) + (G : ℝ) ∧
      (∀ sa ∈ T.steps, N.data.incidence.PieceIsTwo sa.1 sa.2 ∨
        N.data.incidence.PieceIsThree sa.1 sa.2 ∨ N.data.incidence.PieceIsFour sa.1 sa.2 ∨
        N.data.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      q1215SingletonsOn N.data.incidence T.steps V ∧
      (∀ (originalD : M.data.incidence.SplittingData d)
        (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) .error d originalD.eps),
      let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace
        (R.atomsThinIcc lowerLayer sel.zetaU) originalD
      ∀ (partMeasurable : ∀ code : Fin splitting.numCases,
          MeasurableSet {state | splitting.Part code state})
        (phases : Fin splitting.numCases → CutStaged d (.leaf N.data N.wellFormed))
        (code : Fin splitting.numCases) (_phaseLeaf : phases code = .leaf)
        (branch : (CutStaged.normalize (phases code)).Branch),
      let word := actualNonweakProfileAssembledWord gain input.full trace splitting partMeasurable phases
      let originalLeaf := actualNonweakProfileAssembledLeaf gain input.full trace splitting
        partMeasurable phases code branch
      (∀ x ∈ input.support ∩ originalCell input word originalLeaf,
        q97ActualProfileWeakDominance (parameters := parameters) trace R sel lower lowerLayer
          originalD cTwo cThree
          (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full x)) →
      ∀ (replacements : ∀ old : Leaf word,
          Option (word.target old.1).incidence.proposition1217Tally)
        (_wholeReplacements : ∀ old tally, replacements old = some tally → tally.start = Finset.univ)
        (leaf : Leaf (actualLeafWeakWitnessWord input word originalD replacements))
        (_sameOld : actualLeafWeakWitnessOldLeaf input word originalD replacements leaf = originalLeaf)
        (_replaced : replacements originalLeaf = some T),
      let next := actualLeafWeakWitnessWord input word originalD replacements
      let ctx := goodnessContext input next leaf
      ctx.restriction.Nonempty →
        leaf.2.Legal (initialState (next.target leaf.1)) ∧
        GainPaidOnce (epsilon := originalD.eps) next leaf ∧ Classified input next leaf ∧
        badCount next leaf = T.fourCount + GoodnessContext.emptyEndCount N.data.incidence ∧
        NineFiftyOne constants.toConstants input next leaf) := by
  intro Y V G
  obtain ⟨T, whole, noB, no44, four, shapes, singletons, physical⟩ :=
    q97_actual_some_weak_uniform_installed_nine_fifty_one_of_source_clauses M N gain member.1.1
      (fun layer => member.1.2.2.2.2.2.1 layer)
      (fun layer => member.1.2.2.2.2.2.2.1.1 layer) member.1.2.2.1 one trace budget R empty cap
      ordered forests zero positive sel lower sameCutoff regular noTwo full reduction L layerCap
      six fiveThin sixGrowth sevenGrowth hierarchy cEight eightOrder eightTwo scale tenPower
      twelvePower d dimension cTwo cThree cFour threePower fourPower fivePower large constants
      twelveBound thirteenBound gainSmall lowerLayer selected
  refine ⟨T, whole, noB, no44, four, shapes, singletons, ?_⟩
  intro originalD input
  exact physical originalD input

end Proposition97Qualified

namespace Proposition97Qualified

/-- The already selected common powers also pay the doubled static
prefix reserve. This is a scalar consequence of the same C2/C4/C8/Ten
certificate; it makes no additional constant or execution choice. -/
private theorem empty_prefix_power_payment (d : ℕ) (cTwo cThree cFour cEight : ℝ)
    (K : LayerSelectionConstants)
    (threePower : cThree = cTwo ^ 100) (fourPower : cFour = cThree ^ 100)
    (fivePower : K.cFive = cFour ^ 100)
    (large : max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo)
    (eightOrder : K.cFive ≤ cEight) (eightTwo : 2 ≤ cEight)
    (tenPower : K.cTen = (cEight ^ 100) ^ 100) :
    0 < cFour ∧ 4 * ((d : ℝ) - 1) * cEight * cFour ≤ K.cTen := by
  have two : 2 ≤ cTwo := (le_max_left _ _).trans large
  have twoOne : 1 ≤ cTwo := by linarith only [two]
  have twoPositive : 0 < cTwo := by linarith only [two]
  have threeOne : 1 ≤ cThree := by
    rw [threePower]
    exact one_le_pow₀ twoOne
  have fourOne : 1 ≤ cFour := by
    rw [fourPower]
    exact one_le_pow₀ threeOne
  have twoThree : cTwo ≤ cThree := by
    rw [threePower]
    exact le_self_pow₀ twoOne (by norm_num)
  have threeFour : cThree ≤ cFour := by
    rw [fourPower]
    exact le_self_pow₀ threeOne (by norm_num)
  have fourFive : cFour ≤ K.cFive := by
    rw [fivePower]
    exact le_self_pow₀ fourOne (by norm_num)
  have fourEight := fourFive.trans eightOrder
  have twoEight := twoThree.trans (threeFour.trans fourEight)
  have uPositive := upsilon_pos d
  have uSmall := upsilon_lt_one d
  have uSquare : upsilon d ^ 2 ≤ 1 := by nlinarith only [uPositive, uSmall]
  have uCube := mul_le_mul_of_nonneg_left uSquare uPositive.le
  have denominatorPositive : 0 < upsilon d ^ 3 / 512 := by positivity
  have denominatorSmall : upsilon d ^ 3 / 512 ≤ 1 := by
    nlinarith only [uCube, uSmall]
  have baseBound : 2 + 11 * (d : ℝ) ≤ cTwo * (upsilon d ^ 3 / 512) :=
    (div_le_iff₀ denominatorPositive).mp ((le_max_right _ _).trans large)
  have baseUpper := mul_le_mul_of_nonneg_left denominatorSmall twoPositive.le
  have dimensionNonnegative : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have debtEight : (d : ℝ) - 1 ≤ cEight := by
    nlinarith only [baseBound, baseUpper, dimensionNonnegative, twoEight]
  have eightOne : 1 ≤ cEight := by linarith only [eightTwo]
  have eightNonnegative : 0 ≤ cEight := zero_le_one.trans eightOne
  have cubic : ((d : ℝ) - 1) * cEight * cFour ≤ cEight ^ 3 := by
    have first := mul_le_mul_of_nonneg_right debtEight eightNonnegative
    have second := mul_le_mul first fourEight (zero_le_one.trans fourOne)
      (mul_nonneg eightNonnegative eightNonnegative)
    nlinarith only [second]
  have square : (4 : ℝ) ≤ cEight ^ 2 := by nlinarith only [eightTwo]
  have fifth : 4 * cEight ^ 3 ≤ cEight ^ 5 := by
    have multiplied := mul_le_mul_of_nonneg_right square (pow_nonneg eightNonnegative 3)
    nlinarith only [multiplied]
  have fifthTen : cEight ^ 5 ≤ K.cTen := by
    rw [tenPower, ← pow_mul]
    exact pow_le_pow_right₀ eightOne (by norm_num)
  refine ⟨zero_lt_one.trans_le fourOne, ?_⟩
  nlinarith only [cubic, fifth, fifthTen]

/-- Select one D-free complete static tally and retain its empty-context
classification and paid raw score before every physical datum and phase.
Both installed readers below project this same packet; there is one
source algorithm and one prefix/root/EMPTY payment body. -/
private theorem empty_selected_source_packet
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (gain : InitialGainSet M.data)
    (lowestSource : M.data.layers.bounds.ellLo = 1)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (lifespans : M.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (trace : ODeletionPrefix M.data N.data)
    (selectedLayers : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ selectedLayers,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments)
    (full : N.data.IsFull) (R : N.data.layers.Refinement)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (zeroFiber : ∀ layer : AtomLayer M.data.layers.bounds,
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)))
    (empty : R.deleted = ∅)
    (parent : ∀ first second, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first))
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (K : LayerSelectionConstants) (reduction : q1213OriginalReduction M K)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel) (seven : 2 ≤ K.cSeven)
    (numericConstants : b1213ConstantRelations K (q1213BoundaryIndex sel.boundary + 1)
      sel.thinIndex lower.exponent parameters.recollisionCap)
    (thinConstants : C1215Constants N.data.layers.bounds parameters.recollisionCap K)
    (lowerLayer : ThinLayer N.data.layers.bounds) (selected : lower.zetaD = some lowerLayer)
    (forestUpper : N.data.incidence.IsForestIn N.wellFormed.bondOrientation (R.atomsAtThin sel.zetaU))
    (forestLower : N.data.incidence.IsForestIn N.wellFormed.bondOrientation (R.atomsAtThin lowerLayer))
    (L : ℕ) (layerCap : M.data.layers.bounds.ellHi ≤ L) (six : 2 ≤ K.cSix)
    (cEight : ℝ) (eightOrder : K.cFive ≤ cEight) (eightTwo : 2 ≤ cEight)
    (scale : 4 * K.cSeven ^ L * K.cSix ^ (parameters.recollisionCap + 1) *
      K.cFive ^ (L * (parameters.recollisionCap + 2)) ≤ cEight)
    (tenPower : K.cTen = (cEight ^ 100) ^ 100)
    (twelvePower : K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100)
    (d : ℕ) (dimension : 2 ≤ d) (cTwo : ℝ)
    (fivePower : K.cFive = (((cTwo ^ (100 : ℕ)) ^ (100 : ℕ)) ^ (100 : ℕ)))
    (large : max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)))
      (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
        (upsilon d / 2 * (upsilon d ^ 2 / 10000000))))
        (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo)
    (constants : CombinationConstants) (twelveBound : 9 * K.cTwelve ≤ constants.cTwelve)
    (thirteenBound : 34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve ≤ constants.cThirteen)
    (gainSmall : gain.ends.card < 8 * M.definition71Rho) :
    ∃ T : N.data.incidence.proposition1217Tally,
      T.start = Finset.univ ∧ T.fortyFourCount = 0 ∧
      (∀ sa ∈ T.steps, N.data.incidence.PieceIsTwo sa.1 sa.2 ∨
        N.data.incidence.PieceIsThree sa.1 sa.2 ∨ N.data.incidence.PieceIsFour sa.1 sa.2 ∨
        N.data.incidence.PieceIsThirtyThree sa.1 sa.2) ∧
      (∀ ctx : GoodnessContext d N.data.incidence, ctx.restriction = ∅ →
        ctx.OnlyGoodNormalBad (q1217TallyComponents T) ∧
        constants.cThirteen⁻¹ * ((⟨M, gain⟩ : InitialGainMolecule).definition71Rho : ℝ) ≤
          upsilon d / 2 * (ctx.goodCount (q1217TallyComponents T) : ℝ) +
            ((d : ℝ) - 1) * ((rootCard (⟨M, gain⟩ : InitialGainMolecule) : ℝ) -
              (GoodnessContext.badCount (q1217TallyComponents T) : ℝ)) ∧
        GoodnessContext.badCount (q1217TallyComponents T) =
          T.fourCount + GoodnessContext.emptyEndCount N.data.incidence) := by
  let cThree := cTwo ^ (100 : ℕ)
  let cFour := cThree ^ (100 : ℕ)
  obtain ⟨_thin, _inner, _outer, _P, _outside, T, _lower, _upper, _third,
    _innerStart, _outerStart, _pStart, _pEnd, _pSteps, _outsideStart, _outsideSteps,
    _outsideNoB, _outsideNo44, _outsideBudget, whole, _steps, _keptPrefix, no44,
    _four, _pairs, shapes, _rawGain, analytic, _pairB, _operation⟩ :=
    q97_actual_empty_original_static_tally_of_source_clauses M N lowestSource clauseB
      sourceForests trace selectedLayers budget regular noTwo full R positive zeroFiber empty
      parent closed K reduction cap sel lower seven numericConstants thinConstants lowerLayer
      selected forestUpper forestLower d cTwo fivePower large
  have commonLarge : max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo :=
    (le_max_left _ _).trans large
  have twoLarge : 2 ≤ cTwo := (le_max_left _ _).trans commonLarge
  obtain ⟨fourPositive, tenPayment⟩ := empty_prefix_power_payment d cTwo cThree cFour cEight K
    rfl rfl fivePower commonLarge eightOrder eightTwo tenPower
  have thirteenPayment := q97_actual_selected_common_empty_late_payment d cTwo cThree cFour
    cEight K constants twoLarge rfl rfl fivePower eightTwo eightOrder twelvePower
    twelveBound thirteenBound
  have sNonnegative : (0 : ℝ) ≤ lower.rhoThird := Nat.cast_nonneg _
  have lowest : N.data.layers.bounds.ellLo = 1 := trace.bounds_eq ▸ lowestSource
  have currentCap : N.data.layers.bounds.ellHi ≤ L := by rwa [← trace.bounds_eq]
  have actualScale := (q1213_half_scale_uniform lowest L currentCap sel lower).trans scale
  have bareUpper := q1213_half_original_density lower six
  rw [q1213_actual_prefix_original_rho M N trace sourceForests] at bareUpper
  have barePaid : (M.definition71Rho : ℝ) ≤ cEight * (lower.rhoThird : ℝ) :=
    bareUpper.trans (mul_le_mul_of_nonneg_right actualScale sNonnegative)
  have rhoUpper : ((⟨M, gain⟩ : InitialGainMolecule).definition71Rho : ℝ) ≤
      9 * (M.definition71Rho : ℝ) := by
    rw [InitialGainMolecule.definition71Rho_eq, Nat.cast_add]
    exact_mod_cast (show M.definition71Rho + gain.ends.card ≤ 9 * M.definition71Rho by omega)
  have steps := selected_steps_le_total M selectedLayers trace.stepCount budget
  have sigmaUpper : (trace.stepCount : ℝ) ≤ K.cTen⁻¹ * (M.definition71Rho : ℝ) := by
    have bound : (trace.stepCount : ℝ) ≤
        layerSelectionTotalRecollisions M.data.layers M.wellFormed.bondOrientation := by
      exact_mod_cast steps
    exact bound.trans reduction.recollisions_le
  have rootRead : rootCard (⟨M, gain⟩ : InitialGainMolecule) = M.data.layers.rootLineNumber := by
    change (M.data.layers.linesCrossingAt M.data.layers.bounds.top).card = _
    rw [LayerData.linesCrossingAt_top_eq_rootLines]
    rfl
  have emptyBudget := q97_actual_prefix_component_empty_budget_of_source_clauses
    (⟨M, gain⟩ : InitialGainMolecule) clauseB lifespans trace
  dsimp only at emptyBudget
  have emptyNat : GoodnessContext.emptyEndCount N.data.incidence ≤
      rootCard (⟨M, gain⟩ : InitialGainMolecule) + trace.stepCount := by
    rw [rootRead]
    omega
  have emptyUpper : (GoodnessContext.emptyEndCount N.data.incidence : ℝ) ≤
      (rootCard (⟨M, gain⟩ : InitialGainMolecule) : ℝ) + (trace.stepCount : ℝ) := by
    exact_mod_cast emptyNat
  have deltaNonnegative : 0 ≤ (d : ℝ) - 1 := by
    have dimensionReal : (2 : ℝ) ≤ d := by exact_mod_cast dimension
    linarith only [dimensionReal]
  have doubleTen : 2 * ((d : ℝ) - 1) * cEight * (2 * cFour) ≤ K.cTen := by
    nlinarith only [tenPayment]
  have doubleThirteen : 18 * cEight * (2 * cFour) ≤ constants.cThirteen := by
    nlinarith only [thirteenPayment]
  obtain ⟨sigmaPayment, rhoPayment⟩ := weak_loss_payments sNonnegative deltaNonnegative
    (mul_pos (by norm_num : (0 : ℝ) < 2) fourPositive)
    (zero_lt_one.trans_le K.one_le_cTen) constants.cThirteen_pos barePaid rhoUpper
    sigmaUpper doubleTen doubleThirteen
  have rate : (2 * cFour)⁻¹ * (lower.rhoThird : ℝ) / 2 =
      (1 / 2 * cFour⁻¹ * (lower.rhoThird : ℝ)) / 2 := by
    rw [mul_inv_rev]
    ring
  rw [rate] at sigmaPayment rhoPayment
  refine ⟨T, whole, no44, shapes, ?_⟩
  intro ctx blank
  obtain ⟨oldClass, nativeGain, _fourRead⟩ := analytic ctx blank
  have rawGain : 1 / 2 * cFour⁻¹ * (lower.rhoThird : ℝ) ≤
      upsilon d / 2 * (ctx.goodCount (q1217TallyComponents T) : ℝ) -
        (((d : ℝ) - 1) + 1) * T.fourCount := by
    unfold proposition1217Gain at nativeGain
    simpa only [sub_add_cancel] using nativeGain
  have componentPaid := weak_final_payment deltaNonnegative
    (Nat.cast_nonneg T.fourCount : (0 : ℝ) ≤ T.fourCount) rawGain emptyUpper
    sigmaPayment rhoPayment
  have four := q1217_actual_tally_context_four_count N.wellFormed.linePathWellFormed
    N.wellFormed.parentAcyclic regular T
  have bad : GoodnessContext.badCount (q1217TallyComponents T) =
      T.fourCount + GoodnessContext.emptyEndCount N.data.incidence := by
    simp only [GoodnessContext.badCount, four]
  refine ⟨oldClass, ?_, bad⟩
  rw [bad, Nat.cast_add]
  exact componentPaid


/-- A genuine empty original coarse cell is replaced by the one
complete static tally selected before all physical data. The actual fine
restriction is proved empty through its original chart and prefix image;
no native profile envelope is declared empty, and no weak guard or
physical point is introduced. The original EMPTY and prefix debt are paid
from the same selected common constants. Raw B is permitted on this empty
restriction, which is sufficient for the final lower-no-weak export. -/
theorem q97_actual_some_empty_uniform_installed_nine_fifty_one_of_source_clauses
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (gain : InitialGainSet M.data)
    (lowestSource : M.data.layers.bounds.ellLo = 1)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (lifespans : M.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (trace : ODeletionPrefix M.data N.data)
    (selectedLayers : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ selectedLayers,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments)
    (full : N.data.IsFull) (R : N.data.layers.Refinement)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (zeroFiber : ∀ layer : AtomLayer M.data.layers.bounds,
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)))
    (empty : R.deleted = ∅)
    (parent : ∀ first second, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first))
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (K : LayerSelectionConstants) (reduction : q1213OriginalReduction M K)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel) (seven : 2 ≤ K.cSeven)
    (numericConstants : b1213ConstantRelations K (q1213BoundaryIndex sel.boundary + 1)
      sel.thinIndex lower.exponent parameters.recollisionCap)
    (thinConstants : C1215Constants N.data.layers.bounds parameters.recollisionCap K)
    (lowerLayer : ThinLayer N.data.layers.bounds) (selected : lower.zetaD = some lowerLayer)
    (forestUpper : N.data.incidence.IsForestIn N.wellFormed.bondOrientation (R.atomsAtThin sel.zetaU))
    (forestLower : N.data.incidence.IsForestIn N.wellFormed.bondOrientation (R.atomsAtThin lowerLayer))
    (L : ℕ) (layerCap : M.data.layers.bounds.ellHi ≤ L) (six : 2 ≤ K.cSix)
    (cEight : ℝ) (eightOrder : K.cFive ≤ cEight) (eightTwo : 2 ≤ cEight)
    (scale : 4 * K.cSeven ^ L * K.cSix ^ (parameters.recollisionCap + 1) *
      K.cFive ^ (L * (parameters.recollisionCap + 2)) ≤ cEight)
    (tenPower : K.cTen = (cEight ^ 100) ^ 100)
    (twelvePower : K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100)
    (d : ℕ) (dimension : 2 ≤ d) (cTwo : ℝ)
    (fivePower : K.cFive = (((cTwo ^ (100 : ℕ)) ^ (100 : ℕ)) ^ (100 : ℕ)))
    (large : max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)))
      (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
        (upsilon d / 2 * (upsilon d ^ 2 / 10000000))))
        (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo)
    (constants : CombinationConstants) (twelveBound : 9 * K.cTwelve ≤ constants.cTwelve)
    (thirteenBound : 34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve ≤ constants.cThirteen)
    (gainSmall : gain.ends.card < 8 * M.definition71Rho) :
    ∃ T : N.data.incidence.proposition1217Tally,
      T.start = Finset.univ ∧ T.fortyFourCount = 0 ∧
      (∀ sa ∈ T.steps, N.data.incidence.PieceIsTwo sa.1 sa.2 ∨
        N.data.incidence.PieceIsThree sa.1 sa.2 ∨ N.data.incidence.PieceIsFour sa.1 sa.2 ∨
        N.data.incidence.PieceIsThirtyThree sa.1 sa.2) ∧
      (∀ {family : Family} (originalD : M.data.incidence.SplittingData d)
        (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) family d originalD.eps),
      let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace
        (R.atomsThinIcc lowerLayer sel.zetaU) originalD
      ∀ (partMeasurable : ∀ code : Fin splitting.numCases,
          MeasurableSet {state | splitting.Part code state})
        (phases : Fin splitting.numCases → CutStaged d (.leaf N.data N.wellFormed))
        (code : Fin splitting.numCases)
        (branch : (CutStaged.normalize (phases code)).Branch),
      let word := actualNonweakProfileAssembledWord gain input.full trace splitting partMeasurable phases
      let originalLeaf := actualNonweakProfileAssembledLeaf gain input.full trace splitting
        partMeasurable phases code branch
      input.support ∩ originalCell input word originalLeaf = ∅ →
      ∀ (replacements : ∀ old : Leaf word,
          Option (word.target old.1).incidence.proposition1217Tally)
        (_wholeReplacements : ∀ old tally, replacements old = some tally → tally.start = Finset.univ)
        (leaf : Leaf (actualLeafWeakWitnessWord input word originalD replacements))
        (_sameOld : actualLeafWeakWitnessOldLeaf input word originalD replacements leaf = originalLeaf)
        (_replaced : replacements originalLeaf = some T),
      let next := actualLeafWeakWitnessWord input word originalD replacements
      let ctx := goodnessContext input next leaf
      ctx.restriction = ∅ ∧ leaf.2.Legal (initialState (next.target leaf.1)) ∧
        GainPaidOnce (epsilon := originalD.eps) next leaf ∧ Classified input next leaf ∧
        badCount next leaf = T.fourCount + GoodnessContext.emptyEndCount N.data.incidence ∧
        NineFiftyOne constants.toConstants input next leaf) := by
  obtain ⟨T, whole, no44, shapes, packet⟩ := empty_selected_source_packet
    M N gain lowestSource clauseB sourceForests lifespans trace selectedLayers budget
    regular noTwo full R positive zeroFiber empty parent closed K reduction cap sel lower seven
    numericConstants thinConstants lowerLayer selected forestUpper forestLower L layerCap six
    cEight eightOrder eightTwo scale tenPower twelvePower d dimension cTwo fivePower large
    constants twelveBound thirteenBound gainSmall
  refine ⟨T, whole, no44, shapes, ?_⟩
  intro family originalD input splitting partMeasurable phases code branch word originalLeaf
    supportEmpty replacements wholeReplacements leaf sameOld replaced next ctx
  have oldLegal : ∀ old : Leaf word, old.2.Legal (initialState (word.target old.1)) := by
    rintro ⟨first, second⟩
    cases first with
    | split other rest =>
      cases rest
      have legal := actual_cut_staged_initial_legal N.data N.wellFormed d (phases other)
        (CutStaged.ofBranch (phases other) second)
      rw [CutStaged.toBranch_ofBranch] at legal
      exact legal
  have actual := actual_leaf_weak_witness_word_readback input word originalD replacements
    oldLegal wholeReplacements leaf
  have output : outputMolecule next leaf = q1217TallyComponents T := by
    have output := actual.2.2.2.2
    rw [sameOld, replaced] at output
    exact output
  obtain ⟨raw, context⟩ := actual_leaf_weak_witness_word_replaced_context input word originalD
    replacements leaf T (by rw [sameOld]; exact replaced)
  rw [sameOld] at context
  have oldBlank : (goodnessContext input word originalLeaf).restriction = ∅ := by
    change definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      ((word.trace originalLeaf.1).target_isFull input.full) ''
        (stageMap (word.trace originalLeaf.1) input.full ''
          (input.support ∩ originalCell input word originalLeaf)) = ∅
    rw [supportEmpty, Set.image_empty, Set.image_empty]
  have blank : ctx.restriction = ∅ := by
    change (goodnessContext input next leaf).restriction = ∅
    rw [context]
    change (goodnessContext input word originalLeaf).restriction ∩ Branch.cells raw = ∅
    rw [oldBlank, Set.empty_inter]
  obtain ⟨oldClass, credit, rawBad⟩ := packet ctx blank
  have classification : Classified input next leaf := by
    change ∀ (i : ℕ) (X : N.data.incidence.CutComponent),
      (outputMolecule next leaf)[i]? = some X →
        InitialGainGoodness.Component.IsGood (data := N.data) (inheritedGain next leaf) ctx
          ((outputMolecule next leaf).take i) X ∨
        InitialGainGoodness.Component.IsNormal (data := N.data) (inheritedGain next leaf) ctx
          ((outputMolecule next leaf).take i) X ∨
        GoodnessContext.IsBad (M := N.data.incidence) X
    intro i X atX
    rw [output] at atX ⊢
    rcases oldClass i X atX with good | normal | bad
    · exact Or.inl (InitialGainGoodness.Component.good_of_old (data := N.data)
        (inheritedGain next leaf) ctx good)
    · have actualNormal := InitialGainGoodness.Component.old_normal_good_or_normal (data := N.data)
        (inheritedGain next leaf) ctx normal
      exact actualNormal.elim Or.inl (fun normal => Or.inr (Or.inl normal))
    · exact Or.inr (Or.inr bad)
  have good : GoodnessContext.goodCount (M := N.data.incidence) ctx
      (q1217TallyComponents T) ≤ goodCount input next leaf := by
    have good := actual_word_old_good_le_corrected_good input next leaf
    change GoodnessContext.goodCount (M := N.data.incidence) ctx
      (outputMolecule next leaf) ≤ goodCount input next leaf at good
    rw [output] at good
    exact good
  have weighted := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr good)
    (div_nonneg (upsilon_pos d).le (by norm_num : (0 : ℝ) ≤ 2))
  have bad : badCount next leaf = T.fourCount + GoodnessContext.emptyEndCount N.data.incidence := by
    change GoodnessContext.fourCount (M := N.data.incidence) (outputMolecule next leaf) +
      GoodnessContext.emptyEndCount N.data.incidence = _
    rw [output]
    exact rawBad
  rw [rawBad, Nat.cast_add] at credit
  have lossNonnegative : 0 ≤ errorLoss constants.toConstants family (⟨M, gain⟩ : InitialGainMolecule) := by
    cases family with
    | regular => exact le_refl 0
    | error => exact mul_nonneg (zero_le_one.trans constants.cStar_one) (Nat.cast_nonneg _)
  refine ⟨blank, actual.2.2.1, actual.2.2.2.1, classification, bad, ?_⟩
  unfold NineFiftyOne
  rw [bad, Nat.cast_add]
  nlinarith only [credit, weighted, lossNonnegative]


/-- Install the already selected empty-cell tally directly as one actual
Some-T cutting program. Literal original-cell emptiness supplies the true
final restriction, and raw B satisfies the exact lower export vacuously. -/
theorem q97_actual_some_empty_direct_installed_nine_fifty_one_of_source_clauses
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (gain : InitialGainSet M.data)
    (lowestSource : M.data.layers.bounds.ellLo = 1)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (lifespans : M.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (trace : ODeletionPrefix M.data N.data)
    (selectedLayers : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ selectedLayers,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments)
    (full : N.data.IsFull) (R : N.data.layers.Refinement)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (zeroFiber : ∀ layer : AtomLayer M.data.layers.bounds,
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)))
    (empty : R.deleted = ∅)
    (parent : ∀ first second, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first))
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (K : LayerSelectionConstants) (reduction : q1213OriginalReduction M K)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel) (seven : 2 ≤ K.cSeven)
    (numericConstants : b1213ConstantRelations K (q1213BoundaryIndex sel.boundary + 1)
      sel.thinIndex lower.exponent parameters.recollisionCap)
    (thinConstants : C1215Constants N.data.layers.bounds parameters.recollisionCap K)
    (lowerLayer : ThinLayer N.data.layers.bounds) (selected : lower.zetaD = some lowerLayer)
    (forestUpper : N.data.incidence.IsForestIn N.wellFormed.bondOrientation (R.atomsAtThin sel.zetaU))
    (forestLower : N.data.incidence.IsForestIn N.wellFormed.bondOrientation (R.atomsAtThin lowerLayer))
    (L : ℕ) (layerCap : M.data.layers.bounds.ellHi ≤ L) (six : 2 ≤ K.cSix)
    (cEight : ℝ) (eightOrder : K.cFive ≤ cEight) (eightTwo : 2 ≤ cEight)
    (scale : 4 * K.cSeven ^ L * K.cSix ^ (parameters.recollisionCap + 1) *
      K.cFive ^ (L * (parameters.recollisionCap + 2)) ≤ cEight)
    (tenPower : K.cTen = (cEight ^ 100) ^ 100)
    (twelvePower : K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100)
    (d : ℕ) (dimension : 2 ≤ d) (cTwo : ℝ)
    (fivePower : K.cFive = (((cTwo ^ (100 : ℕ)) ^ (100 : ℕ)) ^ (100 : ℕ)))
    (large : max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)))
      (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
        (upsilon d / 2 * (upsilon d ^ 2 / 10000000))))
        (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo)
    (constants : CombinationConstants) (twelveBound : 9 * K.cTwelve ≤ constants.cTwelve)
    (thirteenBound : 34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve ≤ constants.cThirteen)
    (gainSmall : gain.ends.card < 8 * M.definition71Rho) :
    ∃ T : N.data.incidence.proposition1217Tally,
      T.start = Finset.univ ∧ T.fortyFourCount = 0 ∧
      (∀ sa ∈ T.steps, N.data.incidence.PieceIsTwo sa.1 sa.2 ∨
        N.data.incidence.PieceIsThree sa.1 sa.2 ∨ N.data.incidence.PieceIsFour sa.1 sa.2 ∨
        N.data.incidence.PieceIsThirtyThree sa.1 sa.2) ∧
      (∀ {family : Family} (originalD : M.data.incidence.SplittingData d)
        (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) family d originalD.eps),
      let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace
        (R.atomsThinIcc lowerLayer sel.zetaU) originalD
      ∀ (partMeasurable : ∀ code : Fin splitting.numCases,
          MeasurableSet {state | splitting.Part code state})
        (phases : Fin splitting.numCases → CutStaged d (.leaf N.data N.wellFormed))
        (code : Fin splitting.numCases)
        (branch : (CutStaged.normalize (phases code)).Branch),
      let word := actualNonweakProfileAssembledWord gain input.full trace splitting partMeasurable phases
      let originalLeaf := actualNonweakProfileAssembledLeaf gain input.full trace splitting
        partMeasurable phases code branch
      input.support ∩ originalCell input word originalLeaf = ∅ →
      ∀ (replacements : ∀ old : Leaf word,
          Option (word.target old.1).incidence.proposition1217Tally)
        (_wholeReplacements : ∀ old tally, replacements old = some tally → tally.start = Finset.univ)
        (leaf : Leaf (actualLeafReplacementWord input word replacements))
        (_sameOld : actualLeafReplacementWordOldLeaf input word replacements leaf = originalLeaf)
        (_replaced : replacements originalLeaf = some T),
      let next := actualLeafReplacementWord input word replacements
      let ctx := goodnessContext input next leaf
      ctx.restriction = ∅ ∧ leaf.2.Legal (initialState (next.target leaf.1)) ∧
        GainPaidOnce (epsilon := originalD.eps) next leaf ∧
        Fintype.card (Leaf next) = Fintype.card (Leaf word) ∧ Classified input next leaf ∧
        badCount next leaf = T.fourCount + GoodnessContext.emptyEndCount N.data.incidence ∧
        NineFiftyOne constants.toConstants input next leaf ∧
        ∀ X ∈ outputMolecule next leaf, X.IsThirtyThreeB →
          ∀ state ∈ ctx.restriction,
            ∃ L : Finset (next.target leaf.1).incidence.Atom, X.atoms ⊆ L ∧
              ∃ D : (next.target leaf.1).incidence.SplittingData d,
                D.eps = originalD.eps ∧ (∀ edge, D.v edge = (state.1 edge).2) ∧
                  D.t = state.2 ∧
                    (next.target leaf.1).incidence.definition1216WeakDegeneracyCount D L = 0) := by
  obtain ⟨T, whole, no44, shapes, packet⟩ := empty_selected_source_packet
    M N gain lowestSource clauseB sourceForests lifespans trace selectedLayers budget
    regular noTwo full R positive zeroFiber empty parent closed K reduction cap sel lower seven
    numericConstants thinConstants lowerLayer selected forestUpper forestLower L layerCap six
    cEight eightOrder eightTwo scale tenPower twelvePower d dimension cTwo fivePower large
    constants twelveBound thirteenBound gainSmall
  refine ⟨T, whole, no44, shapes, ?_⟩
  intro family originalD input splitting partMeasurable phases code branch word originalLeaf
    supportEmpty replacements wholeReplacements leaf sameOld replaced next ctx
  have oldLegal : ∀ old : Leaf word, old.2.Legal (initialState (word.target old.1)) := by
    rintro ⟨first, second⟩
    cases first with
    | split other rest =>
      cases rest
      have legal := actual_cut_staged_initial_legal N.data N.wellFormed d (phases other)
        (CutStaged.ofBranch (phases other) second)
      rw [CutStaged.toBranch_ofBranch] at legal
      exact legal
  have actual := actual_leaf_replacement_word_readback input word replacements
    oldLegal wholeReplacements leaf
  have output : outputMolecule next leaf = q1217TallyComponents T := by
    have output := actual.2.2.2.2
    rw [sameOld, replaced] at output
    exact output
  have context := actual_leaf_replacement_word_context input word replacements leaf
  rw [sameOld] at context
  have oldBlank : (goodnessContext input word originalLeaf).restriction = ∅ := by
    change definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      ((word.trace originalLeaf.1).target_isFull input.full) ''
        (stageMap (word.trace originalLeaf.1) input.full ''
          (input.support ∩ originalCell input word originalLeaf)) = ∅
    rw [supportEmpty, Set.image_empty, Set.image_empty]
  have blank : ctx.restriction = ∅ := by
    change (goodnessContext input next leaf).restriction = ∅
    rw [context]
    exact oldBlank
  obtain ⟨oldClass, credit, rawBad⟩ := packet ctx blank
  have classification : Classified input next leaf := by
    change ∀ (i : ℕ) (X : N.data.incidence.CutComponent),
      (outputMolecule next leaf)[i]? = some X →
        InitialGainGoodness.Component.IsGood (data := N.data) (inheritedGain next leaf) ctx
          ((outputMolecule next leaf).take i) X ∨
        InitialGainGoodness.Component.IsNormal (data := N.data) (inheritedGain next leaf) ctx
          ((outputMolecule next leaf).take i) X ∨
        GoodnessContext.IsBad (M := N.data.incidence) X
    intro i X atX
    rw [output] at atX ⊢
    rcases oldClass i X atX with good | normal | bad
    · exact Or.inl (InitialGainGoodness.Component.good_of_old (data := N.data)
        (inheritedGain next leaf) ctx good)
    · have actualNormal := InitialGainGoodness.Component.old_normal_good_or_normal (data := N.data)
        (inheritedGain next leaf) ctx normal
      exact actualNormal.elim Or.inl (fun normal => Or.inr (Or.inl normal))
    · exact Or.inr (Or.inr bad)
  have good : GoodnessContext.goodCount (M := N.data.incidence) ctx
      (q1217TallyComponents T) ≤ goodCount input next leaf := by
    have good := actual_word_old_good_le_corrected_good input next leaf
    change GoodnessContext.goodCount (M := N.data.incidence) ctx
      (outputMolecule next leaf) ≤ goodCount input next leaf at good
    rw [output] at good
    exact good
  have weighted := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr good)
    (div_nonneg (upsilon_pos d).le (by norm_num : (0 : ℝ) ≤ 2))
  have bad : badCount next leaf = T.fourCount + GoodnessContext.emptyEndCount N.data.incidence := by
    change GoodnessContext.fourCount (M := N.data.incidence) (outputMolecule next leaf) +
      GoodnessContext.emptyEndCount N.data.incidence = _
    rw [output]
    exact rawBad
  rw [rawBad, Nat.cast_add] at credit
  have lossNonnegative : 0 ≤ errorLoss constants.toConstants family (⟨M, gain⟩ : InitialGainMolecule) := by
    cases family with
    | regular => exact le_refl 0
    | error => exact mul_nonneg (zero_le_one.trans constants.cStar_one) (Nat.cast_nonneg _)
  refine ⟨blank, actual.1, actual.2.1, actual.2.2.2.1, classification, bad, ?_, ?_⟩
  · unfold NineFiftyOne
    rw [bad, Nat.cast_add]
    nlinarith only [credit, weighted, lossNonnegative]
  · intro _X _inOutput _rawB state member
    have impossible : False := by
      simp only [blank, Set.mem_empty_iff_false] at member
    exact impossible.elim

end Proposition97Qualified
end
end Boltzmann.HardSphere
