module

public import Boltzmann.Estimates.Prop97ActualHalfFullProfileAlternative
public import Boltzmann.Estimates.Prop97ActualFullProfileRootPaidConstants
public import Boltzmann.Estimates.Prop97PrimitivePortWitnessCaseCost
public import Boltzmann.Estimates.Prop97ActualFreeSparseCaseCost
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBLowerNoWeakExport
public import Boltzmann.Estimates.Prop1213InitialGainActualFourBudgetSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainActualSourceSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainOriginalHalfUpperSourceClauses
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop1217CompletedOriginalChoiceOneRunSourceClauses
public import Boltzmann.Estimates.Prop1217CompletedOriginalFamilyChoiceOneRunSourceClauses
public import Boltzmann.Estimates.Prop1217OriginalComponentChoiceOneTallySourceClauses
public import Boltzmann.Estimates.Prop97ActualClassAtomLogBoundSourceClauses
public import Boltzmann.Estimates.Prop97ActualFixedTallySparseStoppingSourceClauses
public import Boltzmann.Estimates.Prop97ActualFreeSparseCaseCostSourceClauses
public import Boltzmann.Estimates.Prop97ActualLeafExceptionFamilyReflectionSourceClauses
public import Boltzmann.Estimates.Prop97ActualLeafFreeRefinementInputsSourceClauses
public import Boltzmann.Estimates.Prop97ActualLeafPhaseWordAssemblySourceClauses
public import Boltzmann.Estimates.Prop97ActualPrefixComponentEmptyBudgetSourceClauses
public import Boltzmann.Estimates.Prop97ActualProfileNoneExceptionBudgetSourceClauses
public import Boltzmann.Estimates.Prop97ClassSizeBoundsSourceClauses
public import Boltzmann.Estimates.Prop97PrimitivePortWitnessCaseCostSourceClauses

/-!
# Actual selected-half NONE Output with the same full-profile execution

Choose the root-paid common constants once before epsilon. The actual E
and selected sparse fee each choose a threshold for these same constants.
One full-profile replacement producer supplies the actual Word, all of its
original E codes, and every leaf's legal/classified/once-gain/Nine fields.
The exact phase sum pays its remaining Output leafCount. Other half/static
branches of the complementary small-root problem are outside this module.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Genuine before-epsilon common constants and an actual six-field Output
for the SAME selected-half lower-NONE branch, including every original E
code. The original all-layer prefix and its full-profile selection occur
once; no successful final count, cell or gain is an input. -/
theorem actual_half_none_full_profile_output_lower_no_weak_of_source_clauses
    (d L Gamma : ℕ) (dimension : 2 ≤ d) (positiveLayers : 0 < L) :
    let theta : ℝ := upsilon d ^ 2 / (8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ)))
    let alpha : ℝ := theta / (160 * (L : ℝ))
    let delta : ℝ := (d : ℝ) + upsilon d / 2
    let B : ℕ := ((10 * d) ^ 2) ^ (L - 1) * (1 + 20 * d)
    ∃ (cTwo cThree cFour : ℝ) (K : LayerSelectionConstants) (cEight : ℝ)
        (constants : CombinationConstants),
      (
      cThree = cTwo ^ (100 : ℕ) ∧
      cFour = cThree ^ (100 : ℕ) ∧
      K.cFive = cFour ^ (100 : ℕ) ∧
      max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ (3 : ℕ) / 512)))
      (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
        (upsilon d / 2 * (upsilon d ^ (2 : ℕ) / 10000000))))
        (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo ∧
      2 ≤ K.cFive ∧
      32 ≤ K.cSix ∧
      3 ≤ K.cSeven ∧
      4 ≤ K.cTen ∧
      2 ≤ cEight ∧
      10 * ((L * (Gamma + 2) : ℕ) : ℝ) ≤ K.cFive ∧
      10 * K.cFive ^ (L * (Gamma + 2) + 1) + 1 ≤ K.cSix ∧
      2 * K.cSix ^ (Gamma + 1) * K.cFive ^ (L * (Gamma + 2) + 1) ≤ K.cSeven ∧
      (3 * (Gamma : ℝ) + 14) * K.cFive ≤ K.cSix ∧
      K.cFive ≤ cEight ∧
      4 * K.cSeven ^ L * K.cSix ^ (Gamma + 1) * K.cFive ^ (L * (Gamma + 2)) ≤ cEight ∧
      K.cTen = (cEight ^ 100) ^ 100 ∧
      K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100 ∧
      K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤ K.cSix⁻¹ ∧
      2560 * ((d : ℝ) - 1) ≤ upsilon d * K.cFive ∧
      1280 * ((d : ℝ) - 1) * cEight ≤ upsilon d * K.cTen ∧
      2 * K.cSeven ^ L < K.cTwelve ∧
      K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤ K.cSix⁻¹ ^ (Gamma + 2)) ∧
      8 * delta ≤ alpha * K.cFive ∧
      4 * delta * cEight ≤ alpha * K.cTen ∧
      constants.caseBase = (268435456 : ℝ) ∧
      9 * K.cTwelve ≤ constants.cTwelve ∧
      1440 * cEight ≤ constants.cTwelve ∧
      5760 * cEight ≤ upsilon d * constants.cThirteen ∧
      9 / upsilon d ≤ constants.cThirteen ∧
      34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve ≤ constants.cThirteen ∧
      2 * ((B : ℝ) + 1) / constants.cTwelve + (7 * (B : ℝ) + 1) / 160 ≤
        constants.cStar ∧
      18 * cEight ≤ alpha * constants.cThirteen ∧
      4 * delta * cEight * (2 * (Gamma : ℝ) + 5) ≤ alpha * K.cTen ∧
      72 * delta * cEight ≤ alpha * constants.cTwelve ∧
      ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
      ∀ (parameters : Proposition325Parameters)
        (_compatible : parameters.DimensionCompatible d)
        (_sameL : parameters.L = L) (_sameGamma : parameters.Gamma = Gamma)
        (_small : parameters.epsilon < epsilon0)
        (ell : PositiveCumulantLayerIndex parameters.L) (family : Family)
        (source : InitialGainMolecule)
        (_lowestSource : source.molecule.data.layers.bounds.ellLo = 1)
        (_highest : source.molecule.data.layers.bounds.ellHi = (parameters.fParameters ell).ell)
        (_lifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan)
        (_carrier : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
          ExactLayerCarrierBounded source.molecule.data source.molecule.wellFormed layer
            ((parameters.fParameters ell).particleCap layer.1)
            ((parameters.fParameters ell).clusterCap layer.1) (parameters.fParameters ell).recollisionCap)
        (_clauseB : ∀ layer,
          source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
        (_sourceForests : ∀ layer,
          source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
        (_sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
        (_lowerD : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
          layer.val < source.molecule.data.layers.bounds.ellHi →
            source.gain.Definition320ClauseDAt source.molecule.wellFormed layer)
        (_loopless : source.molecule.data.LinksLoopless)
        (_degree : source.molecule.data.AtMostTwoLinksPerEnd)
        (input : QualifiedSourceInput source family d parameters.epsilon)
        (originalD : source.molecule.data.incidence.SplittingData d)
        (_originalEpsilon : originalD.eps = parameters.epsilon)
        (_rootSmall : (rootCard source : ℝ) <
          constants.cTwelve⁻¹ * (source.definition71Rho : ℝ))
        (_gainSmall : source.gain.ends.card < 8 * source.molecule.definition71Rho)
        (_recSmall : (layerSelectionTotalRecollisions source.molecule.data.layers
          source.molecule.wellFormed.bondOrientation : ℝ) ≤
          K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ)),
    0 < cEight ∧
    (source.definition71Rho : ℝ) ≤ 9 * (source.molecule.definition71Rho : ℝ) ∧
    ∃ (N : LabeledMolecule) (trace : ODeletionPrefix source.molecule.data N.data),
      trace.IsCompletedOriginalLayerRefinement rfl
        (Finset.univ : Finset (AtomLayer source.molecule.data.layers.bounds)).toList ∧
      (∀ layer : AtomLayer source.molecule.data.layers.bounds,
        ∀ component : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.MoleculeComponent,
          (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.moleculeComponentRecollisionNumber
            (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).wellFormed.bondOrientation component ≤
              (parameters.Gamma : ℤ)) ∧
      N.data.IsFull ∧ N.data.incidence.IsRegular ∧ N.data.incidence.NoTwoOvSegments ∧
      N.definition71Rho = source.molecule.definition71Rho ∧
      (trace.stepCount : ℝ) ≤ K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ) ∧
    ∃ (R : N.data.layers.Refinement) (_empty : R.deleted = ∅),
    ∃ _ordered : ∀ first second : N.data.incidence.Atom, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first),
      (∀ atom, R.index atom ≤ parameters.Gamma + 1) ∧
      (∀ layer : AtomLayer N.data.layers.bounds,
        N.data.incidence.tr129ZeroThinLayerClosed R layer) ∧
      (∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
        N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
          layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer) ∧
    ∃ (upper : q1213OriginalHalfUpper N R parameters.Gamma K)
      (lower : q1213OriginalHalfLower upper),
      0 < lower.rhoThird ∧
      (source.molecule.definition71Rho : ℝ) ≤ cEight * (lower.rhoThird : ℝ) ∧
    ∀ _absent : lower.zetaD = none,
      ∃ output : Output constants.toConstants input,
        (∀ leaf : Leaf output.word, ∀ X ∈ outputMolecule output.word leaf, ¬ X.IsThirtyThreeB) ∧
        Boltzmann.Molecule.MixedFixedRootComposition.Blocks.LowerNoWeakExport output := by
  intro theta alpha delta B
  have chosen := half_common_full_profile_root_paid_constants d L Gamma dimension positiveLayers
  dsimp only at chosen
  obtain ⟨cTwo, cThree, cFour, K, cEight, constants, fields, fiveDebt, tenDebt,
    caseBase, rootConstants, residualPayment, halfGain, directGain, largeRootGain,
    casePayment, fullGain, gammaPayment, rootPayment⟩ := chosen
  have originalFields := fields
  obtain ⟨_threeEq, _fourEq, _fiveEq, _large, fiveTwo, six, seven, ten, _eightTwo,
    _fiveThin, _sixGrowth, _sevenGrowth, hierarchy, _fiveEight, scale,
    _tenEq, _twelveEq, _weakThin, fivePayment, tenPayment, top, strongThin⟩ := fields
  have sixTwo : 2 ≤ K.cSix := (by norm_num : (2 : ℝ) ≤ 32).trans six
  have fiveThin : 2 * K.cFive⁻¹ ≤ 1 := by
    have inverse := inv_anti₀ (by norm_num : (0 : ℝ) < 2) fiveTwo
    norm_num at inverse
    linarith
  have originalPacket := primitive_port_original_split_uniform_case_cost_of_source_clauses
    d L Gamma dimension constants
  have sparsePacket := actual_half_sparse_classifier_uniform_case_cost_of_source_clauses
    d L Gamma dimension K sixTwo
  dsimp only at originalPacket sparsePacket
  obtain ⟨originalEpsilon0, originalPositive, originalOne, originalPaid⟩ := originalPacket
  obtain ⟨sparseEpsilon0, sparsePositive, _sparseOne, sparsePaid⟩ := sparsePacket
  let epsilon0 := min originalEpsilon0 (min sparseEpsilon0 (Real.exp (-1)))
  have positive : 0 < epsilon0 := lt_min originalPositive (lt_min sparsePositive (Real.exp_pos _))
  have atMostOne : epsilon0 ≤ 1 := (min_le_left _ _).trans originalOne
  refine ⟨cTwo, cThree, cFour, K, cEight, constants, originalFields, fiveDebt, tenDebt,
    caseBase, rootConstants, residualPayment, halfGain, directGain, largeRootGain,
    casePayment, fullGain, gammaPayment, rootPayment, epsilon0, positive, atMostOne, ?_⟩
  intro parameters compatible sameL sameGamma small ell family source _lowestSource _highest
    _lifespans _carrier _clauseB _sourceForests _sourceNoTwo _lowerD _loopless _degree
    input originalD originalEpsilon rootSmall gainSmall recSmall
  have layerCap : source.molecule.data.layers.bounds.ellHi ≤ parameters.L := by
    rw [_highest]
    exact (parameters.fParameters ell).ell_le_L
  have clusterCaps : ∀ layer, ∀ cluster : source.molecule.data.ExactLayerCluster layer,
      source.molecule.data.exactLayerClusterRecollisionNumber source.molecule.wellFormed layer cluster ≤
        (parameters.Gamma : ℤ) := fun layer cluster => ((_carrier layer).2.2 cluster).2
  have originalSmall : parameters.epsilon < originalEpsilon0 :=
    small.trans_le (min_le_left _ _)
  have sparseSmall : parameters.epsilon < sparseEpsilon0 :=
    small.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have expSmall : parameters.epsilon < Real.exp (-1) :=
    small.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have logNonpositive : Real.log parameters.epsilon ≤ 0 :=
    (Real.log_nonpos_iff parameters.epsilon_positive.le).mpr parameters.epsilon_lt_one.le
  have logBound : Real.log parameters.epsilon ≤ -1 :=
    (Real.log_le_iff_le_exp parameters.epsilon_positive).mpr expSmall.le
  have logOne : 1 ≤ |Real.log parameters.epsilon| := by
    rw [abs_of_nonpos logNonpositive]
    linarith
  have original := originalPaid parameters compatible sameL sameGamma originalSmall ell family source
    _lowestSource _highest _lifespans _carrier _clauseB _sourceForests input originalD
  have produced := actual_half_none_full_profile_replacement_word_no_thirtyThreeB_of_source_clauses
    d constants K cEight six seven ten rootConstants fiveThin parameters source _lowestSource
    layerCap _clauseB _sourceForests clusterCaps _lifespans _sourceNoTwo _lowerD _loopless _degree
    input originalD originalEpsilon rootSmall gainSmall recSmall
    (by simpa only [sameL] using top)
    (by simpa only [sameL, sameGamma] using strongThin)
    (by simpa only [sameGamma] using hierarchy)
    (by simpa only [sameL, sameGamma] using scale)
    fivePayment tenPayment halfGain
    (by simpa only [sameL, sameGamma] using gammaPayment)
    (by simpa only [sameL, sameGamma] using rootPayment)
    (by simpa only [sameL, sameGamma] using fullGain)
  obtain ⟨eightPositive, rhoNine, N, trace, completed, componentCaps, full, regular, noTwo,
    rho, sigma, R, empty, ordered, cap, zeroClosed, positiveFibers,
    upper, lower, lowerPositive, bareUpper, none⟩ := produced
  refine ⟨eightPositive, rhoNine, N, trace, completed, componentCaps, full, regular, noTwo,
    rho, sigma, R, empty, ordered, cap, zeroClosed, positiveFibers,
    upper, lower, lowerPositive, bareUpper, ?_⟩
  intro absent
  let baseWord : Word source d :=
    { preSplit := OperationTree.leaf
      preSplit_noCut := trivial
      preSplit_certified := trivial
      target := fun _ => N.data
      trace := fun _ => trace
      tree := fun _ => OperationTree.leaf
      tree_certified := fun _ => trivial }
  let E := primitivePortWord input originalD constants baseWord
  let A := R.atomsThinIcc (layerSelectionLowestThin N.data.layers.bounds) upper.zetaU
  let kS := ⌊(lower.rhoThird : ℝ) / 160⌋₊ + 1
  obtain ⟨T, _whole, _fourPaid, _shapes, _fixedT, phases, phaseBounds,
    replacements, _replaceWhole, leafCard, leaves⟩ := none absent
  let word := leafPhaseWord input E phases
  let next := actualLeafReplacementWord input word replacements
  refine ⟨{ word := next
            legal := fun leaf => (leaves leaf).1
            leafCount := ?_
            classified := fun leaf => (leaves leaf).2.1
            paidOnce := fun leaf => (leaves leaf).2.2.1
            estimate := fun leaf => (leaves leaf).2.2.2.1 }, ?_, ?_⟩
  · let freeD := p1218_actual_output_splittingData N.data N.wellFormed A true
      (q1218_actual_prefix_splittingData trace
        (q97ActualFreeSparseSourceData source.molecule.data originalD))
    let continuationCases := (q1217ActualSparseWitnessSplitting freeD T kS).numCases *
      8 ^ source.molecule.data.incidence.atomCount
    have phaseBound (old : Leaf E) : (CutStaged.normalize (phases old)).subCases ≤ continuationCases := by
      have bound := (phaseBounds old).2.1
      change (CutStaged.normalize (phases old)).subCases ≤
        (q1217ActualSparseWitnessSplitting freeD T kS).numCases *
          8 ^ Fintype.card source.molecule.data.incidence.Atom at bound
      simpa only [Identity.card] using bound
    have baseCard : Fintype.card (Leaf baseWord) = 1 := by
      have innerCard (first : OperationTree.Branch baseWord.preSplit) :
          Fintype.card (OperationTree.Branch (baseWord.tree first)) = 1 := by
        change Fintype.card (OperationTree.Branch
          (OperationTree.leaf : OperationTree N.data.incidence
            (Definition73RealAssociatedVariables d N.data.incidence))) = 1
        exact (Fintype.card_congr OperationTree.P818.Branch.leafEquiv).trans Fintype.card_unit
      rw [Proposition97Blueprint.card_leaf_eq_sum]
      simp only [innerCard, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      change Fintype.card (OperationTree.Branch
        (OperationTree.leaf : OperationTree source.molecule.data.incidence
          (Definition73RealAssociatedVariables d source.molecule.data.incidence))) = 1
      exact (Fintype.card_congr OperationTree.P818.Branch.leafEquiv).trans Fintype.card_unit
    have eCard : Fintype.card (Leaf E) = (primitivePortOriginalSplit input originalD constants).subCases := by
      rw [primitive_port_word_card, baseCard, Nat.mul_one]
    have totalBound : (Fintype.card (Leaf next) : ℝ) ≤
        (((primitivePortOriginalSplit input originalD constants).subCases * continuationCases : ℕ) : ℝ) := by
      change Fintype.card (Leaf next) =
        ∑ old : Leaf E, (CutStaged.normalize (phases old)).subCases at leafCard
      rw [leafCard, Nat.cast_sum]
      calc
        (∑ old : Leaf E, ((CutStaged.normalize (phases old)).subCases : ℝ)) ≤
            ∑ _old : Leaf E, (continuationCases : ℝ) :=
          Finset.sum_le_sum (fun old _ => Nat.cast_le.mpr (phaseBound old))
        _ = (Fintype.card (Leaf E) : ℝ) * (continuationCases : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = (((primitivePortOriginalSplit input originalD constants).subCases * continuationCases : ℕ) : ℝ) := by
          rw [eCard]
          exact (Nat.cast_mul (primitivePortOriginalSplit input originalD constants).subCases
            continuationCases).symm
    have continuation := sparsePaid parameters compatible sameL sameGamma sparseSmall ell source
      _lowestSource _highest _lifespans _carrier _clauseB _sourceForests N trace R upper lower
      originalD originalEpsilon T
    have logPositive : 0 < |Real.log parameters.epsilon| := zero_lt_one.trans_le logOne
    have originalNonnegative : 0 ≤ (128 : ℝ) ^ source.molecule.data.incidence.atomCount *
        |Real.log parameters.epsilon| ^
          ((2 * ((B : ℝ) + 1) / constants.cTwelve) * (source.definition71Rho : ℝ)) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg logPositive.le _)
    have multiplied := mul_le_mul original continuation
      (Nat.cast_nonneg continuationCases) originalNonnegative
    have exponentBound := mul_le_mul_of_nonneg_right casePayment
      (Nat.cast_nonneg source.definition71Rho : (0 : ℝ) ≤ (source.definition71Rho : ℝ))
    calc
      (Fintype.card (Leaf next) : ℝ) ≤
          (((primitivePortOriginalSplit input originalD constants).subCases * continuationCases : ℕ) : ℝ) := totalBound
      _ ≤ ((128 : ℝ) ^ source.molecule.data.incidence.atomCount *
            |Real.log parameters.epsilon| ^
              ((2 * ((B : ℝ) + 1) / constants.cTwelve) * (source.definition71Rho : ℝ))) *
          ((2097152 : ℝ) ^ source.molecule.data.incidence.atomCount *
            |Real.log parameters.epsilon| ^
              (((7 * (B : ℝ) + 1) / 160) * (source.definition71Rho : ℝ))) := by
        dsimp only [B, continuationCases, freeD, A, kS]
        simpa only [Nat.cast_mul] using multiplied
      _ = ((128 : ℝ) * 2097152) ^ source.molecule.data.incidence.atomCount *
          |Real.log parameters.epsilon| ^
            ((2 * ((B : ℝ) + 1) / constants.cTwelve + (7 * (B : ℝ) + 1) / 160) *
              (source.definition71Rho : ℝ)) := by
        rw [mul_pow, add_mul, Real.rpow_add logPositive]
        ring
      _ = constants.caseBase ^ source.molecule.data.incidence.atomCount *
          |Real.log parameters.epsilon| ^
            ((2 * ((B : ℝ) + 1) / constants.cTwelve + (7 * (B : ℝ) + 1) / 160) *
              (source.definition71Rho : ℝ)) := by
        rw [caseBase]
        norm_num
      _ ≤ constants.caseBase ^ source.molecule.data.incidence.atomCount *
          |Real.log parameters.epsilon| ^ (constants.cStar * (source.definition71Rho : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le logOne exponentBound)
          (by rw [caseBase]; positivity)
  · intro leaf
    exact (leaves leaf).2.2.2.2.2.2
  · intro leaf X memberX isThirtyThreeB _state _stateMember
    exact False.elim ((leaves leaf).2.2.2.2.2.2 X memberX isThirtyThreeB)

/-- The original six-field Output entry projects the SAME produced Output once. -/
theorem actual_half_none_full_profile_output_of_source_clauses
    (d L Gamma : ℕ) (dimension : 2 ≤ d) (positiveLayers : 0 < L) :
    let theta : ℝ := upsilon d ^ 2 / (8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ)))
    let alpha : ℝ := theta / (160 * (L : ℝ))
    let delta : ℝ := (d : ℝ) + upsilon d / 2
    let B : ℕ := ((10 * d) ^ 2) ^ (L - 1) * (1 + 20 * d)
    ∃ (cTwo cThree cFour : ℝ) (K : LayerSelectionConstants) (cEight : ℝ)
        (constants : CombinationConstants),
      (
      cThree = cTwo ^ (100 : ℕ) ∧
      cFour = cThree ^ (100 : ℕ) ∧
      K.cFive = cFour ^ (100 : ℕ) ∧
      max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ (3 : ℕ) / 512)))
      (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
        (upsilon d / 2 * (upsilon d ^ (2 : ℕ) / 10000000))))
        (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo ∧
      2 ≤ K.cFive ∧
      32 ≤ K.cSix ∧
      3 ≤ K.cSeven ∧
      4 ≤ K.cTen ∧
      2 ≤ cEight ∧
      10 * ((L * (Gamma + 2) : ℕ) : ℝ) ≤ K.cFive ∧
      10 * K.cFive ^ (L * (Gamma + 2) + 1) + 1 ≤ K.cSix ∧
      2 * K.cSix ^ (Gamma + 1) * K.cFive ^ (L * (Gamma + 2) + 1) ≤ K.cSeven ∧
      (3 * (Gamma : ℝ) + 14) * K.cFive ≤ K.cSix ∧
      K.cFive ≤ cEight ∧
      4 * K.cSeven ^ L * K.cSix ^ (Gamma + 1) * K.cFive ^ (L * (Gamma + 2)) ≤ cEight ∧
      K.cTen = (cEight ^ 100) ^ 100 ∧
      K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100 ∧
      K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤ K.cSix⁻¹ ∧
      2560 * ((d : ℝ) - 1) ≤ upsilon d * K.cFive ∧
      1280 * ((d : ℝ) - 1) * cEight ≤ upsilon d * K.cTen ∧
      2 * K.cSeven ^ L < K.cTwelve ∧
      K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤ K.cSix⁻¹ ^ (Gamma + 2)) ∧
      8 * delta ≤ alpha * K.cFive ∧
      4 * delta * cEight ≤ alpha * K.cTen ∧
      constants.caseBase = (268435456 : ℝ) ∧
      9 * K.cTwelve ≤ constants.cTwelve ∧
      1440 * cEight ≤ constants.cTwelve ∧
      5760 * cEight ≤ upsilon d * constants.cThirteen ∧
      9 / upsilon d ≤ constants.cThirteen ∧
      34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve ≤ constants.cThirteen ∧
      2 * ((B : ℝ) + 1) / constants.cTwelve + (7 * (B : ℝ) + 1) / 160 ≤
        constants.cStar ∧
      18 * cEight ≤ alpha * constants.cThirteen ∧
      4 * delta * cEight * (2 * (Gamma : ℝ) + 5) ≤ alpha * K.cTen ∧
      72 * delta * cEight ≤ alpha * constants.cTwelve ∧
      ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
      ∀ (parameters : Proposition325Parameters)
        (_compatible : parameters.DimensionCompatible d)
        (_sameL : parameters.L = L) (_sameGamma : parameters.Gamma = Gamma)
        (_small : parameters.epsilon < epsilon0)
        (ell : PositiveCumulantLayerIndex parameters.L) (family : Family)
        (source : InitialGainMolecule)
        (_lowestSource : source.molecule.data.layers.bounds.ellLo = 1)
        (_highest : source.molecule.data.layers.bounds.ellHi = (parameters.fParameters ell).ell)
        (_lifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan)
        (_carrier : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
          ExactLayerCarrierBounded source.molecule.data source.molecule.wellFormed layer
            ((parameters.fParameters ell).particleCap layer.1)
            ((parameters.fParameters ell).clusterCap layer.1) (parameters.fParameters ell).recollisionCap)
        (_clauseB : ∀ layer,
          source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
        (_sourceForests : ∀ layer,
          source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
        (_sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
        (_lowerD : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
          layer.val < source.molecule.data.layers.bounds.ellHi →
            source.gain.Definition320ClauseDAt source.molecule.wellFormed layer)
        (_loopless : source.molecule.data.LinksLoopless)
        (_degree : source.molecule.data.AtMostTwoLinksPerEnd)
        (input : QualifiedSourceInput source family d parameters.epsilon)
        (originalD : source.molecule.data.incidence.SplittingData d)
        (_originalEpsilon : originalD.eps = parameters.epsilon)
        (_rootSmall : (rootCard source : ℝ) <
          constants.cTwelve⁻¹ * (source.definition71Rho : ℝ))
        (_gainSmall : source.gain.ends.card < 8 * source.molecule.definition71Rho)
        (_recSmall : (layerSelectionTotalRecollisions source.molecule.data.layers
          source.molecule.wellFormed.bondOrientation : ℝ) ≤
          K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ)),
    0 < cEight ∧
    (source.definition71Rho : ℝ) ≤ 9 * (source.molecule.definition71Rho : ℝ) ∧
    ∃ (N : LabeledMolecule) (trace : ODeletionPrefix source.molecule.data N.data),
      trace.IsCompletedOriginalLayerRefinement rfl
        (Finset.univ : Finset (AtomLayer source.molecule.data.layers.bounds)).toList ∧
      (∀ layer : AtomLayer source.molecule.data.layers.bounds,
        ∀ component : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.MoleculeComponent,
          (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.moleculeComponentRecollisionNumber
            (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).wellFormed.bondOrientation component ≤
              (parameters.Gamma : ℤ)) ∧
      N.data.IsFull ∧ N.data.incidence.IsRegular ∧ N.data.incidence.NoTwoOvSegments ∧
      N.definition71Rho = source.molecule.definition71Rho ∧
      (trace.stepCount : ℝ) ≤ K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ) ∧
    ∃ (R : N.data.layers.Refinement) (_empty : R.deleted = ∅),
    ∃ _ordered : ∀ first second : N.data.incidence.Atom, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first),
      (∀ atom, R.index atom ≤ parameters.Gamma + 1) ∧
      (∀ layer : AtomLayer N.data.layers.bounds,
        N.data.incidence.tr129ZeroThinLayerClosed R layer) ∧
      (∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
        N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
          layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer) ∧
    ∃ (upper : q1213OriginalHalfUpper N R parameters.Gamma K)
      (lower : q1213OriginalHalfLower upper),
      0 < lower.rhoThird ∧
      (source.molecule.definition71Rho : ℝ) ≤ cEight * (lower.rhoThird : ℝ) ∧
    ∀ _absent : lower.zetaD = none,
      Nonempty (Output constants.toConstants input) := by
  intro theta alpha delta B
  have produced := actual_half_none_full_profile_output_lower_no_weak_of_source_clauses
    d L Gamma dimension positiveLayers
  dsimp only at produced
  obtain ⟨cTwo, cThree, cFour, K, cEight, constants, originalFields, fiveDebt, tenDebt,
    caseBase, rootConstants, residualPayment, halfGain, directGain, largeRootGain,
    casePayment, fullGain, gammaPayment, rootPayment, epsilon0, positive, atMostOne, packet⟩ := produced
  refine ⟨cTwo, cThree, cFour, K, cEight, constants, originalFields, fiveDebt, tenDebt,
    caseBase, rootConstants, residualPayment, halfGain, directGain, largeRootGain,
    casePayment, fullGain, gammaPayment, rootPayment, epsilon0, positive, atMostOne, ?_⟩
  intro parameters compatible sameL sameGamma small ell family source lowestSource highest
    lifespans carrier clauseB sourceForests sourceNoTwo lowerD loopless degree
    input originalD originalEpsilon rootSmall gainSmall recSmall
  have producedSource := packet parameters compatible sameL sameGamma small ell family source
    lowestSource highest lifespans carrier clauseB sourceForests sourceNoTwo lowerD loopless degree
    input originalD originalEpsilon rootSmall gainSmall recSmall
  obtain ⟨eightPositive, rhoNine, N, trace, completed, componentCaps, full, regular, noTwo,
    rho, sigma, R, empty, ordered, cap, zeroClosed, positiveFibers,
    upper, lower, lowerPositive, bareUpper, none⟩ := producedSource
  refine ⟨eightPositive, rhoNine, N, trace, completed, componentCaps, full, regular, noTwo,
    rho, sigma, R, empty, ordered, cap, zeroClosed, positiveFibers,
    upper, lower, lowerPositive, bareUpper, ?_⟩
  intro absent
  obtain ⟨output, _noThirtyThreeB, _lowerNoWeak⟩ := none absent
  exact ⟨output⟩


/-- Assemble/count the actual supplied replacement phases. The numerical fee
proofs come from the original E and sparse fee producers on these SAME objects. -/
private theorem output_of_selected_none_replacement
    (d : ℕ) (K : LayerSelectionConstants) (constants : CombinationConstants) (B : ℕ)
    (parameters : Proposition325Parameters) (source : InitialGainMolecule)
    {family : Family} (input : QualifiedSourceInput source family d parameters.epsilon)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (N : LabeledMolecule) (trace : ODeletionPrefix source.molecule.data N.data)
    (R : N.data.layers.Refinement)
    (upper : q1213OriginalHalfUpper N R parameters.Gamma K)
    (lower : q1213OriginalHalfLower upper)
    (caseBase : constants.caseBase = (268435456 : ℝ))
    (casePayment : 2 * ((B : ℝ) + 1) / constants.cTwelve +
      (7 * (B : ℝ) + 1) / 160 ≤ constants.cStar)
    (logOne : 1 ≤ |Real.log parameters.epsilon|)
    (original : ((primitivePortOriginalSplit input originalD constants).subCases : ℝ) ≤
      (128 : ℝ) ^ source.molecule.data.incidence.atomCount * |Real.log parameters.epsilon| ^
        ((2 * ((B : ℝ) + 1) / constants.cTwelve) * (source.definition71Rho : ℝ)))
    (sparseBound : ∀ T : (generalCutOutputData N.data N.wellFormed
        (R.atomsThinIcc (layerSelectionLowestThin N.data.layers.bounds) upper.zetaU) true).incidence.proposition1217Tally,
      let A := R.atomsThinIcc (layerSelectionLowestThin N.data.layers.bounds) upper.zetaU
      let freeD := p1218_actual_output_splittingData N.data N.wellFormed A true
        (q1218_actual_prefix_splittingData trace
          (q97ActualFreeSparseSourceData source.molecule.data originalD))
      let kS := ⌊(lower.rhoThird : ℝ) / 160⌋₊ + 1
      (((q1217ActualSparseWitnessSplitting freeD T kS).numCases *
        8 ^ source.molecule.data.incidence.atomCount : ℕ) : ℝ) ≤
          (2097152 : ℝ) ^ source.molecule.data.incidence.atomCount * |Real.log parameters.epsilon| ^
            (((7 * (B : ℝ) + 1) / 160) * (source.definition71Rho : ℝ)))
    (replacement : q97ActualSelectedNoneReplacementPacket d constants K parameters source N trace R upper lower
      input originalD) :
    ∀ _absent : lower.zetaD = none,
      ∃ output : Output constants.toConstants input,
        (∀ leaf : Leaf output.word, ∀ X ∈ outputMolecule output.word leaf, ¬ X.IsThirtyThreeB) ∧
        Boltzmann.Molecule.MixedFixedRootComposition.Blocks.LowerNoWeakExport output := by
  intro absent
  let baseWord : Word source d :=
    { preSplit := OperationTree.leaf
      preSplit_noCut := trivial
      preSplit_certified := trivial
      target := fun _ => N.data
      trace := fun _ => trace
      tree := fun _ => OperationTree.leaf
      tree_certified := fun _ => trivial }
  let E := primitivePortWord input originalD constants baseWord
  let A := R.atomsThinIcc (layerSelectionLowestThin N.data.layers.bounds) upper.zetaU
  let kS := ⌊(lower.rhoThird : ℝ) / 160⌋₊ + 1
  obtain ⟨T, _whole, _fourPaid, _shapes, _fixedT, phases, phaseBounds,
    replacements, _replaceWhole, leafCard, leaves⟩ := replacement absent
  let word := leafPhaseWord input E phases
  let next := actualLeafReplacementWord input word replacements
  refine ⟨{ word := next
            legal := fun leaf => (leaves leaf).1
            leafCount := ?_
            classified := fun leaf => (leaves leaf).2.1
            paidOnce := fun leaf => (leaves leaf).2.2.1
            estimate := fun leaf => (leaves leaf).2.2.2.1 }, ?_, ?_⟩
  · let freeD := p1218_actual_output_splittingData N.data N.wellFormed A true
      (q1218_actual_prefix_splittingData trace
        (q97ActualFreeSparseSourceData source.molecule.data originalD))
    let continuationCases := (q1217ActualSparseWitnessSplitting freeD T kS).numCases *
      8 ^ source.molecule.data.incidence.atomCount
    have phaseBound (old : Leaf E) : (CutStaged.normalize (phases old)).subCases ≤ continuationCases := by
      have bound := (phaseBounds old).2.1
      change (CutStaged.normalize (phases old)).subCases ≤
        (q1217ActualSparseWitnessSplitting freeD T kS).numCases *
          8 ^ Fintype.card source.molecule.data.incidence.Atom at bound
      simpa only [Identity.card] using bound
    have baseCard : Fintype.card (Leaf baseWord) = 1 := by
      have innerCard (first : OperationTree.Branch baseWord.preSplit) :
          Fintype.card (OperationTree.Branch (baseWord.tree first)) = 1 := by
        change Fintype.card (OperationTree.Branch
          (OperationTree.leaf : OperationTree N.data.incidence
            (Definition73RealAssociatedVariables d N.data.incidence))) = 1
        exact (Fintype.card_congr OperationTree.P818.Branch.leafEquiv).trans Fintype.card_unit
      rw [Proposition97Blueprint.card_leaf_eq_sum]
      simp only [innerCard, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      change Fintype.card (OperationTree.Branch
        (OperationTree.leaf : OperationTree source.molecule.data.incidence
          (Definition73RealAssociatedVariables d source.molecule.data.incidence))) = 1
      exact (Fintype.card_congr OperationTree.P818.Branch.leafEquiv).trans Fintype.card_unit
    have eCard : Fintype.card (Leaf E) = (primitivePortOriginalSplit input originalD constants).subCases := by
      rw [primitive_port_word_card, baseCard, Nat.mul_one]
    have totalBound : (Fintype.card (Leaf next) : ℝ) ≤
        (((primitivePortOriginalSplit input originalD constants).subCases * continuationCases : ℕ) : ℝ) := by
      change Fintype.card (Leaf next) =
        ∑ old : Leaf E, (CutStaged.normalize (phases old)).subCases at leafCard
      rw [leafCard, Nat.cast_sum]
      calc
        (∑ old : Leaf E, ((CutStaged.normalize (phases old)).subCases : ℝ)) ≤
            ∑ _old : Leaf E, (continuationCases : ℝ) :=
          Finset.sum_le_sum (fun old _ => Nat.cast_le.mpr (phaseBound old))
        _ = (Fintype.card (Leaf E) : ℝ) * (continuationCases : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = (((primitivePortOriginalSplit input originalD constants).subCases * continuationCases : ℕ) : ℝ) := by
          rw [eCard]
          exact (Nat.cast_mul (primitivePortOriginalSplit input originalD constants).subCases
            continuationCases).symm
    have continuation := sparseBound T
    have logPositive : 0 < |Real.log parameters.epsilon| := zero_lt_one.trans_le logOne
    have originalNonnegative : 0 ≤ (128 : ℝ) ^ source.molecule.data.incidence.atomCount *
        |Real.log parameters.epsilon| ^
          ((2 * ((B : ℝ) + 1) / constants.cTwelve) * (source.definition71Rho : ℝ)) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg logPositive.le _)
    have multiplied := mul_le_mul original continuation
      (Nat.cast_nonneg continuationCases) originalNonnegative
    have exponentBound := mul_le_mul_of_nonneg_right casePayment
      (Nat.cast_nonneg source.definition71Rho : (0 : ℝ) ≤ (source.definition71Rho : ℝ))
    calc
      (Fintype.card (Leaf next) : ℝ) ≤
          (((primitivePortOriginalSplit input originalD constants).subCases * continuationCases : ℕ) : ℝ) := totalBound
      _ ≤ ((128 : ℝ) ^ source.molecule.data.incidence.atomCount *
            |Real.log parameters.epsilon| ^
              ((2 * ((B : ℝ) + 1) / constants.cTwelve) * (source.definition71Rho : ℝ))) *
          ((2097152 : ℝ) ^ source.molecule.data.incidence.atomCount *
            |Real.log parameters.epsilon| ^
              (((7 * (B : ℝ) + 1) / 160) * (source.definition71Rho : ℝ))) := by
        dsimp only [continuationCases, freeD, A, kS]
        simpa only [Nat.cast_mul] using multiplied
      _ = ((128 : ℝ) * 2097152) ^ source.molecule.data.incidence.atomCount *
          |Real.log parameters.epsilon| ^
            ((2 * ((B : ℝ) + 1) / constants.cTwelve + (7 * (B : ℝ) + 1) / 160) *
              (source.definition71Rho : ℝ)) := by
        rw [mul_pow, add_mul, Real.rpow_add logPositive]
        ring
      _ = constants.caseBase ^ source.molecule.data.incidence.atomCount *
          |Real.log parameters.epsilon| ^
            ((2 * ((B : ℝ) + 1) / constants.cTwelve + (7 * (B : ℝ) + 1) / 160) *
              (source.definition71Rho : ℝ)) := by
        rw [caseBase]
        norm_num
      _ ≤ constants.caseBase ^ source.molecule.data.incidence.atomCount *
          |Real.log parameters.epsilon| ^ (constants.cStar * (source.definition71Rho : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le logOne exponentBound)
          (by rw [caseBase]; positivity)
  · intro leaf
    exact (leaves leaf).2.2.2.2.2.2
  · intro leaf X memberX isThirtyThreeB _state _stateMember
    exact False.elim ((leaves leaf).2.2.2.2.2.2 X memberX isThirtyThreeB)


/-- Fix the numerical epsilon thresholds before reading a supplied ALL half.
Only the retained NONE tail executes; no source/half choice is performed here. -/
theorem actual_selected_all_layer_half_none_output_uniform_of_source_clauses
    {d L Gamma : ℕ} {K : LayerSelectionConstants} {cTwo cThree cFour cEight : ℝ}
    (constants : CombinationConstants)
    (numeric : q97ActualSomeSelectedHalfNumeric d L Gamma K cTwo cThree cFour cEight constants)
    (fiveThin : 2 * K.cFive⁻¹ ≤ 1)
    (caseBase : constants.caseBase = (268435456 : ℝ))
    (fivePayment : 2560 * ((d : ℝ) - 1) ≤ upsilon d * K.cFive)
    (tenPayment : 1280 * ((d : ℝ) - 1) * cEight ≤ upsilon d * K.cTen)
    (thirteenPayment : 5760 * cEight ≤ upsilon d * constants.cThirteen)
    (gammaPayment : 4 * ((d : ℝ) + upsilon d / 2) * cEight *
      (2 * (Gamma : ℝ) + 5) ≤
      (upsilon d ^ 2 / (8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ))) /
        (160 * (L : ℝ))) * K.cTen)
    (rootPayment : 72 * ((d : ℝ) + upsilon d / 2) * cEight ≤
      (upsilon d ^ 2 / (8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ))) /
        (160 * (L : ℝ))) * constants.cTwelve)
    (gainPayment : 18 * cEight ≤
      (upsilon d ^ 2 / (8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ))) /
        (160 * (L : ℝ))) * constants.cThirteen) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
      ∀ (parameters : Proposition325Parameters) (_compatible : parameters.DimensionCompatible d)
        (_sameL : parameters.L = L) (_sameGamma : parameters.Gamma = Gamma)
        (_small : parameters.epsilon < epsilon0)
        (ell : PositiveCumulantLayerIndex parameters.L) (family : Family)
        (source : InitialGainMolecule)
        (_clauses : Boltzmann.HardSphere.Proposition97ErrorFinale.SmallRootClauses
          (parameters.fParameters ell) source)
        (_rootSmall : (rootCard source : ℝ) < constants.cTwelve⁻¹ * (source.definition71Rho : ℝ))
        (_recSmall : (layerSelectionTotalRecollisions source.molecule.data.layers
          source.molecule.wellFormed.bondOrientation : ℝ) ≤
            K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ))
        (input : QualifiedSourceInput source family d parameters.epsilon)
        (originalD : source.molecule.data.incidence.SplittingData d)
        (_originalEpsilon : originalD.eps = parameters.epsilon)
        (packet : q97ActualSelectedAllLayerHalfPacket parameters source K cEight),
        ∀ _absent : packet.lower.zetaD = none,
          ∃ output : Output constants.toConstants input,
            (∀ leaf : Leaf output.word, ∀ X ∈ outputMolecule output.word leaf, ¬ X.IsThirtyThreeB) ∧
            Boltzmann.Molecule.MixedFixedRootComposition.Blocks.LowerNoWeakExport output := by
  let B : ℕ := ((10 * d) ^ 2) ^ (L - 1) * (1 + 20 * d)
  have sixTwo : 2 ≤ K.cSix := (by norm_num : (2 : ℝ) ≤ 32).trans numeric.six
  have originalPacket := primitive_port_original_split_uniform_case_cost_of_source_clauses
    d L Gamma numeric.dimension constants
  have sparsePacket := actual_half_sparse_classifier_uniform_case_cost_of_source_clauses
    d L Gamma numeric.dimension K sixTwo
  dsimp only at originalPacket sparsePacket
  obtain ⟨originalEpsilon0, originalPositive, originalOne, originalPaid⟩ := originalPacket
  obtain ⟨sparseEpsilon0, sparsePositive, _sparseOne, sparsePaid⟩ := sparsePacket
  let epsilon0 := min originalEpsilon0 (min sparseEpsilon0 (Real.exp (-1)))
  refine ⟨epsilon0, lt_min originalPositive (lt_min sparsePositive (Real.exp_pos _)),
    (min_le_left _ _).trans originalOne, ?_⟩
  intro parameters compatible sameL sameGamma small ell family source clauses rootSmall recSmall
    input originalD originalEpsilon packet
  have originalSmall : parameters.epsilon < originalEpsilon0 := small.trans_le (min_le_left _ _)
  have sparseSmall : parameters.epsilon < sparseEpsilon0 :=
    small.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have expSmall : parameters.epsilon < Real.exp (-1) :=
    small.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have logNonpositive : Real.log parameters.epsilon ≤ 0 :=
    (Real.log_nonpos_iff parameters.epsilon_positive.le).mpr parameters.epsilon_lt_one.le
  have logBound : Real.log parameters.epsilon ≤ -1 :=
    (Real.log_le_iff_le_exp parameters.epsilon_positive).mpr expSmall.le
  have logOne : 1 ≤ |Real.log parameters.epsilon| := by
    rw [abs_of_nonpos logNonpositive]
    linarith
  have original := originalPaid parameters compatible sameL sameGamma originalSmall ell family source
    clauses.lowest clauses.highest clauses.lifespans clauses.carrier clauses.clauseB clauses.forests input originalD
  have eightPositive : 0 < cEight := (by norm_num : (0 : ℝ) < 2).trans_le numeric.eightTwo
  have replacement := actual_selected_all_layer_half_none_replacement_of_source_clauses
    d constants K cEight numeric.six fiveThin eightPositive parameters source ell clauses input
    originalD originalEpsilon rootSmall recSmall fivePayment tenPayment thirteenPayment
    (by simpa only [sameL, sameGamma] using gammaPayment)
    (by simpa only [sameL, sameGamma] using rootPayment)
    (by simpa only [sameL, sameGamma] using gainPayment) packet
  exact output_of_selected_none_replacement d K constants B parameters source input originalD
    packet.N packet.trace packet.R packet.upper packet.lower caseBase numeric.casePayment logOne original
    (fun T => sparsePaid parameters compatible sameL sameGamma sparseSmall ell source
      clauses.lowest clauses.highest clauses.lifespans clauses.carrier clauses.clauseB clauses.forests
      packet.N packet.trace packet.R packet.upper packet.lower originalD originalEpsilon T) replacement

private theorem selected_output_at_source_epsilon
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {constants : Constants}
    {epsilon originalEpsilon : ℝ} (read : epsilon = originalEpsilon)
    (input : QualifiedSourceInput source family d originalEpsilon)
    (produced : ∃ output : Output constants (read.symm ▸ input),
      Boltzmann.Molecule.MixedFixedRootComposition.Blocks.LowerNoWeakExport output) :
    ∃ output : Output constants input,
      Boltzmann.Molecule.MixedFixedRootComposition.Blocks.LowerNoWeakExport output := by
  cases read
  exact produced

/-- One ALL source choice precedes the lower-branch dispatch. Both NONE and SOME
consume its identical N/trace/R/upper/lower and retain the genuine raw NONE tail.
This closes recSmall; the independent recLarge source branch is not asserted here. -/
theorem actual_selected_all_layer_half_output_uniform_of_source_clauses
    {d L Gamma : ℕ} {K : LayerSelectionConstants} {cTwo cThree cFour cEight : ℝ}
    (constants : CombinationConstants)
    (numeric : q97ActualSomeSelectedHalfNumeric d L Gamma K cTwo cThree cFour cEight constants)
    (fiveThin : 2 * K.cFive⁻¹ ≤ 1)
    (caseBase : constants.caseBase = (268435456 : ℝ))
    (fivePayment : 2560 * ((d : ℝ) - 1) ≤ upsilon d * K.cFive)
    (tenPayment : 1280 * ((d : ℝ) - 1) * cEight ≤ upsilon d * K.cTen)
    (thirteenPayment : 5760 * cEight ≤ upsilon d * constants.cThirteen)
    (gammaPayment : 4 * ((d : ℝ) + upsilon d / 2) * cEight *
      (2 * (Gamma : ℝ) + 5) ≤
      (upsilon d ^ 2 / (8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ))) /
        (160 * (L : ℝ))) * K.cTen)
    (rootPayment : 72 * ((d : ℝ) + upsilon d / 2) * cEight ≤
      (upsilon d ^ 2 / (8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ))) /
        (160 * (L : ℝ))) * constants.cTwelve)
    (gainPayment : 18 * cEight ≤
      (upsilon d ^ 2 / (8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ))) /
        (160 * (L : ℝ))) * constants.cThirteen) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
      ∀ (parameters : Proposition325Parameters) (_compatible : parameters.DimensionCompatible d)
        (_sameL : parameters.L = L) (_sameGamma : parameters.Gamma = Gamma)
        (_small : parameters.epsilon < epsilon0)
        (ell : PositiveCumulantLayerIndex parameters.L) (source : InitialGainMolecule)
        (_clauses : Boltzmann.HardSphere.Proposition97ErrorFinale.SmallRootClauses
          (parameters.fParameters ell) source)
        (_rootSmall : (rootCard source : ℝ) < constants.cTwelve⁻¹ * (source.definition71Rho : ℝ))
        (_gainSmall : source.gain.ends.card < 8 * source.molecule.definition71Rho)
        (_recSmall : (layerSelectionTotalRecollisions source.molecule.data.layers
          source.molecule.wellFormed.bondOrientation : ℝ) ≤
            K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ))
        (family : Family) (input : QualifiedSourceInput source family d parameters.epsilon),
        ∃ _packet : q97ActualSelectedAllLayerHalfPacket parameters source K cEight,
          ∀ (D : source.molecule.data.incidence.SplittingData d)
            (_originalEpsilon : D.eps = parameters.epsilon),
            ∃ output : Output (q97ActualSomeBranchwiseCaseConstants constants).toConstants input,
              Boltzmann.Molecule.MixedFixedRootComposition.Blocks.LowerNoWeakExport output := by
  have noneUniform := actual_selected_all_layer_half_none_output_uniform_of_source_clauses
    constants numeric fiveThin caseBase fivePayment tenPayment thirteenPayment
    gammaPayment rootPayment gainPayment
  obtain ⟨noneEpsilon, nonePositive, noneOne, noneProducer⟩ := noneUniform
  have sixTwo : 2 ≤ K.cSix := (by norm_num : (2 : ℝ) ≤ 32).trans numeric.six
  have someUniform := q97_actual_some_final_output_uniform_of_source_clauses
    d L Gamma numeric.dimension K sixTwo cTwo cThree cFour cEight constants
  dsimp only at someUniform
  obtain ⟨someEpsilon, somePositive, someOne, someProducer⟩ := someUniform numeric.casePayment
  let epsilon0 := min noneEpsilon someEpsilon
  refine ⟨epsilon0, lt_min nonePositive somePositive, (min_le_left _ _).trans noneOne, ?_⟩
  intro parameters compatible sameL sameGamma small ell source clauses rootSmall gainSmall recSmall family input
  obtain ⟨packet⟩ := q97_actual_selected_all_layer_half_packet_of_source_clauses constants numeric
    parameters sameL sameGamma ell source clauses input rootSmall gainSmall recSmall
  refine ⟨packet, ?_⟩
  cases selected : packet.lower.zetaD with
  | none =>
      intro D originalEpsilon
      obtain ⟨output, _noThirtyThreeB, lowerNoWeak⟩ := noneProducer parameters compatible sameL sameGamma
        (small.trans_le (min_le_left _ _)) ell family source clauses rootSmall recSmall input D
        originalEpsilon packet selected
      exact ⟨q97ActualSomeCommonBaseOutput constants output,
        q97_actual_some_common_base_output_lower_no_weak constants output lowerNoWeak⟩
  | some lowerLayer =>
      let facts := packet.toq97ActualSomeAllLayerHalfPacket.final_source_of_selected constants numeric
        sameL sameGamma ell clauses rootSmall gainSmall lowerLayer selected
      obtain ⟨_TW, _TE, _weakWhole, _emptyWhole, outputs⟩ := someProducer parameters compatible sameL sameGamma
        (small.trans_le (min_le_right _ _)) ell source.molecule packet.N source.gain clauses.highest
        clauses.carrier facts
      intro D originalEpsilon
      let actualInput : QualifiedSourceInput source family d D.eps := originalEpsilon.symm ▸ input
      exact selected_output_at_source_epsilon originalEpsilon input
        (outputs family D originalEpsilon actualInput)

end
end Boltzmann.HardSphere.Proposition97Qualified
