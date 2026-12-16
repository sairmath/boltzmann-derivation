module

public import Boltzmann.Estimates.Prop97ActualSomeNonweakProfileCellCharge
public import Boltzmann.Estimates.Prop97ActualSomeNonweakNumericAbsorption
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
public import Boltzmann.Estimates.Prop97ActualPrefixComponentEmptyBudgetSourceClauses
public import Boltzmann.Estimates.Prop97ActualThirtyThreeBLowerNoWeakSourceClauses

/-!
# Actual SOME sparse-cell paid alternative

Consume the supplied sparse-before-owner packet once. Its actual charge,
owner family, Four and fixed suffix use the same execution. The already
selected common powers pay the actual beta certificate, leaving either
Nine on this same Word leaf or the literal full-J chosen-owner credit.
No output/word/owner/refiner is selected for a second time.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem sparse_selected_steps_le_total
    (M : LabeledMolecule) (chosen : Finset (AtomLayer M.data.layers.bounds)) (steps : ℕ)
    (selected : (steps : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)) :
    steps ≤ layerSelectionTotalRecollisions M.data.layers M.wellFormed.bondOrientation := by
  have bounded : (∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)) ≤
      ∑ layer : AtomLayer M.data.layers.bounds,
        M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ chosen)
      (fun layer _ _ => M.data.incidence.recollisionNumber_nonneg M.wellFormed.bondOrientation _)
  have total : (∑ layer : AtomLayer M.data.layers.bounds,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)) =
      (layerSelectionTotalRecollisions M.data.layers M.wellFormed.bondOrientation : ℤ) := by
    unfold layerSelectionTotalRecollisions layerSelectionLayerRecollisions
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro layer _
    exact M.data.incidence.recollisionNumber_eq_natCast_toNat M.wellFormed.bondOrientation _
  exact_mod_cast selected.trans (bounded.trans_eq total)

private theorem sparse_kept_score_nine
    {source : InitialGainMolecule} {factorFamily : Family} {d : ℕ} {epsilon : ℝ}
    (constants : CombinationConstants) (input : QualifiedSourceInput source factorFamily d epsilon)
    (word : Word source d) (leaf : Leaf word) (four fixed sigma : ℕ)
    (bad : (badCount word leaf : ℝ) ≤
      (four : ℝ) + (fixed : ℝ) + (rootCard source : ℝ) + (sigma : ℝ))
    (credit : constants.cThirteen⁻¹ * (source.definition71Rho : ℝ) ≤
      upsilon d / 2 * (goodComponentCount input word leaf : ℝ) - ((d : ℝ) - 1) *
        ((four : ℝ) + (fixed : ℝ) + (rootCard source : ℝ) + (sigma : ℝ)) + (rootCard source : ℝ)) :
    NineFiftyOne constants.toConstants input word leaf := by
  have dimension : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast input.dimension
  have delta : 0 ≤ (d : ℝ) - 1 := by linarith only [dimension]
  have rootReserve : (rootCard source : ℝ) ≤ ((d : ℝ) - 1) * (rootCard source : ℝ) := by
    have weighted := mul_le_mul_of_nonneg_right dimension (Nat.cast_nonneg (rootCard source) : (0 : ℝ) ≤ _)
    nlinarith only [weighted]
  have good : goodComponentCount input word leaf ≤ goodCount input word leaf := by
    change goodComponentCount input word leaf ≤
      goodComponentCount input word leaf + goodEmptyCount input word leaf
    omega
  have weightedGood := mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ)).mpr good)
    (div_nonneg (upsilon_pos d).le (by norm_num : (0 : ℝ) ≤ 2))
  have weightedBad := mul_le_mul_of_nonneg_left bad delta
  have loss : 0 ≤ errorLoss constants.toConstants factorFamily source := by
    cases factorFamily with
    | regular => exact le_rfl
    | error => exact mul_nonneg (zero_le_one.trans constants.cStar_one) (Nat.cast_nonneg _)
  change constants.cThirteen⁻¹ * (source.definition71Rho : ℝ) -
    errorLoss constants.toConstants factorFamily source ≤ _
  linarith only [credit, weightedGood, weightedBad, rootReserve, loss]

/-- The supplied produced sparse code pays either its same-leaf Nine or
its exact full native owner completion. All numerical inputs refer to the
original selected source/half packet, rather than a target gain budget. -/
theorem q97_actual_some_sparse_produced_code_paid_alternative_with_blank_credit_with_budget_layers
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (gain : InitialGainSet M.data) (trace : ODeletionPrefix M.data N.data)
    (sourceLowest : M.data.layers.bounds.ellLo = 1)
    (sourceClauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (sourceLifespans : M.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (sourceLayerCap : M.data.layers.bounds.ellHi ≤ parameters.L)
    (budgetLayers : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ budgetLayers,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ first second, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first)) {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel) (full : N.data.IsFull)
    (noTwo : N.data.incidence.NoTwoOvSegments) (lowerLayer : ThinLayer N.data.layers.bounds)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (closed : ∀ layer : AtomLayer N.data.layers.bounds,
      N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (reduction : q1213OriginalReduction M K)
    (numericConstants : b1213ConstantRelations K (q1213BoundaryIndex sel.boundary + 1)
      sel.thinIndex lower.exponent parameters.recollisionCap)
    {factorFamily : Family} {d : ℕ} (originalD : M.data.incidence.SplittingData d)
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) factorFamily d originalD.eps)
    (cTwo cThree cFour : ℝ) (sparseThreshold : ℕ)
    (constants : CombinationConstants) (cEight : ℝ)
    (threePower : cThree = cTwo ^ 100) (fourPower : cFour = cThree ^ 100)
    (fivePower : K.cFive = cFour ^ 100)
    (large : max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo)
    (nonweakLarge : 2 * max 840 ((1 + 23 * (d : ℝ)) /
      (upsilon d / 2 * (upsilon d ^ 2 / 10000000))) ≤ cTwo)
    (six : 2 ≤ K.cSix) (seven : 2 ≤ K.cSeven)
    (fiveEight : K.cFive ≤ cEight)
    (fiveThin : 10 * ((parameters.L * (parameters.recollisionCap + 2) : ℕ) : ℝ) ≤ K.cFive)
    (hierarchy : (3 * (parameters.recollisionCap : ℝ) + 14) * K.cFive ≤ K.cSix)
    (scale : 4 * K.cSeven ^ parameters.L * K.cSix ^ (parameters.recollisionCap + 1) *
      K.cFive ^ (parameters.L * (parameters.recollisionCap + 2)) ≤ cEight)
    (tenPower : K.cTen = (cEight ^ 100) ^ 100)
    (twelvePower : K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100)
    (rootConstants : 9 * K.cTwelve ≤ constants.cTwelve)
    (thirteen : 34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve ≤ constants.cThirteen)
    (rootSmall : (rootCard (⟨M, gain⟩ : InitialGainMolecule) : ℝ) ≤
      constants.cTwelve⁻¹ * ((⟨M, gain⟩ : InitialGainMolecule).definition71Rho : ℝ))
    (gainSmall : gain.ends.card < 8 * M.definition71Rho)
    (halfDensity : cEight⁻¹ * (M.definition71Rho : ℝ) ≤ (lower.rhoThird : ℝ))
    (threshold : (lower.rhoThird : ℝ) / 160 < (sparseThreshold : ℝ))
    (measurable : ∀ code : Fin
      (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace
        (R.atomsThinIcc lowerLayer sel.zetaU) (q97ActualFreeSparseSourceData M.data originalD)).numCases,
      MeasurableSet {state | (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace
        (R.atomsThinIcc lowerLayer sel.zetaU) (q97ActualFreeSparseSourceData M.data originalD)).Part code state})
    (phases : Fin (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace
      (R.atomsThinIcc lowerLayer sel.zetaU) (q97ActualFreeSparseSourceData M.data originalD)).numCases →
        CutStaged d (.leaf N.data N.wellFormed))
    (code : Fin (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace
      (R.atomsThinIcc lowerLayer sel.zetaU) (q97ActualFreeSparseSourceData M.data originalD)).numCases)
    (produced : q97ActualSomeSparseProducedAtPhase M N gain trace R sel lower full lowerLayer
      originalD input.presentations input.tau cTwo cThree cFour sparseThreshold code (phases code)) :
    let source := (⟨M, gain⟩ : InitialGainMolecule)
    let sourceD := q97ActualFreeSparseSourceData M.data originalD
    let _D := q1218_actual_prefix_splittingData trace sourceD
    let A := R.atomsThinIcc lowerLayer sel.zetaU
    let F := q97ActualNonweakProfileNative N A
    let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A sourceD
    let word := actualNonweakProfileAssembledWord gain input.full trace splitting measurable phases
    let freeGain := q1217ActualOutputGain N.data N.wellFormed A (q1218ActualInitialGain trace gain) true
    let theta := upsilon d ^ 2 /
      (8 * (upsilon d * ((parameters.recollisionCap : ℝ) + 1) + (d : ℝ)) * (parameters.L : ℝ))
    let cost := 2 * M.data.layers.rootLineNumber + 3 * trace.stepCount +
      2 * ((parameters.recollisionCap + 1) *
        layerSelectionTotalRecollisions M.data.layers M.wellFormed.bondOrientation)
    ∀ branch : (CutStaged.normalize (phases code)).Branch,
      let leaf := actualNonweakProfileAssembledLeaf gain input.full trace splitting measurable phases code branch
      Classified input word leaf ∧
        (∀ X ∈ outputMolecule word leaf, X.IsThirtyThreeB →
          ∀ point ∈ (goodnessContext input word leaf).restriction,
            ∃ carrier : Finset N.data.incidence.Atom, X.atoms ⊆ carrier ∧
              ∃ pointD : N.data.incidence.SplittingData d,
                pointD.eps = originalD.eps ∧
                (∀ edge, pointD.v edge = (point.1 edge).2) ∧ pointD.t = point.2 ∧
                N.data.incidence.definition1216WeakDegeneracyCount pointD carrier = 0) ∧
        ((goodnessContext input word leaf).restriction = ∅ →
          NineFiftyOne constants.toConstants input word leaf) ∧
        (NineFiftyOne constants.toConstants input word leaf ∨
          ∃ output : OperationTree.State F.incidence (Definition94Variables d F.incidence),
            q1217ActualOutputState N.data N.wellFormed A true d ''
              (goodnessContext input word leaf).restriction ⊆ output.restriction ∧
            q97ActualProfileOwnerFamily N.data N.wellFormed A
              (q1218_actual_prefix_splittingData trace originalD) originalD.eps freeGain output ∧
            constants.cThirteen⁻¹ * (source.definition71Rho : ℝ) ≤
              theta * ((q1217FinalBadIndices F freeGain
                (⟨originalD.eps, output.restriction, F.links, F.layers⟩ : GoodnessContext d F.incidence)
                output.molecule).card : ℝ) - ((d : ℝ) - 1) * (cost : ℝ)) := by
  intro source sourceD D A F splitting word freeGain theta cost branch leaf
  obtain ⟨classified, complete, execution, _staticGain, index, refined, image, owners,
    _nativeGood, _charged, certificate, pointGain, blankGain⟩ :=
    q97_actual_some_sparse_produced_code_charge_readback M N gain trace R empty ordered sel lower
      full noTwo lowerLayer originalD input cTwo cThree cFour sparseThreshold measurable phases code produced branch
  have lowerNoWeak := (q97_actual_some_sparse_produced_code_classified M N gain trace R empty
    ordered sel lower full noTwo lowerLayer originalD input cTwo cThree cFour sparseThreshold
    measurable phases code produced branch).2
  have paid := q97_actual_some_sparse_execution_four_empty_budget M N gain trace
    sourceClauseB sourceForests sourceLifespans
    budgetLayers budget
    R empty ordered sel lower full cap closed positive seven reduction numericConstants A D parameters.L
    (q97ActualNonweakProfileSupport N A D input.tau code) freeGain complete sparseThreshold
    (phases code) execution branch
  let cell := q97ActualSomeSparseCell N A D
    (q97ActualNonweakProfileSupport N A D input.tau code) complete sparseThreshold index
  let ctx : GoodnessContext d F.incidence := ⟨originalD.eps, cell, F.links, F.layers⟩
  let output := refined.run ⟨q1217TallyComponents complete, cell⟩
  let J := (q1217FinalBadIndices F freeGain {ctx with restriction := output.restriction} output.molecule).card
  have actualCertificate :
      (cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)) * (lower.rhoThird : ℝ) ≤
          proposition1217Gain d (goodComponentCount input word leaf) complete.fourCount ∨
      (cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)) * (lower.rhoThird : ℝ) ≤
          proposition1217Gain d (goodComponentCount input word leaf + J) complete.fourCount ∨
      ((lower.rhoThird : ℝ) / 160 ≤ (goodComponentCount input word leaf : ℝ) ∧
        (complete.fourCount : ℝ) ≤
          (3 * cTwo⁻¹ + 3 * cThree⁻¹ + 40 * K.cFive⁻¹ +
            upsilon d ^ (2 : ℕ) / 1000000) * (lower.rhoThird : ℝ)) := by
    by_cases blank : (goodnessContext input word leaf).restriction = ∅
    · exact Or.inl (blankGain blank)
    · obtain ⟨point, inside⟩ := Set.nonempty_iff_ne_empty.mpr blank
      rcases pointGain point inside with filled | ownerGain
      · rcases certificate with ownerGain | fourBound
        · exact Or.inr (Or.inl ownerGain)
        · exact Or.inr (Or.inr ⟨threshold.le.trans ((Nat.cast_le (α := ℝ)).mpr filled), fourBound⟩)
      · exact Or.inr (Or.inl ownerGain)
  have positiveLayers : 0 < parameters.L := by
    have bounds := M.data.layers.bounds.nonempty
    rw [sourceLowest] at bounds
    omega
  have eightPositive : 0 < cEight := (zero_lt_one.trans_le K.one_le_cFive).trans_le fiveEight
  have bareUpper : (M.definition71Rho : ℝ) ≤ cEight * (lower.rhoThird : ℝ) := by
    have scaled := mul_le_mul_of_nonneg_left halfDensity eightPositive.le
    simpa only [← mul_assoc, mul_inv_cancel₀ eightPositive.ne', one_mul] using scaled
  have rhoNine : (source.definition71Rho : ℝ) ≤ 9 * (M.definition71Rho : ℝ) := by
    rw [source.definition71Rho_eq]
    have original : M.definition71Rho + gain.ends.card ≤ 9 * M.definition71Rho := by omega
    exact_mod_cast original
  have rootEq : M.data.layers.rootLineNumber = rootCard source := by
    unfold rootCard Proposition97Blueprint.rootCard LayerData.rootLineNumber
    rw [LayerData.linesCrossingAt_top_eq_rootLines]
  have roots : (M.data.layers.rootLineNumber : ℝ) ≤
      constants.cTwelve⁻¹ * (source.definition71Rho : ℝ) := by
    simpa only [rootEq] using rootSmall
  have steps := sparse_selected_steps_le_total M
    budgetLayers trace.stepCount budget
  have sigmaSmall : (trace.stepCount : ℝ) ≤ K.cTen⁻¹ * (M.definition71Rho : ℝ) :=
    ((Nat.cast_le (α := ℝ)).mpr steps).trans reduction.recollisions_le
  have scalar := q97_actual_some_sparse_owner_scalar_payment d parameters.L parameters.recollisionCap
    input.dimension positiveLayers K constants cTwo cThree cFour cEight threePower fourPower fivePower
    large nonweakLarge six seven fiveEight fiveThin hierarchy scale tenPower twelvePower rootConstants thirteen
    lower.rhoThird (goodComponentCount input word leaf) J complete.fourCount execution.fixedT.fourCount
    M.data.layers.rootLineNumber trace.stepCount
    (layerSelectionTotalRecollisions M.data.layers M.wellFormed.bondOrientation)
    source.definition71Rho M.definition71Rho rhoNine bareUpper roots sigmaSmall
    reduction.recollisions_le paid.2.1 actualCertificate
  have actualBad : (badCount word leaf : ℝ) ≤
      (complete.fourCount : ℝ) + (execution.fixedT.fourCount : ℝ) +
        (M.data.layers.rootLineNumber : ℝ) + (trace.stepCount : ℝ) := by
    change ((GoodnessContext.fourCount
        (branch.run (initialState (d := d) N.data)).molecule +
      GoodnessContext.emptyEndCount N.data.incidence : ℕ) : ℝ) ≤ _
    rw [paid.1]
    push_cast
    linarith only [paid.2.2.1]
  have blankNine : (goodnessContext input word leaf).restriction = ∅ →
      NineFiftyOne constants.toConstants input word leaf := by
    intro blank
    have direct := q97_actual_some_direct_retained_scalar_payment
      d parameters.L parameters.recollisionCap input.dimension positiveLayers K constants
      cTwo cThree cFour cEight threePower fourPower fivePower large nonweakLarge
      six seven fiveEight fiveThin hierarchy scale tenPower twelvePower rootConstants thirteen
      lower.rhoThird (goodComponentCount input word leaf) complete.fourCount execution.fixedT.fourCount
      M.data.layers.rootLineNumber trace.stepCount
      (layerSelectionTotalRecollisions M.data.layers M.wellFormed.bondOrientation)
      source.definition71Rho M.definition71Rho rhoNine bareUpper roots sigmaSmall
      reduction.recollisions_le paid.2.1 (blankGain blank)
    apply sparse_kept_score_nine constants input word leaf complete.fourCount execution.fixedT.fourCount trace.stepCount
    · simpa only [rootEq] using actualBad
    · simpa only [rootEq] using direct
  refine ⟨classified, lowerNoWeak, blankNine, ?_⟩
  rcases scalar with kept | ownerPaid
  · apply Or.inl
    apply sparse_kept_score_nine constants input word leaf complete.fourCount execution.fixedT.fourCount trace.stepCount
    · simpa only [rootEq] using actualBad
    · simpa only [rootEq] using kept
  · refine Or.inr ⟨output, image, owners, ?_⟩
    simpa only [theta, J, ctx, cost, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mul_assoc]
      using ownerPaid

/-- The original filtered-prefix entry projects the same core once. -/
theorem q97_actual_some_sparse_produced_code_paid_alternative_with_blank_credit
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (gain : InitialGainSet M.data) (trace : ODeletionPrefix M.data N.data)
    (sourceLowest : M.data.layers.bounds.ellLo = 1)
    (sourceClauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (sourceLifespans : M.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (sourceLayerCap : M.data.layers.bounds.ellHi ≤ parameters.L)
    (one : AtomLayer M.data.layers.bounds)
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ (Finset.univ.filter
        (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)),
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ first second, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first)) {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel) (full : N.data.IsFull)
    (noTwo : N.data.incidence.NoTwoOvSegments) (lowerLayer : ThinLayer N.data.layers.bounds)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (closed : ∀ layer : AtomLayer N.data.layers.bounds,
      N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (reduction : q1213OriginalReduction M K)
    (numericConstants : b1213ConstantRelations K (q1213BoundaryIndex sel.boundary + 1)
      sel.thinIndex lower.exponent parameters.recollisionCap)
    {factorFamily : Family} {d : ℕ} (originalD : M.data.incidence.SplittingData d)
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) factorFamily d originalD.eps)
    (cTwo cThree cFour : ℝ) (sparseThreshold : ℕ)
    (constants : CombinationConstants) (cEight : ℝ)
    (threePower : cThree = cTwo ^ 100) (fourPower : cFour = cThree ^ 100)
    (fivePower : K.cFive = cFour ^ 100)
    (large : max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo)
    (nonweakLarge : 2 * max 840 ((1 + 23 * (d : ℝ)) /
      (upsilon d / 2 * (upsilon d ^ 2 / 10000000))) ≤ cTwo)
    (six : 2 ≤ K.cSix) (seven : 2 ≤ K.cSeven)
    (fiveEight : K.cFive ≤ cEight)
    (fiveThin : 10 * ((parameters.L * (parameters.recollisionCap + 2) : ℕ) : ℝ) ≤ K.cFive)
    (hierarchy : (3 * (parameters.recollisionCap : ℝ) + 14) * K.cFive ≤ K.cSix)
    (scale : 4 * K.cSeven ^ parameters.L * K.cSix ^ (parameters.recollisionCap + 1) *
      K.cFive ^ (parameters.L * (parameters.recollisionCap + 2)) ≤ cEight)
    (tenPower : K.cTen = (cEight ^ 100) ^ 100)
    (twelvePower : K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100)
    (rootConstants : 9 * K.cTwelve ≤ constants.cTwelve)
    (thirteen : 34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve ≤ constants.cThirteen)
    (rootSmall : (rootCard (⟨M, gain⟩ : InitialGainMolecule) : ℝ) ≤
      constants.cTwelve⁻¹ * ((⟨M, gain⟩ : InitialGainMolecule).definition71Rho : ℝ))
    (gainSmall : gain.ends.card < 8 * M.definition71Rho)
    (halfDensity : cEight⁻¹ * (M.definition71Rho : ℝ) ≤ (lower.rhoThird : ℝ))
    (threshold : (lower.rhoThird : ℝ) / 160 < (sparseThreshold : ℝ))
    (measurable : ∀ code : Fin
      (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace
        (R.atomsThinIcc lowerLayer sel.zetaU) (q97ActualFreeSparseSourceData M.data originalD)).numCases,
      MeasurableSet {state | (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace
        (R.atomsThinIcc lowerLayer sel.zetaU) (q97ActualFreeSparseSourceData M.data originalD)).Part code state})
    (phases : Fin (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace
      (R.atomsThinIcc lowerLayer sel.zetaU) (q97ActualFreeSparseSourceData M.data originalD)).numCases →
        CutStaged d (.leaf N.data N.wellFormed))
    (code : Fin (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace
      (R.atomsThinIcc lowerLayer sel.zetaU) (q97ActualFreeSparseSourceData M.data originalD)).numCases)
    (produced : q97ActualSomeSparseProducedAtPhase M N gain trace R sel lower full lowerLayer
      originalD input.presentations input.tau cTwo cThree cFour sparseThreshold code (phases code)) :
    let source := (⟨M, gain⟩ : InitialGainMolecule)
    let sourceD := q97ActualFreeSparseSourceData M.data originalD
    let _D := q1218_actual_prefix_splittingData trace sourceD
    let A := R.atomsThinIcc lowerLayer sel.zetaU
    let F := q97ActualNonweakProfileNative N A
    let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A sourceD
    let word := actualNonweakProfileAssembledWord gain input.full trace splitting measurable phases
    let freeGain := q1217ActualOutputGain N.data N.wellFormed A (q1218ActualInitialGain trace gain) true
    let theta := upsilon d ^ 2 /
      (8 * (upsilon d * ((parameters.recollisionCap : ℝ) + 1) + (d : ℝ)) * (parameters.L : ℝ))
    let cost := 2 * M.data.layers.rootLineNumber + 3 * trace.stepCount +
      2 * ((parameters.recollisionCap + 1) *
        layerSelectionTotalRecollisions M.data.layers M.wellFormed.bondOrientation)
    ∀ branch : (CutStaged.normalize (phases code)).Branch,
      let leaf := actualNonweakProfileAssembledLeaf gain input.full trace splitting measurable phases code branch
      Classified input word leaf ∧
        (∀ X ∈ outputMolecule word leaf, X.IsThirtyThreeB →
          ∀ point ∈ (goodnessContext input word leaf).restriction,
            ∃ carrier : Finset N.data.incidence.Atom, X.atoms ⊆ carrier ∧
              ∃ pointD : N.data.incidence.SplittingData d,
                pointD.eps = originalD.eps ∧
                (∀ edge, pointD.v edge = (point.1 edge).2) ∧ pointD.t = point.2 ∧
                N.data.incidence.definition1216WeakDegeneracyCount pointD carrier = 0) ∧
        ((goodnessContext input word leaf).restriction = ∅ →
          NineFiftyOne constants.toConstants input word leaf) ∧
        (NineFiftyOne constants.toConstants input word leaf ∨
          ∃ output : OperationTree.State F.incidence (Definition94Variables d F.incidence),
            q1217ActualOutputState N.data N.wellFormed A true d ''
              (goodnessContext input word leaf).restriction ⊆ output.restriction ∧
            q97ActualProfileOwnerFamily N.data N.wellFormed A
              (q1218_actual_prefix_splittingData trace originalD) originalD.eps freeGain output ∧
            constants.cThirteen⁻¹ * (source.definition71Rho : ℝ) ≤
              theta * ((q1217FinalBadIndices F freeGain
                (⟨originalD.eps, output.restriction, F.links, F.layers⟩ : GoodnessContext d F.incidence)
                output.molecule).card : ℝ) - ((d : ℝ) - 1) * (cost : ℝ)) := by
  exact q97_actual_some_sparse_produced_code_paid_alternative_with_blank_credit_with_budget_layers (parameters := parameters) M N gain trace sourceLowest sourceClauseB sourceForests
    sourceLifespans sourceLayerCap (Finset.univ.filter (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)) budget R empty ordered (K := K) sel
    lower full noTwo lowerLayer cap closed positive reduction numericConstants
    (factorFamily := factorFamily) (d := d) originalD input cTwo cThree cFour sparseThreshold constants
    cEight threePower fourPower fivePower large nonweakLarge six seven fiveEight
    fiveThin hierarchy scale tenPower twelvePower rootConstants thirteen rootSmall gainSmall
    halfDensity threshold measurable phases code produced

/-- Preserve the original paid-alternative API by projecting this same
once-read sparse-owner execution, including its internally retained blank credit. -/
theorem q97_actual_some_sparse_produced_code_paid_alternative
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (gain : InitialGainSet M.data) (trace : ODeletionPrefix M.data N.data)
    (sourceLowest : M.data.layers.bounds.ellLo = 1)
    (sourceClauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (sourceLifespans : M.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (sourceLayerCap : M.data.layers.bounds.ellHi ≤ parameters.L)
    (one : AtomLayer M.data.layers.bounds)
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ (Finset.univ.filter
        (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)),
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ first second, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first)) {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel) (full : N.data.IsFull)
    (noTwo : N.data.incidence.NoTwoOvSegments) (lowerLayer : ThinLayer N.data.layers.bounds)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (closed : ∀ layer : AtomLayer N.data.layers.bounds,
      N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (reduction : q1213OriginalReduction M K)
    (numericConstants : b1213ConstantRelations K (q1213BoundaryIndex sel.boundary + 1)
      sel.thinIndex lower.exponent parameters.recollisionCap)
    {factorFamily : Family} {d : ℕ} (originalD : M.data.incidence.SplittingData d)
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) factorFamily d originalD.eps)
    (cTwo cThree cFour : ℝ) (sparseThreshold : ℕ)
    (constants : CombinationConstants) (cEight : ℝ)
    (threePower : cThree = cTwo ^ 100) (fourPower : cFour = cThree ^ 100)
    (fivePower : K.cFive = cFour ^ 100)
    (large : max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo)
    (nonweakLarge : 2 * max 840 ((1 + 23 * (d : ℝ)) /
      (upsilon d / 2 * (upsilon d ^ 2 / 10000000))) ≤ cTwo)
    (six : 2 ≤ K.cSix) (seven : 2 ≤ K.cSeven)
    (fiveEight : K.cFive ≤ cEight)
    (fiveThin : 10 * ((parameters.L * (parameters.recollisionCap + 2) : ℕ) : ℝ) ≤ K.cFive)
    (hierarchy : (3 * (parameters.recollisionCap : ℝ) + 14) * K.cFive ≤ K.cSix)
    (scale : 4 * K.cSeven ^ parameters.L * K.cSix ^ (parameters.recollisionCap + 1) *
      K.cFive ^ (parameters.L * (parameters.recollisionCap + 2)) ≤ cEight)
    (tenPower : K.cTen = (cEight ^ 100) ^ 100)
    (twelvePower : K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100)
    (rootConstants : 9 * K.cTwelve ≤ constants.cTwelve)
    (thirteen : 34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve ≤ constants.cThirteen)
    (rootSmall : (rootCard (⟨M, gain⟩ : InitialGainMolecule) : ℝ) ≤
      constants.cTwelve⁻¹ * ((⟨M, gain⟩ : InitialGainMolecule).definition71Rho : ℝ))
    (gainSmall : gain.ends.card < 8 * M.definition71Rho)
    (halfDensity : cEight⁻¹ * (M.definition71Rho : ℝ) ≤ (lower.rhoThird : ℝ))
    (threshold : (lower.rhoThird : ℝ) / 160 < (sparseThreshold : ℝ))
    (measurable : ∀ code : Fin
      (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace
        (R.atomsThinIcc lowerLayer sel.zetaU) (q97ActualFreeSparseSourceData M.data originalD)).numCases,
      MeasurableSet {state | (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace
        (R.atomsThinIcc lowerLayer sel.zetaU) (q97ActualFreeSparseSourceData M.data originalD)).Part code state})
    (phases : Fin (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace
      (R.atomsThinIcc lowerLayer sel.zetaU) (q97ActualFreeSparseSourceData M.data originalD)).numCases →
        CutStaged d (.leaf N.data N.wellFormed))
    (code : Fin (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace
      (R.atomsThinIcc lowerLayer sel.zetaU) (q97ActualFreeSparseSourceData M.data originalD)).numCases)
    (produced : q97ActualSomeSparseProducedAtPhase M N gain trace R sel lower full lowerLayer
      originalD input.presentations input.tau cTwo cThree cFour sparseThreshold code (phases code)) :
    let source := (⟨M, gain⟩ : InitialGainMolecule)
    let sourceD := q97ActualFreeSparseSourceData M.data originalD
    let _D := q1218_actual_prefix_splittingData trace sourceD
    let A := R.atomsThinIcc lowerLayer sel.zetaU
    let F := q97ActualNonweakProfileNative N A
    let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A sourceD
    let word := actualNonweakProfileAssembledWord gain input.full trace splitting measurable phases
    let freeGain := q1217ActualOutputGain N.data N.wellFormed A (q1218ActualInitialGain trace gain) true
    let theta := upsilon d ^ 2 /
      (8 * (upsilon d * ((parameters.recollisionCap : ℝ) + 1) + (d : ℝ)) * (parameters.L : ℝ))
    let cost := 2 * M.data.layers.rootLineNumber + 3 * trace.stepCount +
      2 * ((parameters.recollisionCap + 1) *
        layerSelectionTotalRecollisions M.data.layers M.wellFormed.bondOrientation)
    ∀ branch : (CutStaged.normalize (phases code)).Branch,
      let leaf := actualNonweakProfileAssembledLeaf gain input.full trace splitting measurable phases code branch
      Classified input word leaf ∧
        (∀ X ∈ outputMolecule word leaf, X.IsThirtyThreeB →
          ∀ point ∈ (goodnessContext input word leaf).restriction,
            ∃ carrier : Finset N.data.incidence.Atom, X.atoms ⊆ carrier ∧
              ∃ pointD : N.data.incidence.SplittingData d,
                pointD.eps = originalD.eps ∧
                (∀ edge, pointD.v edge = (point.1 edge).2) ∧ pointD.t = point.2 ∧
                N.data.incidence.definition1216WeakDegeneracyCount pointD carrier = 0) ∧
        (NineFiftyOne constants.toConstants input word leaf ∨
          ∃ output : OperationTree.State F.incidence (Definition94Variables d F.incidence),
            q1217ActualOutputState N.data N.wellFormed A true d ''
              (goodnessContext input word leaf).restriction ⊆ output.restriction ∧
            q97ActualProfileOwnerFamily N.data N.wellFormed A
              (q1218_actual_prefix_splittingData trace originalD) originalD.eps freeGain output ∧
            constants.cThirteen⁻¹ * (source.definition71Rho : ℝ) ≤
              theta * ((q1217FinalBadIndices F freeGain
                (⟨originalD.eps, output.restriction, F.links, F.layers⟩ : GoodnessContext d F.incidence)
                output.molecule).card : ℝ) - ((d : ℝ) - 1) * (cost : ℝ)) := by
  have actual := q97_actual_some_sparse_produced_code_paid_alternative_with_blank_credit M N gain trace sourceLowest sourceClauseB sourceForests sourceLifespans sourceLayerCap
    one budget R empty ordered sel lower full noTwo lowerLayer cap closed positive reduction
    numericConstants originalD input cTwo cThree cFour sparseThreshold constants cEight
    threePower fourPower fivePower large nonweakLarge six seven fiveEight fiveThin hierarchy scale
    tenPower twelvePower rootConstants thirteen rootSmall gainSmall halfDensity threshold
    measurable phases code produced
  intro _source _sourceD _D _A _F _splitting _word _freeGain _theta _cost branch _leaf
  obtain ⟨classified, lowerNoWeak, _blankNine, alternative⟩ := actual branch
  exact ⟨classified, lowerNoWeak, alternative⟩

end
end Boltzmann.HardSphere.Proposition97Qualified
