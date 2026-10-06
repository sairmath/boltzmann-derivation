module

public import Boltzmann.Estimates.Prop97ActualSomeSparsePaidAlternative
public import Boltzmann.Estimates.Prop97ActualSomeChosenOwnerRootPaidGain
public import Boltzmann.Estimates.Prop1213InitialGainActualFourBudgetSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainActualSourceSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainOriginalHalfUpperSourceClauses
public import Boltzmann.Estimates.Prop1217ActualCertifiedChargeRefinementSourceClauses
public import Boltzmann.Estimates.Prop1217ActualPrimitivePortCellSplittingSourceClauses
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop1217ActualUniformDenseOwnedPairFamilySourceClauses
public import Boltzmann.Estimates.Prop1217CompletedOriginalChoiceOneRunSourceClauses
public import Boltzmann.Estimates.Prop1217CompletedOriginalFamilyChoiceOneRunSourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorNonweakProfileTalliesSourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeNonweakPhysicalSourceSourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeWeakPhysicalSourceSourceClauses
public import Boltzmann.Estimates.Prop1217OriginalComponentChoiceOneTallySourceClauses
public import Boltzmann.Estimates.Prop97ActualClassAtomLogBoundSourceClauses
public import Boltzmann.Estimates.Prop97ActualLeafPhaseWordAssemblySourceClauses
public import Boltzmann.Estimates.Prop97ActualPrefixComponentEmptyBudgetSourceClauses
public import Boltzmann.Estimates.Prop97ActualThirtyThreeBLowerNoWeakSourceClauses
public import Boltzmann.Estimates.Prop97ClassSizeBoundsSourceClauses

/-!
# Actual SOME sparse-owner replacement entries

The existing same-cell credit either retains its old branch or executes the
same supplied full owner family, completing that chosen Run exactly once.
Its literal suffix shapes exclude B structurally. The resulting entry reads
Nine in the actual replacement Word without a second refiner or selector.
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

private theorem some_piece_shape_no_thirtyThreeB
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (sa : Finset data.incidence.Atom × Finset data.incidence.Atom)
    (shape : (((CutComponent.remainderOf data.incidence sa.1).piece sa.2).IsTwo ∨
      ((CutComponent.remainderOf data.incidence sa.1).piece sa.2).IsThree ∨
      ((CutComponent.remainderOf data.incidence sa.1).piece sa.2).IsFour ∨
      ((CutComponent.remainderOf data.incidence sa.1).piece sa.2).IsThirtyThreeA) ∨
      ((CutComponent.remainderOf data.incidence sa.1).piece sa.2).IsFortyFour) :
    ¬ ((CutComponent.remainderOf data.incidence sa.1).piece sa.2).IsThirtyThreeB := by
  intro bad
  have rawBad := (CutComponent.piece_remainderOf_isThirtyThreeB_iff data.incidence
    wf.linePathWellFormed wf.parentAcyclic regular sa.1 sa.2).mp bad
  rcases shape with normal | fortyFour
  · have rawShape : data.incidence.PieceIsTwo sa.1 sa.2 ∨
        data.incidence.PieceIsThree sa.1 sa.2 ∨ data.incidence.PieceIsFour sa.1 sa.2 ∨
          data.incidence.PieceIsThirtyThreeA sa.1 sa.2 := by
      rcases normal with two | three | four | pairA
      · exact Or.inl ((CutComponent.piece_remainderOf_isTwo_iff data.incidence
          wf.linePathWellFormed wf.parentAcyclic regular sa.1 sa.2).mp two)
      · exact Or.inr (Or.inl ((CutComponent.piece_remainderOf_isThree_iff data.incidence
          wf.linePathWellFormed wf.parentAcyclic regular sa.1 sa.2).mp three))
      · exact Or.inr (Or.inr (Or.inl ((CutComponent.piece_remainderOf_isFour_iff data.incidence
          wf.linePathWellFormed wf.parentAcyclic regular sa.1 sa.2).mp four)))
      · exact Or.inr (Or.inr (Or.inr ((CutComponent.piece_remainderOf_isThirtyThreeA_iff data.incidence
          wf.linePathWellFormed wf.parentAcyclic regular sa.1 sa.2).mp pairA)))
    exact (p1218_lower_finish_noExceptional rawShape).1 rawBad
  · have rawFortyFour := (CutComponent.piece_remainderOf_isFortyFour_iff data.incidence
      wf.linePathWellFormed wf.parentAcyclic regular sa.1 sa.2).mp fortyFour
    exact data.incidence.false_of_pieceIsPairOfDegree
      (data.incidence.pieceIsPairOfDegree_of_pieceIsThirtyThree rawBad.1)
      (data.incidence.pieceIsPairOfDegree_of_pieceIsFortyFour rawFortyFour) (by decide)

private theorem some_completed_tally_no_thirtyThreeB
    (N : LabeledMolecule) (regular : N.data.incidence.IsRegular) {d : ℕ}
    {L : Finset N.data.incidence.Atom} {D : N.data.incidence.SplittingData d}
    {support : Set (Definition94Variables d N.data.incidence)}
    {family : Finset (N.data.incidence.Atom × N.data.incidence.Atom)} {gamma : ℕ}
    (result : ActualUniformOriginalChoice13Runs N.data L D support family gamma)
    (suffix T : N.data.incidence.proposition1217Tally)
    (steps : T.steps = (actualNativePrimitivePortChoice13Run result).steps ++ suffix.steps)
    (shapes : ∀ sa ∈ suffix.steps, N.data.incidence.PieceIsTwo sa.1 sa.2 ∨
      N.data.incidence.PieceIsThree sa.1 sa.2 ∨ N.data.incidence.PieceIsFour sa.1 sa.2 ∨
        N.data.incidence.PieceIsThirtyThreeA sa.1 sa.2) :
    ∀ X ∈ q1217TallyComponents T, ¬ X.IsThirtyThreeB := by
  intro X memberX
  change X ∈ T.steps.map
    (fun sa => (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2) at memberX
  rw [steps, List.map_append] at memberX
  rcases List.mem_append.mp memberX with before | after
  · obtain ⟨sa, recorded, rfl⟩ := List.mem_map.mp before
    have chosenRead := actual_native_primitive_port_choice13_run_program result
    exact some_piece_shape_no_thirtyThreeB N.data N.wellFormed regular sa
      (chosenRead.2.2.2.2.1 sa recorded)
  · obtain ⟨sa, recorded, rfl⟩ := List.mem_map.mp after
    have rawNot := (p1218_lower_finish_noExceptional (shapes sa recorded)).1
    exact fun bad => rawNot ((CutComponent.piece_remainderOf_isThirtyThreeB_iff N.data.incidence
      N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular sa.1 sa.2).mp bad)

private theorem some_nine_of_corrected_score
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (constants : CombinationConstants) (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word)
    (score : constants.cThirteen⁻¹ * (source.definition71Rho : ℝ) ≤
      upsilon d / 2 * (goodCount input word leaf : ℝ) -
        ((d : ℝ) - 1) * (badCount word leaf : ℝ)) :
    NineFiftyOne constants.toConstants input word leaf := by
  have dimension : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast input.dimension
  have roots : 0 ≤ ((d : ℝ) - 1) * (rootCard source : ℝ) :=
    mul_nonneg (by linarith only [dimension]) (Nat.cast_nonneg _)
  have loss : 0 ≤ errorLoss constants.toConstants family source := by
    cases family with
    | regular => exact le_rfl
    | error => exact mul_nonneg (zero_le_one.trans constants.cStar_one) (Nat.cast_nonneg _)
  unfold NineFiftyOne
  nlinarith only [score, roots, loss]

/-- One actual sparse leaf's chosen replacement. The final estimate reads
this exact tally in any genuine table that installs it at this exact leaf. -/
def q97ActualSomeSparseReplacementEntry
    {source : InitialGainMolecule} {factorFamily : Family} {d : ℕ} {epsilon : ℝ}
    (constants : CombinationConstants) (input : QualifiedSourceInput source factorFamily d epsilon)
    (word : Word source d) (leaf : Leaf word) : Prop :=
  ∃ replacement : Option (word.target leaf.1).incidence.proposition1217Tally,
    (∀ tally, replacement = some tally → tally.start = Finset.univ) ∧
    (replacement = none → NineFiftyOne constants.toConstants input word leaf) ∧
    (∀ tally, replacement = some tally →
      (∀ i X, (q1217TallyComponents tally)[i]? = some X →
        InitialGainGoodness.Component.IsGood (inheritedGain word leaf)
            (goodnessContext input word leaf) ((q1217TallyComponents tally).take i) X ∨
          InitialGainGoodness.Component.IsNormal (inheritedGain word leaf)
            (goodnessContext input word leaf) ((q1217TallyComponents tally).take i) X ∨
          GoodnessContext.IsBad X) ∧
      (∀ X ∈ q1217TallyComponents tally, ¬ X.IsThirtyThreeB) ∧
      (∀ (replacements : ∀ old : Leaf word,
          Option (word.target old.1).incidence.proposition1217Tally)
        (_oldLegal : ∀ old : Leaf word, old.2.Legal (initialState (word.target old.1)))
        (_whole : ∀ old tally, replacements old = some tally → tally.start = Finset.univ)
        (nextLeaf : Leaf (actualLeafReplacementWord input word replacements)),
        actualLeafReplacementWordOldLeaf input word replacements nextLeaf = leaf →
        replacements leaf = some tally →
        NineFiftyOne constants.toConstants input
          (actualLeafReplacementWord input word replacements) nextLeaf))

/-- Choose and certify this same produced sparse leaf's actual entry.
All source clauses, completion and cells are genuine supplied source fields;
no wanted gain, class, retention, count or final Word estimate is an input. -/
theorem q97_actual_some_sparse_produced_code_replacement_entry_with_prefix_lineage
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (gain : InitialGainSet M.data) (trace : ODeletionPrefix M.data N.data)
    (sourceLowest : M.data.layers.bounds.ellLo = 1)
    (sourceClauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (sourceLifespans : M.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (sourceNoTwo : M.data.incidence.NoTwoOvSegments)
    (sourceLayerCap : M.data.layers.bounds.ellHi ≤ parameters.L)
    (one : AtomLayer M.data.layers.bounds)
    (completedLayers : Finset (AtomLayer M.data.layers.bounds))
    (ownerLayers : (Finset.univ.filter
        (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)) ⊆ completedLayers)
    (budgetLayers : Finset (AtomLayer M.data.layers.bounds))
    (sourceCaps : ∀ layer ∈ completedLayers,
      ∀ cluster : M.data.ExactLayerCluster layer,
        M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster ≤
          (parameters.recollisionCap : ℤ))
    (completed : trace.IsCompletedOriginalLayerRefinement rfl
      completedLayers.toList)
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ budgetLayers,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ first second, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first)) {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (cutoff : sel.zetaU.layer = AtomLayer.cast trace.bounds_eq one)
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
    let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace
      (R.atomsThinIcc lowerLayer sel.zetaU) (q97ActualFreeSparseSourceData M.data originalD)
    let word := actualNonweakProfileAssembledWord gain input.full trace splitting measurable phases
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
        q97ActualSomeSparseReplacementEntry constants input word leaf := by
  intro splitting word branch leaf
  obtain ⟨classified, lowerNoWeak, blankNine, alternative⟩ :=
    q97_actual_some_sparse_produced_code_paid_alternative_with_blank_credit_with_budget_layers
      M N gain trace sourceLowest sourceClauseB sourceForests sourceLifespans sourceLayerCap
      budgetLayers budget R empty ordered sel lower full noTwo lowerLayer cap closed positive reduction
      numericConstants originalD input cTwo cThree cFour sparseThreshold constants cEight
      threePower fourPower fivePower large nonweakLarge six seven fiveEight fiveThin hierarchy scale
      tenPower twelvePower rootConstants thirteen rootSmall gainSmall halfDensity threshold
      measurable phases code produced branch
  refine ⟨classified, lowerNoWeak, ?_⟩
  rcases alternative with kept | ⟨output, image, owners, ownerPaid⟩
  · refine ⟨none, ?_, fun _ => kept, ?_⟩
    · intro tally impossible
      cases impossible
    · intro tally impossible
      cases impossible
  · have completedRead :
        (word.trace leaf.1).IsCompletedOriginalLayerRefinement rfl completedLayers.toList := by
      dsimp only [word, actualNonweakProfileAssembledWord]
      exact completed
    obtain ⟨_epsilonRead, pairs, cardinal, _carrier, _physical, _apart, _owned, chosenGain⟩ :=
      q97_actual_halfband_profile_word_chosen_owner_root_paid_gain_with_normal_suffix_of_completed_layers
        sourceClauseB sourceForests sourceLifespans sourceNoTwo one completedLayers ownerLayers sourceCaps input originalD rfl
        word leaf completedRead R empty cap ordered closed positive lowerLayer sel.zetaU cutoff
        output owners image sourceLowest sourceLayerCap
    rcases chosenGain with blank | ⟨_layer, _chosen, result, _density, suffix, tally, _program,
      _prefixStart, _remaining, _suffixStart, whole, steps, suffixShapes, _four, _suffixCost,
      tallyClass, _bad, _score, finalScore⟩
    · refine ⟨none, ?_, fun _ => blankNine blank, ?_⟩
      · intro tally impossible
        cases impossible
      · intro tally impossible
        cases impossible
    · have sameContext :
          (⟨(q1218_actual_prefix_splittingData (word.trace leaf.1) originalD).eps,
            (goodnessContext input word leaf).restriction,
            (word.target leaf.1).links, (word.target leaf.1).layers⟩ :
            GoodnessContext d (word.target leaf.1).incidence) = goodnessContext input word leaf := by
        exact congrArg (fun epsilon : ℝ =>
          (⟨epsilon, (goodnessContext input word leaf).restriction,
            (word.target leaf.1).links, (word.target leaf.1).layers⟩ :
            GoodnessContext d (word.target leaf.1).incidence)) _epsilonRead
      rw [sameContext] at tallyClass
      have noB := some_completed_tally_no_thirtyThreeB N
        (N.data.incidence.isRegular_of_isFull full) result suffix tally steps suffixShapes
      have familyPaid : constants.cThirteen⁻¹ * ((⟨M, gain⟩ : InitialGainMolecule).definition71Rho : ℝ) ≤
          (upsilon d ^ 2 /
            (8 * (upsilon d * ((parameters.recollisionCap : ℝ) + 1) + (d : ℝ)) * (parameters.L : ℝ))) *
            (pairs.card : ℝ) - ((d : ℝ) - 1) *
              ((2 * M.data.layers.rootLineNumber + 3 * trace.stepCount +
                2 * ((parameters.recollisionCap + 1) *
                  layerSelectionTotalRecollisions M.data.layers M.wellFormed.bondOrientation) : ℕ) : ℝ) := by
        rw [cardinal]
        simpa only [word, actualNonweakProfileAssembledWord,
          Proposition97Blueprint.inheritedGain, q97ActualNonweakProfileNative] using ownerPaid
      refine ⟨some tally, ?_, ?_, ?_⟩
      · intro actual equal
        have same : tally = actual := Option.some.inj equal
        subst actual
        exact whole
      · intro impossible
        cases impossible
      · intro actual equal
        have same : tally = actual := Option.some.inj equal
        subst actual
        refine ⟨tallyClass, noB, ?_⟩
        intro replacements oldLegal replacementWhole nextLeaf same replaced
        apply some_nine_of_corrected_score constants input
          (actualLeafReplacementWord input word replacements) nextLeaf
        exact familyPaid.trans (finalScore replacements oldLegal replacementWhole nextLeaf same replaced)
/-- The original filtered-prefix entry projects the same core once. -/
theorem q97_actual_some_sparse_produced_code_replacement_entry
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (gain : InitialGainSet M.data) (trace : ODeletionPrefix M.data N.data)
    (sourceLowest : M.data.layers.bounds.ellLo = 1)
    (sourceClauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (sourceLifespans : M.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (sourceNoTwo : M.data.incidence.NoTwoOvSegments)
    (sourceLayerCap : M.data.layers.bounds.ellHi ≤ parameters.L)
    (one : AtomLayer M.data.layers.bounds)
    (sourceCaps : ∀ layer ∈ (Finset.univ.filter
        (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)),
      ∀ cluster : M.data.ExactLayerCluster layer,
        M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster ≤
          (parameters.recollisionCap : ℤ))
    (completed : trace.IsCompletedOriginalLayerRefinement rfl
      (Finset.univ.filter
        (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)).toList)
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ (Finset.univ.filter
        (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)),
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ first second, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first)) {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (cutoff : sel.zetaU.layer = AtomLayer.cast trace.bounds_eq one)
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
    let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace
      (R.atomsThinIcc lowerLayer sel.zetaU) (q97ActualFreeSparseSourceData M.data originalD)
    let word := actualNonweakProfileAssembledWord gain input.full trace splitting measurable phases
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
        q97ActualSomeSparseReplacementEntry constants input word leaf := by
  exact q97_actual_some_sparse_produced_code_replacement_entry_with_prefix_lineage (parameters := parameters) M N gain trace sourceLowest sourceClauseB sourceForests
    sourceLifespans sourceNoTwo sourceLayerCap one (Finset.univ.filter (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)) (by intro layer member; exact member) (Finset.univ.filter (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)) sourceCaps completed
    budget R empty ordered (K := K) sel cutoff lower full
    noTwo lowerLayer cap closed positive reduction numericConstants (factorFamily := factorFamily) (d := d)
    originalD input cTwo cThree cFour sparseThreshold constants cEight threePower
    fourPower fivePower large nonweakLarge six seven fiveEight fiveThin hierarchy
    scale tenPower twelvePower rootConstants thirteen rootSmall gainSmall halfDensity threshold
    measurable phases code produced


end
end Boltzmann.HardSphere.Proposition97Qualified
