module

public import Boltzmann.Estimates.Prop97ActualSomeNonweakProfileOwnerChoice13
public import Boltzmann.Estimates.Prop97ActualSelectedLayerRootPaidCompletion
public import Boltzmann.Estimates.Prop97ActualLeafReplacementGainReadback
public import Boltzmann.Estimates.Prop1217ActualCertifiedChargeRefinementSourceClauses
public import Boltzmann.Estimates.Prop1217ActualPrimitivePortCellSplittingSourceClauses
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop1217ActualUniformDenseOwnedPairFamilySourceClauses
public import Boltzmann.Estimates.Prop1217CompletedOriginalChoiceOneRunSourceClauses
public import Boltzmann.Estimates.Prop1217CompletedOriginalFamilyChoiceOneRunSourceClauses
public import Boltzmann.Estimates.Prop1217OriginalComponentChoiceOneTallySourceClauses
public import Boltzmann.Estimates.Prop97ActualClassAtomLogBoundSourceClauses
public import Boltzmann.Estimates.Prop97ActualLeafPhaseWordAssemblySourceClauses
public import Boltzmann.Estimates.Prop97ActualPrefixComponentEmptyBudgetSourceClauses
public import Boltzmann.Estimates.Prop97ClassSizeBoundsSourceClauses

/-!
# The same SOME owner Run, completed and read in the actual Word

The once-produced profile owners choose only an original completed layer.
The same Choice13 Run is completed once by the published UP/DOWN producer.
Positive Four credit leaves the genuine suffix/EMPTY coefficient d-1.
A same-leaf replacement reader transports that actual tally to the final
Word, retaining the original source, physical restriction and initial gain.
The empty-support alternative and all root/deletion/recollision debts remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- A certificate of this chosen partial Run's actual completion. Its
final Word estimate is conditional only on reading this exact tally at
this exact old leaf, not on a desired count, class or gain estimate. -/
def q97ActualSomeChosenOwnerCompletedGain
    {source : InitialGainMolecule} {factorFamily : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source factorFamily d epsilon)
    (word : Word source d) (leaf : Leaf word)
    (one : AtomLayer source.molecule.data.layers.bounds)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (family : Finset ((word.target leaf.1).incidence.Atom × (word.target leaf.1).incidence.Atom))
    (gamma L : ℕ) : Prop :=
  let N := word.target leaf.1
  let trace := word.trace leaf.1
  let D := q1218_actual_prefix_splittingData trace originalD
  let support := (goodnessContext input word leaf).restriction
  let ctx : GoodnessContext d N.incidence := ⟨D.eps, support, N.links, N.layers⟩
  let chosen := Finset.univ.filter
    (fun layer : AtomLayer source.molecule.data.layers.bounds => layer.val ≤ one.val)
  let cost := 2 * source.molecule.data.layers.rootLineNumber + 3 * trace.stepCount +
    2 * ((gamma + 1) * layerSelectionTotalRecollisions source.molecule.data.layers
      source.molecule.wellFormed.bondOrientation)
  let theta := upsilon d ^ 2 / (8 * (upsilon d * ((gamma : ℝ) + 1) + (d : ℝ)) * (L : ℝ))
  support = ∅ ∨ ∃ layer : AtomLayer source.molecule.data.layers.bounds, layer ∈ chosen ∧
    let targetLayer := AtomLayer.cast trace.bounds_eq layer
    let fiber := family.filter (fun pr => N.layers.atomLayer pr.1 = targetLayer)
    ∃ result : ActualUniformOriginalChoice13Runs N (N.layers.atomsAt targetLayer) D support fiber gamma,
      family.card ≤ L * fiber.card ∧
      let Q := actualNativePrimitivePortChoice13Run result
      ∃ (suffix T : N.incidence.proposition1217Tally),
        q97ActualPrimitivePortRunProgram N d Q ∧ Q.start = Finset.univ ∧
        Q.remaining = Finset.univ \
          (result.selected.image (N.incidence.componentOfClass (N.layers.atomsAt targetLayer))).biUnion id ∧
        suffix.start = Q.remaining ∧ T.start = Finset.univ ∧
        T.steps = Q.steps ++ suffix.steps ∧
        T.fourCount = Q.fourCount + suffix.fourCount ∧
        suffix.fourCount + GoodnessContext.emptyEndCount N.incidence ≤ cost ∧
        (∀ i X, (q1217TallyComponents T)[i]? = some X →
          InitialGainGoodness.Component.IsGood (inheritedGain word leaf) ctx
              ((q1217TallyComponents T).take i) X ∨
            InitialGainGoodness.Component.IsNormal (inheritedGain word leaf) ctx
              ((q1217TallyComponents T).take i) X ∨ GoodnessContext.IsBad X) ∧
        GoodnessContext.badCount (q1217TallyComponents T) ≤ Q.fourCount + cost ∧
        theta * (family.card : ℝ) - ((d : ℝ) - 1) * (cost : ℝ) ≤
          proposition1217Gain d (ctx.goodCount (q1217TallyComponents T)) T.fourCount +
            (T.fourCount : ℝ) - ((d : ℝ) - 1) *
              (GoodnessContext.emptyEndCount N.incidence : ℝ) ∧
        (∀ (replacements : ∀ old : Leaf word,
            Option (word.target old.1).incidence.proposition1217Tally)
          (_oldLegal : ∀ old : Leaf word, old.2.Legal (initialState (word.target old.1)))
          (_whole : ∀ old tally, replacements old = some tally → tally.start = Finset.univ)
          (nextLeaf : Leaf (actualLeafReplacementWord input word replacements)),
          actualLeafReplacementWordOldLeaf input word replacements nextLeaf = leaf →
          replacements leaf = some T →
          theta * (family.card : ℝ) - ((d : ℝ) - 1) * (cost : ℝ) ≤
            (upsilon d / 2) *
                (goodCount input (actualLeafReplacementWord input word replacements) nextLeaf : ℝ) -
              ((d : ℝ) - 1) *
                (badCount (actualLeafReplacementWord input word replacements) nextLeaf : ℝ))

/-- The SAME completion retains its actual suffix normal shapes. -/
def q97ActualSomeChosenOwnerCompletedGainWithNormalSuffix
    {source : InitialGainMolecule} {factorFamily : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source factorFamily d epsilon)
    (word : Word source d) (leaf : Leaf word)
    (one : AtomLayer source.molecule.data.layers.bounds)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (family : Finset ((word.target leaf.1).incidence.Atom × (word.target leaf.1).incidence.Atom))
    (gamma L : ℕ) : Prop :=
  let N := word.target leaf.1
  let trace := word.trace leaf.1
  let D := q1218_actual_prefix_splittingData trace originalD
  let support := (goodnessContext input word leaf).restriction
  let ctx : GoodnessContext d N.incidence := ⟨D.eps, support, N.links, N.layers⟩
  let chosen := Finset.univ.filter
    (fun layer : AtomLayer source.molecule.data.layers.bounds => layer.val ≤ one.val)
  let cost := 2 * source.molecule.data.layers.rootLineNumber + 3 * trace.stepCount +
    2 * ((gamma + 1) * layerSelectionTotalRecollisions source.molecule.data.layers
      source.molecule.wellFormed.bondOrientation)
  let theta := upsilon d ^ 2 / (8 * (upsilon d * ((gamma : ℝ) + 1) + (d : ℝ)) * (L : ℝ))
  support = ∅ ∨ ∃ layer : AtomLayer source.molecule.data.layers.bounds, layer ∈ chosen ∧
    let targetLayer := AtomLayer.cast trace.bounds_eq layer
    let fiber := family.filter (fun pr => N.layers.atomLayer pr.1 = targetLayer)
    ∃ result : ActualUniformOriginalChoice13Runs N (N.layers.atomsAt targetLayer) D support fiber gamma,
      family.card ≤ L * fiber.card ∧
      let Q := actualNativePrimitivePortChoice13Run result
      ∃ (suffix T : N.incidence.proposition1217Tally),
        q97ActualPrimitivePortRunProgram N d Q ∧ Q.start = Finset.univ ∧
        Q.remaining = Finset.univ \
          (result.selected.image (N.incidence.componentOfClass (N.layers.atomsAt targetLayer))).biUnion id ∧
        suffix.start = Q.remaining ∧ T.start = Finset.univ ∧
        T.steps = Q.steps ++ suffix.steps ∧
        (∀ sa ∈ suffix.steps, N.incidence.PieceIsTwo sa.1 sa.2 ∨
          N.incidence.PieceIsThree sa.1 sa.2 ∨ N.incidence.PieceIsFour sa.1 sa.2 ∨
            N.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
        T.fourCount = Q.fourCount + suffix.fourCount ∧
        suffix.fourCount + GoodnessContext.emptyEndCount N.incidence ≤ cost ∧
        (∀ i X, (q1217TallyComponents T)[i]? = some X →
          InitialGainGoodness.Component.IsGood (inheritedGain word leaf) ctx
              ((q1217TallyComponents T).take i) X ∨
            InitialGainGoodness.Component.IsNormal (inheritedGain word leaf) ctx
              ((q1217TallyComponents T).take i) X ∨ GoodnessContext.IsBad X) ∧
        GoodnessContext.badCount (q1217TallyComponents T) ≤ Q.fourCount + cost ∧
        theta * (family.card : ℝ) - ((d : ℝ) - 1) * (cost : ℝ) ≤
          proposition1217Gain d (ctx.goodCount (q1217TallyComponents T)) T.fourCount +
            (T.fourCount : ℝ) - ((d : ℝ) - 1) *
              (GoodnessContext.emptyEndCount N.incidence : ℝ) ∧
        (∀ (replacements : ∀ old : Leaf word,
            Option (word.target old.1).incidence.proposition1217Tally)
          (_oldLegal : ∀ old : Leaf word, old.2.Legal (initialState (word.target old.1)))
          (_whole : ∀ old tally, replacements old = some tally → tally.start = Finset.univ)
          (nextLeaf : Leaf (actualLeafReplacementWord input word replacements)),
          actualLeafReplacementWordOldLeaf input word replacements nextLeaf = leaf →
          replacements leaf = some T →
          theta * (family.card : ℝ) - ((d : ℝ) - 1) * (cost : ℝ) ≤
            (upsilon d / 2) *
                (goodCount input (actualLeafReplacementWord input word replacements) nextLeaf : ℝ) -
              ((d : ℝ) - 1) *
                (badCount (actualLeafReplacementWord input word replacements) nextLeaf : ℝ))

private theorem completed_normal_suffix_forget
    {source : InitialGainMolecule} {factorFamily : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source factorFamily d epsilon)
    (word : Word source d) (leaf : Leaf word)
    (one : AtomLayer source.molecule.data.layers.bounds)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (family : Finset ((word.target leaf.1).incidence.Atom × (word.target leaf.1).incidence.Atom))
    (gamma L : ℕ)
    (actual : q97ActualSomeChosenOwnerCompletedGainWithNormalSuffix
      input word leaf one originalD family gamma L) :
    q97ActualSomeChosenOwnerCompletedGain input word leaf one originalD family gamma L := by
  rcases actual with empty | ⟨layer, chosen, result, density, suffix, T, program,
    start, remaining, suffixStart, whole, steps, _suffixShapes, four, suffixCost,
    classified, bad, score, finalScore⟩
  · exact Or.inl empty
  · exact Or.inr ⟨layer, chosen, result, density, suffix, T, program, start, remaining,
      suffixStart, whole, steps, four, suffixCost, classified, bad, score, finalScore⟩


private theorem same_leaf_tally_score
    {source : InitialGainMolecule} {factorFamily : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source factorFamily d epsilon)
    (word : Word source d) (leaf : Leaf word)
    (T : (word.target leaf.1).incidence.proposition1217Tally)
    (lower : ℝ)
    (bound : lower ≤ proposition1217Gain d
        ((goodnessContext input word leaf).goodCount (q1217TallyComponents T)) T.fourCount +
      (T.fourCount : ℝ) - ((d : ℝ) - 1) *
        (GoodnessContext.emptyEndCount (word.target leaf.1).incidence : ℝ)) :
    ∀ (replacements : ∀ old : Leaf word,
        Option (word.target old.1).incidence.proposition1217Tally)
      (_oldLegal : ∀ old : Leaf word, old.2.Legal (initialState (word.target old.1)))
      (_whole : ∀ old tally, replacements old = some tally → tally.start = Finset.univ)
      (nextLeaf : Leaf (actualLeafReplacementWord input word replacements)),
      actualLeafReplacementWordOldLeaf input word replacements nextLeaf = leaf →
      replacements leaf = some T →
      lower ≤ (upsilon d / 2) *
          (goodCount input (actualLeafReplacementWord input word replacements) nextLeaf : ℝ) -
        ((d : ℝ) - 1) *
          (badCount (actualLeafReplacementWord input word replacements) nextLeaf : ℝ) := by
  intro replacements oldLegal whole nextLeaf same replaced
  cases same
  exact bound.trans (actual_leaf_replacement_word_tally_score_with_four
    input word replacements oldLegal whole nextLeaf T replaced)

private theorem completed_chosen_gain_with_normal_suffix
    {source : InitialGainMolecule} {factorFamily : Family} {d : ℕ} {epsilon : ℝ}
    {parameters : MoleculeData.Definition320Parameters}
    (input : QualifiedSourceInput source factorFamily d epsilon)
    (word : Word source d) (leaf : Leaf word)
    (one : AtomLayer source.molecule.data.layers.bounds)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (epsilonRead : originalD.eps = epsilon)
    (clauseB : ∀ layer, source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
    (forests : ∀ layer, source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
    (lifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (R : (word.target leaf.1).layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (parent : ∀ first second, (word.target leaf.1).incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first))
    (closed : ∀ layer, (word.target leaf.1).incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer (word.target leaf.1).layers.bounds, ∀ k : ℕ, 1 ≤ k →
      (word.target leaf.1).incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions (word.target leaf.1).layers
          (word.trace leaf.1).target_wellFormed.bondOrientation layer)
    (family : Finset ((word.target leaf.1).incidence.Atom × (word.target leaf.1).incidence.Atom))
    (chosenGain :
      let trace := word.trace leaf.1
      let N : LabeledMolecule :=
        { data := word.target leaf.1
          wellFormed := trace.target_wellFormed
          labels := ⟨trace.lineEquiv.symm.toEmbedding.trans source.molecule.labels.toEmbedding⟩ }
      q97ActualChosenOwnerFamilyChoice13Gain source.molecule N one trace
        (q1218_actual_prefix_splittingData trace originalD)
        (goodnessContext input word leaf).restriction family parameters.recollisionCap parameters.L) :
    q97ActualSomeChosenOwnerCompletedGainWithNormalSuffix input word leaf one originalD family
      parameters.recollisionCap parameters.L := by
  let trace := word.trace leaf.1
  let N : LabeledMolecule :=
    { data := word.target leaf.1
      wellFormed := trace.target_wellFormed
      labels := ⟨trace.lineEquiv.symm.toEmbedding.trans source.molecule.labels.toEmbedding⟩ }
  let D := q1218_actual_prefix_splittingData trace originalD
  let support := (goodnessContext input word leaf).restriction
  let ctx : GoodnessContext d N.data.incidence := ⟨D.eps, support, N.data.links, N.data.layers⟩
  let cost := 2 * source.molecule.data.layers.rootLineNumber + 3 * trace.stepCount +
    2 * ((parameters.recollisionCap + 1) *
      layerSelectionTotalRecollisions source.molecule.data.layers source.molecule.wellFormed.bondOrientation)
  let theta := upsilon d ^ 2 /
    (8 * (upsilon d * ((parameters.recollisionCap : ℝ) + 1) + (d : ℝ)) * (parameters.L : ℝ))
  rcases chosenGain with emptySupport | ⟨layer, inChosen, result, density,
      _oneProgram, _threeProgram, _sameEnd, _start, _remaining, program, gainBound⟩
  · exact Or.inl emptySupport
  · let targetLayer := AtomLayer.cast trace.bounds_eq layer
    let fiber := family.filter (fun pr => N.data.layers.atomLayer pr.1 = targetLayer)
    let Q := actualNativePrimitivePortChoice13Run result
    obtain ⟨suffix, T, remaining, suffixStart, whole, steps, four,
        _upperCost, suffixCost, suffixShapes, classified, bad, good, _paid, _operation⟩ :=
      q97_actual_uniform_choice13_root_paid_completion source N clauseB forests lifespans trace
        (trace.target_isFull input.full) (q1218_actual_prefix_noTwo trace noTwo)
        parameters.recollisionCap R empty cap parent closed positive targetLayer D support fiber result
        (inheritedGain word leaf)
    have goodReal : (ctx.goodCount (Q.steps.map (fun sa =>
        (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2)) : ℝ) ≤
        (ctx.goodCount (q1217TallyComponents T) : ℝ) := by exact_mod_cast good
    have goodCredit := mul_le_mul_of_nonneg_left goodReal
      (div_nonneg (upsilon_pos d).le (by norm_num : (0 : ℝ) ≤ 2))
    have fourReal : (T.fourCount : ℝ) = (Q.fourCount : ℝ) + (suffix.fourCount : ℝ) := by
      exact_mod_cast four
    have prefixGain : proposition1217Gain d
        (ctx.goodCount (Q.steps.map (fun sa =>
          (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2))) Q.fourCount ≤
        proposition1217Gain d (ctx.goodCount (q1217TallyComponents T)) T.fourCount +
          (d : ℝ) * (suffix.fourCount : ℝ) := by
      dsimp only [proposition1217Gain]
      rw [four]
      simp only [Nat.cast_add]
      nlinarith only [goodCredit]
    have suffixReal : (suffix.fourCount : ℝ) +
        (GoodnessContext.emptyEndCount N.data.incidence : ℝ) ≤ (cost : ℝ) := by
      exact_mod_cast suffixCost
    have dimension : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast input.dimension
    have nonnegative : 0 ≤ (d : ℝ) - 1 := by linarith only [dimension]
    have debt := mul_le_mul_of_nonneg_left suffixReal nonnegative
    have prefixFour : (0 : ℝ) ≤ (Q.fourCount : ℝ) := Nat.cast_nonneg _
    have score : theta * (family.card : ℝ) - ((d : ℝ) - 1) * (cost : ℝ) ≤
        proposition1217Gain d (ctx.goodCount (q1217TallyComponents T)) T.fourCount +
          (T.fourCount : ℝ) - ((d : ℝ) - 1) *
            (GoodnessContext.emptyEndCount N.data.incidence : ℝ) := by
      nlinarith only [gainBound, prefixGain, fourReal, debt, prefixFour]
    have contextSame : ctx = goodnessContext input word leaf :=
      congrArg (fun eps : ℝ =>
        (⟨eps, support, N.data.links, N.data.layers⟩ : GoodnessContext d N.data.incidence)) epsilonRead
    have finalScore := same_leaf_tally_score input word leaf T
      (theta * (family.card : ℝ) - ((d : ℝ) - 1) * (cost : ℝ))
      (by simpa only [contextSame] using score)
    refine Or.inr ⟨layer, inChosen, result, density, suffix, T, program,
      _start, remaining, suffixStart, whole, steps, suffixShapes, four, suffixCost, classified, bad, score, ?_⟩
    exact finalScore

private theorem completed_chosen_gain
    {source : InitialGainMolecule} {factorFamily : Family} {d : ℕ} {epsilon : ℝ}
    {parameters : MoleculeData.Definition320Parameters}
    (input : QualifiedSourceInput source factorFamily d epsilon)
    (word : Word source d) (leaf : Leaf word)
    (one : AtomLayer source.molecule.data.layers.bounds)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (epsilonRead : originalD.eps = epsilon)
    (clauseB : ∀ layer, source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
    (forests : ∀ layer, source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
    (lifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (R : (word.target leaf.1).layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (parent : ∀ first second, (word.target leaf.1).incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first))
    (closed : ∀ layer, (word.target leaf.1).incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer (word.target leaf.1).layers.bounds, ∀ k : ℕ, 1 ≤ k →
      (word.target leaf.1).incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions (word.target leaf.1).layers
          (word.trace leaf.1).target_wellFormed.bondOrientation layer)
    (family : Finset ((word.target leaf.1).incidence.Atom × (word.target leaf.1).incidence.Atom))
    (chosenGain :
      let trace := word.trace leaf.1
      let N : LabeledMolecule :=
        { data := word.target leaf.1
          wellFormed := trace.target_wellFormed
          labels := ⟨trace.lineEquiv.symm.toEmbedding.trans source.molecule.labels.toEmbedding⟩ }
      q97ActualChosenOwnerFamilyChoice13Gain source.molecule N one trace
        (q1218_actual_prefix_splittingData trace originalD)
        (goodnessContext input word leaf).restriction family parameters.recollisionCap parameters.L) :
    q97ActualSomeChosenOwnerCompletedGain input word leaf one originalD family
      parameters.recollisionCap parameters.L := by
  exact completed_normal_suffix_forget input word leaf one originalD family
    parameters.recollisionCap parameters.L
    (completed_chosen_gain_with_normal_suffix input word leaf one originalD epsilonRead clauseB
      forests lifespans noTwo R empty cap parent closed positive family chosenGain)

/-- Complete the actual SAME-leaf owner Run, with the original clauses
paying its true Four/EMPTY debt. The output retains its literal owner
family and chosen layer, and reads the same tally in an actual replacement
Word. Neither desired classification nor gain/count bounds are premises. -/
theorem q97_actual_halfband_profile_word_chosen_owner_root_paid_gain_with_normal_suffix_of_completed_layers
    {source : InitialGainMolecule} {factorFamily : Family} {d : ℕ} {epsilon : ℝ}
    {parameters : MoleculeData.Definition320Parameters}
    (sourceClauseB : ∀ layer, source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
    (sourceForests : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
      source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
    (sourceLifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (one : AtomLayer source.molecule.data.layers.bounds)
    (completedLayers : Finset (AtomLayer source.molecule.data.layers.bounds))
    (ownerLayers : (Finset.univ.filter
        (fun layer : AtomLayer source.molecule.data.layers.bounds => layer.val ≤ one.val)) ⊆ completedLayers)
    (sourceCaps : ∀ layer ∈ completedLayers,
      ∀ cluster : source.molecule.data.ExactLayerCluster layer,
        source.molecule.data.exactLayerClusterRecollisionNumber source.molecule.wellFormed layer cluster ≤
          (parameters.recollisionCap : ℤ))
    (input : QualifiedSourceInput source factorFamily d epsilon)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (originalEpsilon : originalD.eps = epsilon)
    (word : Word source d) (leaf : Leaf word)
    (completed : (word.trace leaf.1).IsCompletedOriginalLayerRefinement rfl completedLayers.toList)
    (R : (word.target leaf.1).layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (parent : ∀ first second, (word.target leaf.1).incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first))
    (closed : ∀ layer, (word.target leaf.1).incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer (word.target leaf.1).layers.bounds, ∀ k : ℕ, 1 ≤ k →
      (word.target leaf.1).incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions (word.target leaf.1).layers
          (word.trace leaf.1).target_wellFormed.bondOrientation layer)
    (lower upper : ThinLayer (word.target leaf.1).layers.bounds)
    (cutoff : upper.layer = AtomLayer.cast (word.trace leaf.1).bounds_eq one)
    (output : OperationTree.State
      (generalCutOutputData (word.target leaf.1) (word.trace leaf.1).target_wellFormed
        (R.atomsThinIcc lower upper) true).incidence
      (Definition94Variables d
        (generalCutOutputData (word.target leaf.1) (word.trace leaf.1).target_wellFormed
          (R.atomsThinIcc lower upper) true).incidence))
    (owners : q97ActualProfileOwnerFamily (word.target leaf.1) (word.trace leaf.1).target_wellFormed
      (R.atomsThinIcc lower upper) (q1218_actual_prefix_splittingData (word.trace leaf.1) originalD)
      epsilon
      (q1217ActualOutputGain (word.target leaf.1) (word.trace leaf.1).target_wellFormed
        (R.atomsThinIcc lower upper) (inheritedGain word leaf) true) output)
    (image : q1217ActualOutputState (word.target leaf.1) (word.trace leaf.1).target_wellFormed
        (R.atomsThinIcc lower upper) true d ''
      (goodnessContext input word leaf).restriction ⊆ output.restriction)
    (lowest : source.molecule.data.layers.bounds.ellLo = 1)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ parameters.L) :
    let N := word.target leaf.1
    let wf := (word.trace leaf.1).target_wellFormed
    let trace := word.trace leaf.1
    let D := q1218_actual_prefix_splittingData trace originalD
    let A := R.atomsThinIcc lower upper
    let F := generalCutOutputData N wf A true
    let gain := q1217ActualOutputGain N wf A (inheritedGain word leaf) true
    let decode := fun a : F.incidence.Atom => (generalCutOutputAtomEquiv N wf A true a).val
    let bad := q1217FinalBadIndices F gain
      (⟨epsilon, output.restriction, F.links, F.layers⟩ : GoodnessContext d F.incidence) output.molecule
    D.eps = epsilon ∧ ∃ family : Finset (N.incidence.Atom × N.incidence.Atom),
      family.card = bad.card ∧
      family.image pairAtoms = bad.image (fun i => (output.molecule[i.val]).atoms.image decode) ∧
      (∀ pr ∈ family, pr.1 ∈ A ∧ pr.2 ∈ A ∧
        N.layers.atomLayer pr.1 = N.layers.atomLayer pr.2 ∧
        N.incidence.PrimitivePair N.layers pr.1 pr.2 ∧
        N.incidence.ActualUniformStrongPairPorts D
          (goodnessContext input word leaf).restriction pr.1 pr.2) ∧
      (∀ pr ∈ family, ∀ other ∈ family, pr ≠ other →
        Disjoint (pairAtoms pr) (pairAtoms other)) ∧
      (∀ pr ∈ family, ∃ layer ∈ (Finset.univ.filter
          (fun layer : AtomLayer source.molecule.data.layers.bounds => layer.val ≤ one.val)),
        N.layers.atomLayer pr.1 = AtomLayer.cast trace.bounds_eq layer) ∧
      q97ActualSomeChosenOwnerCompletedGainWithNormalSuffix input word leaf one originalD family
        parameters.recollisionCap parameters.L := by
  intro N wf trace D A F gain decode bad
  obtain ⟨epsilonRead, family, cardinal, carrier, physical, apart, owned, chosen⟩ :=
    q97_actual_halfband_profile_word_chosen_owner_choice13_gain_of_completed_layers
      sourceForests sourceNoTwo one completedLayers ownerLayers sourceCaps input originalD originalEpsilon word leaf completed R lower upper cutoff
      output owners image lowest highest
  refine ⟨epsilonRead, family, cardinal, carrier, physical, apart, owned, ?_⟩
  exact completed_chosen_gain_with_normal_suffix input word leaf one originalD originalEpsilon sourceClauseB
    sourceForests sourceLifespans sourceNoTwo R empty cap parent closed positive family chosen

/-- Exact historical normal-suffix head: apply the same once-produced
completion with its original actual layer list. -/
theorem q97_actual_halfband_profile_word_chosen_owner_root_paid_gain_with_normal_suffix
    {source : InitialGainMolecule} {factorFamily : Family} {d : ℕ} {epsilon : ℝ}
    {parameters : MoleculeData.Definition320Parameters}
    (sourceClauseB : ∀ layer, source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
    (sourceForests : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
      source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
    (sourceLifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (one : AtomLayer source.molecule.data.layers.bounds)
    (sourceCaps : ∀ layer ∈ (Finset.univ.filter
        (fun layer : AtomLayer source.molecule.data.layers.bounds => layer.val ≤ one.val)),
      ∀ cluster : source.molecule.data.ExactLayerCluster layer,
        source.molecule.data.exactLayerClusterRecollisionNumber source.molecule.wellFormed layer cluster ≤
          (parameters.recollisionCap : ℤ))
    (input : QualifiedSourceInput source factorFamily d epsilon)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (originalEpsilon : originalD.eps = epsilon)
    (word : Word source d) (leaf : Leaf word)
    (completed : (word.trace leaf.1).IsCompletedOriginalLayerRefinement rfl
      (Finset.univ.filter
        (fun layer : AtomLayer source.molecule.data.layers.bounds => layer.val ≤ one.val)).toList)
    (R : (word.target leaf.1).layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (parent : ∀ first second, (word.target leaf.1).incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first))
    (closed : ∀ layer, (word.target leaf.1).incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer (word.target leaf.1).layers.bounds, ∀ k : ℕ, 1 ≤ k →
      (word.target leaf.1).incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions (word.target leaf.1).layers
          (word.trace leaf.1).target_wellFormed.bondOrientation layer)
    (lower upper : ThinLayer (word.target leaf.1).layers.bounds)
    (cutoff : upper.layer = AtomLayer.cast (word.trace leaf.1).bounds_eq one)
    (output : OperationTree.State
      (generalCutOutputData (word.target leaf.1) (word.trace leaf.1).target_wellFormed
        (R.atomsThinIcc lower upper) true).incidence
      (Definition94Variables d
        (generalCutOutputData (word.target leaf.1) (word.trace leaf.1).target_wellFormed
          (R.atomsThinIcc lower upper) true).incidence))
    (owners : q97ActualProfileOwnerFamily (word.target leaf.1) (word.trace leaf.1).target_wellFormed
      (R.atomsThinIcc lower upper) (q1218_actual_prefix_splittingData (word.trace leaf.1) originalD)
      epsilon
      (q1217ActualOutputGain (word.target leaf.1) (word.trace leaf.1).target_wellFormed
        (R.atomsThinIcc lower upper) (inheritedGain word leaf) true) output)
    (image : q1217ActualOutputState (word.target leaf.1) (word.trace leaf.1).target_wellFormed
        (R.atomsThinIcc lower upper) true d ''
      (goodnessContext input word leaf).restriction ⊆ output.restriction)
    (lowest : source.molecule.data.layers.bounds.ellLo = 1)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ parameters.L) :
    let N := word.target leaf.1
    let wf := (word.trace leaf.1).target_wellFormed
    let trace := word.trace leaf.1
    let D := q1218_actual_prefix_splittingData trace originalD
    let A := R.atomsThinIcc lower upper
    let F := generalCutOutputData N wf A true
    let gain := q1217ActualOutputGain N wf A (inheritedGain word leaf) true
    let decode := fun a : F.incidence.Atom => (generalCutOutputAtomEquiv N wf A true a).val
    let bad := q1217FinalBadIndices F gain
      (⟨epsilon, output.restriction, F.links, F.layers⟩ : GoodnessContext d F.incidence) output.molecule
    D.eps = epsilon ∧ ∃ family : Finset (N.incidence.Atom × N.incidence.Atom),
      family.card = bad.card ∧
      family.image pairAtoms = bad.image (fun i => (output.molecule[i.val]).atoms.image decode) ∧
      (∀ pr ∈ family, pr.1 ∈ A ∧ pr.2 ∈ A ∧
        N.layers.atomLayer pr.1 = N.layers.atomLayer pr.2 ∧
        N.incidence.PrimitivePair N.layers pr.1 pr.2 ∧
        N.incidence.ActualUniformStrongPairPorts D
          (goodnessContext input word leaf).restriction pr.1 pr.2) ∧
      (∀ pr ∈ family, ∀ other ∈ family, pr ≠ other →
        Disjoint (pairAtoms pr) (pairAtoms other)) ∧
      (∀ pr ∈ family, ∃ layer ∈ (Finset.univ.filter
          (fun layer : AtomLayer source.molecule.data.layers.bounds => layer.val ≤ one.val)),
        N.layers.atomLayer pr.1 = AtomLayer.cast trace.bounds_eq layer) ∧
      q97ActualSomeChosenOwnerCompletedGainWithNormalSuffix input word leaf one originalD family
        parameters.recollisionCap parameters.L := by
  exact q97_actual_halfband_profile_word_chosen_owner_root_paid_gain_with_normal_suffix_of_completed_layers sourceClauseB sourceForests sourceLifespans sourceNoTwo one
    (Finset.univ.filter
        (fun layer : AtomLayer source.molecule.data.layers.bounds => layer.val ≤ one.val)) (Finset.Subset.refl _) sourceCaps input originalD originalEpsilon
    word leaf completed R empty cap parent closed positive lower upper cutoff output owners image lowest highest

/-- Compatibility projection of the same once-produced normal-suffix completion. -/
theorem q97_actual_halfband_profile_word_chosen_owner_root_paid_gain
    {source : InitialGainMolecule} {factorFamily : Family} {d : ℕ} {epsilon : ℝ}
    {parameters : MoleculeData.Definition320Parameters}
    (sourceClauseB : ∀ layer, source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
    (sourceForests : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
      source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
    (sourceLifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (one : AtomLayer source.molecule.data.layers.bounds)
    (sourceCaps : ∀ layer ∈ (Finset.univ.filter
        (fun layer : AtomLayer source.molecule.data.layers.bounds => layer.val ≤ one.val)),
      ∀ cluster : source.molecule.data.ExactLayerCluster layer,
        source.molecule.data.exactLayerClusterRecollisionNumber source.molecule.wellFormed layer cluster ≤
          (parameters.recollisionCap : ℤ))
    (input : QualifiedSourceInput source factorFamily d epsilon)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (originalEpsilon : originalD.eps = epsilon)
    (word : Word source d) (leaf : Leaf word)
    (completed : (word.trace leaf.1).IsCompletedOriginalLayerRefinement rfl
      (Finset.univ.filter
        (fun layer : AtomLayer source.molecule.data.layers.bounds => layer.val ≤ one.val)).toList)
    (R : (word.target leaf.1).layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (parent : ∀ first second, (word.target leaf.1).incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first))
    (closed : ∀ layer, (word.target leaf.1).incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer (word.target leaf.1).layers.bounds, ∀ k : ℕ, 1 ≤ k →
      (word.target leaf.1).incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions (word.target leaf.1).layers
          (word.trace leaf.1).target_wellFormed.bondOrientation layer)
    (lower upper : ThinLayer (word.target leaf.1).layers.bounds)
    (cutoff : upper.layer = AtomLayer.cast (word.trace leaf.1).bounds_eq one)
    (output : OperationTree.State
      (generalCutOutputData (word.target leaf.1) (word.trace leaf.1).target_wellFormed
        (R.atomsThinIcc lower upper) true).incidence
      (Definition94Variables d
        (generalCutOutputData (word.target leaf.1) (word.trace leaf.1).target_wellFormed
          (R.atomsThinIcc lower upper) true).incidence))
    (owners : q97ActualProfileOwnerFamily (word.target leaf.1) (word.trace leaf.1).target_wellFormed
      (R.atomsThinIcc lower upper) (q1218_actual_prefix_splittingData (word.trace leaf.1) originalD)
      epsilon
      (q1217ActualOutputGain (word.target leaf.1) (word.trace leaf.1).target_wellFormed
        (R.atomsThinIcc lower upper) (inheritedGain word leaf) true) output)
    (image : q1217ActualOutputState (word.target leaf.1) (word.trace leaf.1).target_wellFormed
        (R.atomsThinIcc lower upper) true d ''
      (goodnessContext input word leaf).restriction ⊆ output.restriction)
    (lowest : source.molecule.data.layers.bounds.ellLo = 1)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ parameters.L) :
    let N := word.target leaf.1
    let wf := (word.trace leaf.1).target_wellFormed
    let trace := word.trace leaf.1
    let D := q1218_actual_prefix_splittingData trace originalD
    let A := R.atomsThinIcc lower upper
    let F := generalCutOutputData N wf A true
    let gain := q1217ActualOutputGain N wf A (inheritedGain word leaf) true
    let decode := fun a : F.incidence.Atom => (generalCutOutputAtomEquiv N wf A true a).val
    let bad := q1217FinalBadIndices F gain
      (⟨epsilon, output.restriction, F.links, F.layers⟩ : GoodnessContext d F.incidence) output.molecule
    D.eps = epsilon ∧ ∃ family : Finset (N.incidence.Atom × N.incidence.Atom),
      family.card = bad.card ∧
      family.image pairAtoms = bad.image (fun i => (output.molecule[i.val]).atoms.image decode) ∧
      (∀ pr ∈ family, pr.1 ∈ A ∧ pr.2 ∈ A ∧
        N.layers.atomLayer pr.1 = N.layers.atomLayer pr.2 ∧
        N.incidence.PrimitivePair N.layers pr.1 pr.2 ∧
        N.incidence.ActualUniformStrongPairPorts D
          (goodnessContext input word leaf).restriction pr.1 pr.2) ∧
      (∀ pr ∈ family, ∀ other ∈ family, pr ≠ other →
        Disjoint (pairAtoms pr) (pairAtoms other)) ∧
      (∀ pr ∈ family, ∃ layer ∈ (Finset.univ.filter
          (fun layer : AtomLayer source.molecule.data.layers.bounds => layer.val ≤ one.val)),
        N.layers.atomLayer pr.1 = AtomLayer.cast trace.bounds_eq layer) ∧
      q97ActualSomeChosenOwnerCompletedGain input word leaf one originalD family
        parameters.recollisionCap parameters.L := by
  intro N wf trace D A F gain decode bad
  obtain ⟨epsilonRead, family, cardinal, carrier, physical, apart, owned, completedGain⟩ :=
    q97_actual_halfband_profile_word_chosen_owner_root_paid_gain_with_normal_suffix
      sourceClauseB sourceForests sourceLifespans sourceNoTwo one sourceCaps input originalD
      originalEpsilon word leaf completed R empty cap parent closed positive lower upper cutoff
      output owners image lowest highest
  exact ⟨epsilonRead, family, cardinal, carrier, physical, apart, owned,
    completed_normal_suffix_forget input word leaf one originalD family
      parameters.recollisionCap parameters.L completedGain⟩

end
end Boltzmann.HardSphere.Proposition97Qualified
