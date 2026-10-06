module

public import Boltzmann.Estimates.Prop97ActualSomeMixedLeafProgramWord
public import Boltzmann.Estimates.Prop97ActualSomeSparseReplacementEntry
public import Boltzmann.Estimates.Prop97ActualHalfSomeWeakCellGain
public import Boltzmann.Estimates.Prop97ActualSomeBranchwiseCaseCost
public import Boltzmann.Estimates.Prop97ActualSomeEmptyMixedInstallation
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
public import Boltzmann.Estimates.Prop97ActualFreeSparseCaseCostSourceClauses
public import Boltzmann.Estimates.Prop97ActualLeafPhaseWordAssemblySourceClauses
public import Boltzmann.Estimates.Prop97ActualPrefixComponentEmptyBudgetSourceClauses
public import Boltzmann.Estimates.Prop97ActualThirtyThreeBLowerNoWeakSourceClauses
public import Boltzmann.Estimates.Prop97ClassSizeBoundsSourceClauses

/-!
# One actual SOME cell's final mixed program

The actual coarse classifier is selected once. Active cells execute the
sparse-before-owner phase and install the same certified replacement.
Fallback cells use the already fixed weak tally, or the already fixed
empty-support tally. The supplied source facts retain independent prefix
budget and completion sets; an all-layer prefix is never truncated.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Genuine source, selected half and original numerical facts for this
cell. No final classification, reward or case payment occurs in this packet. -/
structure q97ActualSomeFinalCellSource
    (parameters : MoleculeData.Definition320Parameters) (M N : LabeledMolecule)
    (gain : InitialGainSet M.data) (d : ℕ) (K : LayerSelectionConstants)
    (cTwo cThree cFour cEight : ℝ) (constants : CombinationConstants) where
  dimension : 2 ≤ d
  sourceLowest : M.data.layers.bounds.ellLo = 1
  sourceClauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer
  sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer
  sourceLifespans : M.data.layers.AllParticleLinesHaveNonemptyLifespan
  sourceNoTwo : M.data.incidence.NoTwoOvSegments
  sourceLayerCap : M.data.layers.bounds.ellHi ≤ parameters.L
  one : AtomLayer M.data.layers.bounds
  budgetLayers : Finset (AtomLayer M.data.layers.bounds)
  completedLayers : Finset (AtomLayer M.data.layers.bounds)
  ownerLayers : (Finset.univ.filter
    (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)) ⊆ completedLayers
  trace : ODeletionPrefix M.data N.data
  budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ budgetLayers,
    M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)
  completed : trace.IsCompletedOriginalLayerRefinement rfl completedLayers.toList
  sourceCaps : ∀ layer ∈ completedLayers, ∀ cluster : M.data.ExactLayerCluster layer,
    M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster ≤
      (parameters.recollisionCap : ℤ)
  R : N.data.layers.Refinement
  empty : R.deleted = ∅
  cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1
  ordered : ∀ first second, N.data.incidence.Parent first second →
    (R.thinLayer second).Le (R.thinLayer first)
  forests : ∀ layer : AtomLayer M.data.layers.bounds,
    layer ∈ (Finset.univ.filter
      (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)) → ∀ k : ℕ,
    N.data.incidence.IsForestIn N.wellFormed.bondOrientation
      (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩)
  zero : ∀ layer : AtomLayer M.data.layers.bounds,
    N.data.incidence.tr129BondClosedIn (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))
      (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ∧
    N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
      N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))
  positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
    N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
      layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer
  closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer
  sel : q1213OriginalHalfUpper N R parameters.recollisionCap K
  lower : q1213OriginalHalfLower sel
  sameCutoff : sel.layerOne = AtomLayer.cast trace.bounds_eq one
  cutoff : sel.zetaU.layer = AtomLayer.cast trace.bounds_eq one
  lowerLayer : ThinLayer N.data.layers.bounds
  selected : lower.zetaD = some lowerLayer
  forestUpper : N.data.incidence.IsForestIn N.wellFormed.bondOrientation (R.atomsAtThin sel.zetaU)
  forestLower : N.data.incidence.IsForestIn N.wellFormed.bondOrientation (R.atomsAtThin lowerLayer)
  regular : N.data.incidence.IsRegular
  noTwo : N.data.incidence.NoTwoOvSegments
  full : N.data.IsFull
  reduction : q1213OriginalReduction M K
  numericConstants : b1213ConstantRelations K (q1213BoundaryIndex sel.boundary + 1)
    sel.thinIndex lower.exponent parameters.recollisionCap
  thinConstants : C1215Constants N.data.layers.bounds parameters.recollisionCap K
  threePower : cThree = cTwo ^ 100
  fourPower : cFour = cThree ^ 100
  fivePower : K.cFive = cFour ^ 100
  large : max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)))
    (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
      (upsilon d / 2 * (upsilon d ^ 2 / 10000000))))
      (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo
  six : 2 ≤ K.cSix
  seven : 2 ≤ K.cSeven
  fiveEight : K.cFive ≤ cEight
  eightTwo : 2 ≤ cEight
  fiveThin : 10 * ((parameters.L * (parameters.recollisionCap + 2) : ℕ) : ℝ) ≤ K.cFive
  sixGrowth : 10 * K.cFive ^ (parameters.L * (parameters.recollisionCap + 2) + 1) + 1 ≤ K.cSix
  sevenGrowth : 2 * K.cSix ^ (parameters.recollisionCap + 1) *
    K.cFive ^ (parameters.L * (parameters.recollisionCap + 2) + 1) ≤ K.cSeven
  hierarchy : (3 * (parameters.recollisionCap : ℝ) + 14) * K.cFive ≤ K.cSix
  scale : 4 * K.cSeven ^ parameters.L * K.cSix ^ (parameters.recollisionCap + 1) *
    K.cFive ^ (parameters.L * (parameters.recollisionCap + 2)) ≤ cEight
  tenPower : K.cTen = (cEight ^ 100) ^ 100
  twelvePower : K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100
  rootConstants : 9 * K.cTwelve ≤ constants.cTwelve
  thirteen : 34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve ≤ constants.cThirteen
  rootSmall : (rootCard (⟨M, gain⟩ : InitialGainMolecule) : ℝ) ≤
    constants.cTwelve⁻¹ * ((⟨M, gain⟩ : InitialGainMolecule).definition71Rho : ℝ)
  gainSmall : gain.ends.card < 8 * M.definition71Rho
  halfDensity : cEight⁻¹ * (M.definition71Rho : ℝ) ≤ (lower.rhoThird : ℝ)

def q97ActualSomeLowerNoWeakAt
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (leaf : Leaf word) : Prop :=
  ∀ X ∈ outputMolecule word leaf, X.IsThirtyThreeB →
    ∀ state ∈ (goodnessContext input word leaf).restriction,
      ∃ carrier : Finset (word.target leaf.1).incidence.Atom, X.atoms ⊆ carrier ∧
        ∃ D : (word.target leaf.1).incidence.SplittingData d,
          D.eps = epsilon ∧ (∀ edge, D.v edge = (state.1 edge).2) ∧ D.t = state.2 ∧
            (word.target leaf.1).incidence.definition1216WeakDegeneracyCount D carrier = 0

private theorem mixed_cutting_lower_read
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (D : source.molecule.data.incidence.SplittingData d) (weak : Leaf word → Bool)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally)
    (leaf : Leaf (actualSomeMixedLeafProgramWord input word D weak replacements))
    (selected : weak (actualSomeMixedLeafProgramOldLeaf input word D weak replacements leaf) ≠ true)
    (lower : q97ActualSomeLowerNoWeakAt input (actualLeafReplacementWord input word replacements)
      (actualSomeMixedLeafProgramCuttingLeaf input word D weak replacements leaf selected)) :
    q97ActualSomeLowerNoWeakAt input (actualSomeMixedLeafProgramWord input word D weak replacements) leaf := by
  have read := actual_some_mixed_leaf_program_cutting_readback
    input word D weak replacements leaf selected
  unfold q97ActualSomeLowerNoWeakAt at lower ⊢
  rw [read.2.2.2.1, read.2.2.1]
  exact lower

private theorem mixed_weak_lower_read
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (D : source.molecule.data.incidence.SplittingData d) (weak : Leaf word → Bool)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally)
    (leaf : Leaf (actualSomeMixedLeafProgramWord input word D weak replacements))
    (selected : weak (actualSomeMixedLeafProgramOldLeaf input word D weak replacements leaf) = true)
    (lower : q97ActualSomeLowerNoWeakAt input (actualLeafWeakWitnessWord input word D replacements)
      (actualSomeMixedLeafProgramWeakLeaf input word D weak replacements leaf selected)) :
    q97ActualSomeLowerNoWeakAt input (actualSomeMixedLeafProgramWord input word D weak replacements) leaf := by
  have read := actual_some_mixed_leaf_program_weak_readback
    input word D weak replacements leaf selected
  unfold q97ActualSomeLowerNoWeakAt at lower ⊢
  rw [read.2.2.2.1, read.2.2.1]
  exact lower

private def selected_slot_certificate
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (constants : CombinationConstants) (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (D : source.molecule.data.incidence.SplittingData d)
    (old : Leaf word) (flag : Bool)
    (replacement : Option (word.target old.1).incidence.proposition1217Tally) : Prop :=
  (∀ tally, replacement = some tally → tally.start = Finset.univ) ∧
    (∀ tally, replacement = some tally →
      (∀ X ∈ q1217TallyComponents tally, ¬ X.IsThirtyThreeB) ∨
        (input.support ∩ originalCell input word old = ∅ ∧ flag = false ∧
          ∀ sa ∈ tally.steps, (word.target old.1).incidence.PieceIsTwo sa.1 sa.2 ∨
            (word.target old.1).incidence.PieceIsThree sa.1 sa.2 ∨
            (word.target old.1).incidence.PieceIsFour sa.1 sa.2 ∨
            (word.target old.1).incidence.PieceIsThirtyThree sa.1 sa.2)) ∧
    ∀ (weak : Leaf word → Bool)
      (replacements : ∀ before : Leaf word,
        Option (word.target before.1).incidence.proposition1217Tally)
      (_oldLegal : ∀ before : Leaf word,
        before.2.Legal (initialState (word.target before.1)))
      (_whole : ∀ before tally, replacements before = some tally → tally.start = Finset.univ),
      weak old = flag → replacements old = replacement →
      ∀ leaf : Leaf (actualSomeMixedLeafProgramWord input word D weak replacements),
        actualSomeMixedLeafProgramOldLeaf input word D weak replacements leaf = old →
        let next := actualSomeMixedLeafProgramWord input word D weak replacements
        leaf.2.Legal (initialState (next.target leaf.1)) ∧
          GainPaidOnce (epsilon := epsilon) next leaf ∧ Classified input next leaf ∧
          NineFiftyOne constants.toConstants input next leaf ∧
          q97ActualSomeLowerNoWeakAt input next leaf

private theorem sparse_entry_selected_slot
    {M N : LabeledMolecule} (gain : InitialGainSet M.data) {d : ℕ}
    (full : M.data.IsFull) (trace : ODeletionPrefix M.data N.data)
    (splitting : Splitting (Definition73AllEdgeRealAssociatedVariables d M.data.incidence))
    (measurable : ∀ code, MeasurableSet {state | splitting.Part code state})
    (phases : Fin splitting.numCases → CutStaged d (.leaf N.data N.wellFormed))
    {family : Family} {epsilon : ℝ} (constants : CombinationConstants)
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) family d epsilon)
    (D : M.data.incidence.SplittingData d) :
    let word := actualNonweakProfileAssembledWord gain full trace splitting measurable phases
    ∀ (old : Leaf word) (_oldClass : Classified input word old)
      (_oldLower : q97ActualSomeLowerNoWeakAt input word old)
      (_entry : q97ActualSomeSparseReplacementEntry constants input word old),
    ∃ replacement : Option N.data.incidence.proposition1217Tally,
      selected_slot_certificate constants input word D old false replacement := by
  intro word old oldClass oldLower entry
  obtain ⟨replacement, wholeAt, keptNine, installed⟩ := entry
  refine ⟨replacement, wholeAt,
    fun tally selected => Or.inl (installed tally selected).2.1, ?_⟩
  intro weak replacements oldLegal whole selected replaced leaf sameOld next
  have noWeak : weak (actualSomeMixedLeafProgramOldLeaf input word D weak replacements leaf) ≠ true := by
    rw [sameOld, selected]
    decide
  let other := actualSomeMixedLeafProgramCuttingLeaf input word D weak replacements leaf noWeak
  have mixedRead := actual_some_mixed_leaf_program_cutting_readback
    input word D weak replacements leaf noWeak
  have otherOld : actualLeafReplacementWordOldLeaf input word replacements other = old :=
    mixedRead.1.trans sameOld
  subst otherOld
  let before := actualLeafReplacementWordOldLeaf input word replacements other
  obtain ⟨legal, paid, context, _card, actual⟩ :=
    actual_leaf_replacement_word_readback input word replacements oldLegal whole other
  have newClass : Classified input (actualLeafReplacementWord input word replacements) other := by
    cases choice : replacement with
    | none =>
      have kept : replacements (actualLeafReplacementWordOldLeaf input word replacements other) = none := by
        rw [replaced, choice]
      rw [kept] at actual
      change ∀ i (X : (word.target before.1).incidence.CutComponent),
        (outputMolecule (actualLeafReplacementWord input word replacements) other)[i]? = some X →
          InitialGainGoodness.Component.IsGood (inheritedGain word before)
            (goodnessContext input (actualLeafReplacementWord input word replacements) other)
            ((outputMolecule (actualLeafReplacementWord input word replacements) other).take i) X ∨
          InitialGainGoodness.Component.IsNormal (inheritedGain word before)
            (goodnessContext input (actualLeafReplacementWord input word replacements) other)
            ((outputMolecule (actualLeafReplacementWord input word replacements) other).take i) X ∨
          GoodnessContext.IsBad X
      rw [actual, context]
      exact oldClass
    | some tally =>
      have atOther : replacements (actualLeafReplacementWordOldLeaf input word replacements other) = some tally := by
        rw [replaced, choice]
      rw [atOther] at actual
      change ∀ i (X : (word.target before.1).incidence.CutComponent),
        (outputMolecule (actualLeafReplacementWord input word replacements) other)[i]? = some X →
          InitialGainGoodness.Component.IsGood (inheritedGain word before)
            (goodnessContext input (actualLeafReplacementWord input word replacements) other)
            ((outputMolecule (actualLeafReplacementWord input word replacements) other).take i) X ∨
          InitialGainGoodness.Component.IsNormal (inheritedGain word before)
            (goodnessContext input (actualLeafReplacementWord input word replacements) other)
            ((outputMolecule (actualLeafReplacementWord input word replacements) other).take i) X ∨
          GoodnessContext.IsBad X
      rw [actual, context]
      exact (installed tally choice).1
  have newNine : NineFiftyOne constants.toConstants input
      (actualLeafReplacementWord input word replacements) other := by
    cases choice : replacement with
    | none =>
      have kept : replacements (actualLeafReplacementWordOldLeaf input word replacements other) = none := by
        rw [replaced, choice]
      have counts := actual_leaf_replacement_word_kept_counts input word replacements oldLegal whole other kept
      unfold NineFiftyOne
      rw [counts.1, counts.2]
      exact keptNine choice
    | some tally =>
      exact (installed tally choice).2.2 replacements oldLegal whole other rfl
        (replaced.trans choice)
  have newLower : q97ActualSomeLowerNoWeakAt input
      (actualLeafReplacementWord input word replacements) other := by
    cases choice : replacement with
    | none =>
      have kept : replacements (actualLeafReplacementWordOldLeaf input word replacements other) = none := by
        rw [replaced, choice]
      rw [kept] at actual
      unfold q97ActualSomeLowerNoWeakAt
      rw [actual, context]
      exact oldLower
    | some tally =>
      have atOther : replacements (actualLeafReplacementWordOldLeaf input word replacements other) = some tally := by
        rw [replaced, choice]
      rw [atOther] at actual
      intro X member bad
      rw [actual] at member
      exact False.elim ((installed tally choice).2.1 X member bad)
  refine ⟨mixedRead.2.2.2.2.1.mpr legal,
    gainPaidOnce_of_legal input next leaf (mixedRead.2.2.2.2.1.mpr legal),
    mixedRead.2.2.2.2.2.1.mpr newClass,
    (mixedRead.2.2.2.2.2.2 constants.toConstants).mpr newNine, ?_⟩
  exact mixed_cutting_lower_read input word D weak replacements leaf noWeak newLower

private theorem normal_tally_no_thirtyThreeB
    (N : LabeledMolecule) (regular : N.data.incidence.IsRegular)
    (T : N.data.incidence.proposition1217Tally)
    (normal : ∀ sa ∈ T.steps, N.data.incidence.PieceIsTwo sa.1 sa.2 ∨
      N.data.incidence.PieceIsThree sa.1 sa.2 ∨ N.data.incidence.PieceIsFour sa.1 sa.2 ∨
        N.data.incidence.PieceIsThirtyThreeA sa.1 sa.2) :
    ∀ X ∈ q1217TallyComponents T, ¬ X.IsThirtyThreeB := by
  intro X member bad
  change X ∈ T.steps.map
    (fun sa => (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2) at member
  obtain ⟨sa, recorded, atX⟩ := List.mem_map.mp member
  subst X
  exact (p1218_lower_finish_noExceptional (normal sa recorded)).1
    ((CutComponent.piece_remainderOf_isThirtyThreeB_iff N.data.incidence
      N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular sa.1 sa.2).mp bad)

private theorem assemble_selected_slots
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (constants : CombinationConstants) (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (D : source.molecule.data.incidence.SplittingData d)
    (oldLegal : ∀ old : Leaf word, old.2.Legal (initialState (word.target old.1)))
    (control : ∀ old : Leaf word, Bool →
      Option (word.target old.1).incidence.proposition1217Tally → Prop)
    (slots : ∀ old : Leaf word, ∃ flag : Bool,
      ∃ replacement : Option (word.target old.1).incidence.proposition1217Tally,
        selected_slot_certificate constants input word D old flag replacement ∧ control old flag replacement) :
    ∃ (weak : Leaf word → Bool)
      (replacements : ∀ old : Leaf word,
        Option (word.target old.1).incidence.proposition1217Tally),
      (∀ old tally, replacements old = some tally → tally.start = Finset.univ) ∧
      (∀ old tally, replacements old = some tally →
        (∀ X ∈ q1217TallyComponents tally, ¬ X.IsThirtyThreeB) ∨
          (input.support ∩ originalCell input word old = ∅ ∧ weak old = false ∧
            ∀ sa ∈ tally.steps, (word.target old.1).incidence.PieceIsTwo sa.1 sa.2 ∨
              (word.target old.1).incidence.PieceIsThree sa.1 sa.2 ∨
              (word.target old.1).incidence.PieceIsFour sa.1 sa.2 ∨
              (word.target old.1).incidence.PieceIsThirtyThree sa.1 sa.2)) ∧
      (∀ old, control old (weak old) (replacements old)) ∧
      let next := actualSomeMixedLeafProgramWord input word D weak replacements
      Fintype.card (Leaf next) = ∑ old : Leaf word,
        (q97ActualSomeMixedLeafProgram input word D weak replacements old).subCases ∧
      ∀ leaf : Leaf next,
        leaf.2.Legal (initialState (next.target leaf.1)) ∧
          GainPaidOnce (epsilon := epsilon) next leaf ∧ Classified input next leaf ∧
          NineFiftyOne constants.toConstants input next leaf ∧ q97ActualSomeLowerNoWeakAt input next leaf := by
  choose weak replacements certified using slots
  have whole : ∀ old tally, replacements old = some tally → tally.start = Finset.univ :=
    fun old => (certified old).1.1
  refine ⟨weak, replacements, whole, fun old => (certified old).1.2.1,
    fun old => (certified old).2, ?_⟩
  intro next
  refine ⟨actual_some_mixed_leaf_program_word_card input word D weak replacements, ?_⟩
  intro leaf
  let old := actualSomeMixedLeafProgramOldLeaf input word D weak replacements leaf
  exact (certified old).1.2.2 weak replacements oldLegal whole rfl rfl leaf rfl

def q97ActualSomeFinalCoarseQualified
    {parameters : MoleculeData.Definition320Parameters} {M N : LabeledMolecule}
    {gain : InitialGainSet M.data} {d : ℕ} {K : LayerSelectionConstants}
    {cTwo cThree cFour cEight : ℝ} {constants : CombinationConstants}
    (facts : q97ActualSomeFinalCellSource parameters M N gain d K cTwo cThree cFour cEight constants)
    {family : Family} (D : M.data.incidence.SplittingData d)
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) family d D.eps) :
    Set (Definition73AllEdgeRealAssociatedVariables d M.data.incidence) :=
  {state | (∀ atom, state ∈
      (input.presentations atom).definition73RegularContactStateSet D.eps) ∧
    ¬ q97ActualProfileWeakDominance facts.trace facts.R facts.sel facts.lower facts.lowerLayer
      (q97ActualFreeSparseSourceData M.data D) cTwo cThree state}

structure q97ActualSomeFinalCoarsePacket
    {parameters : MoleculeData.Definition320Parameters} {M N : LabeledMolecule}
    {gain : InitialGainSet M.data} {d : ℕ} {K : LayerSelectionConstants}
    {cTwo cThree cFour cEight : ℝ} {constants : CombinationConstants}
    (facts : q97ActualSomeFinalCellSource parameters M N gain d K cTwo cThree cFour cEight constants)
    {family : Family} (D : M.data.incidence.SplittingData d)
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) family d D.eps) (k : ℕ) where
  measurable : ∀ code : Fin (q1217InitialGainBoundedErrorNonweakProfileSplitting M N facts.trace
    (facts.R.atomsThinIcc facts.lowerLayer facts.sel.zetaU)
      (q97ActualFreeSparseSourceData M.data D)).numCases,
    MeasurableSet {state | (q1217InitialGainBoundedErrorNonweakProfileSplitting M N facts.trace
      (facts.R.atomsThinIcc facts.lowerLayer facts.sel.zetaU)
        (q97ActualFreeSparseSourceData M.data D)).Part code state}
  phases : Fin (q1217InitialGainBoundedErrorNonweakProfileSplitting M N facts.trace
    (facts.R.atomsThinIcc facts.lowerLayer facts.sel.zetaU)
      (q97ActualFreeSparseSourceData M.data D)).numCases → CutStaged d (.leaf N.data N.wellFormed)
  chosen : ∀ code,
    (q97ActualSomeFinalCoarseQualified facts D input ∩
      {state | (q1217InitialGainBoundedErrorNonweakProfileSplitting M N facts.trace
        (facts.R.atomsThinIcc facts.lowerLayer facts.sel.zetaU)
          (q97ActualFreeSparseSourceData M.data D)).Part code state} = ∅ ∧ phases code = .leaf) ∨
    q97ActualSomeSparseProducedAtPhase M N gain facts.trace facts.R facts.sel facts.lower
      facts.full facts.lowerLayer D input.presentations input.tau cTwo cThree cFour k code (phases code)
  legal :
    let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N facts.trace
      (facts.R.atomsThinIcc facts.lowerLayer facts.sel.zetaU) (q97ActualFreeSparseSourceData M.data D)
    let word := actualNonweakProfileAssembledWord gain input.full facts.trace splitting measurable phases
    ∀ leaf : Leaf word, leaf.2.Legal (initialState (word.target leaf.1))

private theorem select_actual_coarse_packet
    {parameters : MoleculeData.Definition320Parameters} {M N : LabeledMolecule}
    {gain : InitialGainSet M.data} {d : ℕ} {K : LayerSelectionConstants}
    {cTwo cThree cFour cEight : ℝ} {constants : CombinationConstants}
    (facts : q97ActualSomeFinalCellSource parameters M N gain d K cTwo cThree cFour cEight constants)
    {family : Family} (D : M.data.incidence.SplittingData d)
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) family d D.eps) (k : ℕ) :
    Nonempty (q97ActualSomeFinalCoarsePacket facts D input k) := by
  obtain ⟨_measurable, _nativeCases, _originalCases, _originalParts, _coverage, _contacts,
      measurable, phases, chosen, _card, legal, _paid, _emptyRead⟩ :=
    q97_actual_some_nonweak_sparse_word_of_source_clauses_with_budget_layers M N gain
      facts.sourceLowest facts.sourceClauseB facts.sourceForests facts.sourceLayerCap
      facts.one facts.budgetLayers facts.trace facts.budget facts.R facts.empty facts.cap
      facts.ordered facts.forests facts.zero facts.positive facts.sel facts.lower facts.sameCutoff
      facts.regular facts.noTwo facts.full facts.reduction facts.seven facts.numericConstants
      facts.thinConstants facts.lowerLayer facts.selected d D input cTwo cThree cFour
      facts.threePower facts.fourPower facts.fivePower facts.large k
  exact ⟨⟨measurable, phases, chosen, legal⟩⟩

private theorem actual_fallback_support_dominance
    {parameters : MoleculeData.Definition320Parameters} {M N : LabeledMolecule}
    {gain : InitialGainSet M.data} {d : ℕ} {K : LayerSelectionConstants}
    {cTwo cThree cFour cEight : ℝ} {constants : CombinationConstants}
    (facts : q97ActualSomeFinalCellSource parameters M N gain d K cTwo cThree cFour cEight constants)
    {family : Family} (D : M.data.incidence.SplittingData d)
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) family d D.eps) (k : ℕ)
    (packet : q97ActualSomeFinalCoarsePacket facts D input k)
    (code : Fin (q1217InitialGainBoundedErrorNonweakProfileSplitting M N facts.trace
      (facts.R.atomsThinIcc facts.lowerLayer facts.sel.zetaU)
        (q97ActualFreeSparseSourceData M.data D)).numCases)
    (emptyQualified : q97ActualSomeFinalCoarseQualified facts D input ∩
      {state | (q1217InitialGainBoundedErrorNonweakProfileSplitting M N facts.trace
        (facts.R.atomsThinIcc facts.lowerLayer facts.sel.zetaU)
          (q97ActualFreeSparseSourceData M.data D)).Part code state} = ∅) :
    let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N facts.trace
      (facts.R.atomsThinIcc facts.lowerLayer facts.sel.zetaU) (q97ActualFreeSparseSourceData M.data D)
    let word := actualNonweakProfileAssembledWord gain input.full facts.trace splitting
      packet.measurable packet.phases
    ∀ branch : (CutStaged.normalize (packet.phases code)).Branch,
      let old := actualNonweakProfileAssembledLeaf gain input.full facts.trace splitting
        packet.measurable packet.phases code branch
      ∀ x ∈ input.support ∩ originalCell input word old,
        q97ActualProfileWeakDominance facts.trace facts.R facts.sel facts.lower facts.lowerLayer
          (q97ActualFreeSparseSourceData M.data D) cTwo cThree
          (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full x) := by
  intro splitting word branch old x member
  by_contra notWeak
  have inside : definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full x ∈
      q97ActualSomeFinalCoarseQualified facts D input ∩ {state | splitting.Part code state} :=
    ⟨⟨member.1.2, notWeak⟩, member.2.1.1⟩
  rw [emptyQualified] at inside
  exact inside

private theorem actual_active_phase_slots
    {parameters : MoleculeData.Definition320Parameters} {M N : LabeledMolecule}
    {gain : InitialGainSet M.data} {d : ℕ} {K : LayerSelectionConstants}
    {cTwo cThree cFour cEight : ℝ} {constants : CombinationConstants}
    (facts : q97ActualSomeFinalCellSource parameters M N gain d K cTwo cThree cFour cEight constants)
    {family : Family} (D : M.data.incidence.SplittingData d)
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) family d D.eps) (k : ℕ)
    (threshold : (facts.lower.rhoThird : ℝ) / 160 < (k : ℝ))
    (packet : q97ActualSomeFinalCoarsePacket facts D input k)
    (code : Fin (q1217InitialGainBoundedErrorNonweakProfileSplitting M N facts.trace
      (facts.R.atomsThinIcc facts.lowerLayer facts.sel.zetaU)
        (q97ActualFreeSparseSourceData M.data D)).numCases)
    (produced : q97ActualSomeSparseProducedAtPhase M N gain facts.trace facts.R facts.sel facts.lower
      facts.full facts.lowerLayer D input.presentations input.tau cTwo cThree cFour k code (packet.phases code)) :
    let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N facts.trace
      (facts.R.atomsThinIcc facts.lowerLayer facts.sel.zetaU) (q97ActualFreeSparseSourceData M.data D)
    let word := actualNonweakProfileAssembledWord gain input.full facts.trace splitting
      packet.measurable packet.phases
    ∀ branch : (CutStaged.normalize (packet.phases code)).Branch,
      let old := actualNonweakProfileAssembledLeaf gain input.full facts.trace splitting
        packet.measurable packet.phases code branch
      ∃ replacement : Option (word.target old.1).incidence.proposition1217Tally,
        selected_slot_certificate constants input word D old false replacement := by
  intro splitting word branch old
  have large : max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo :=
    (le_max_left _ _).trans facts.large
  have nonweakLarge : 2 * max 840 ((1 + 23 * (d : ℝ)) /
      (upsilon d / 2 * (upsilon d ^ 2 / 10000000))) ≤ cTwo :=
    (le_max_left _ _).trans ((le_max_right _ _).trans facts.large)
  obtain ⟨oldClass, oldLower, entry⟩ :=
    q97_actual_some_sparse_produced_code_replacement_entry_with_prefix_lineage M N gain facts.trace
      facts.sourceLowest facts.sourceClauseB facts.sourceForests facts.sourceLifespans facts.sourceNoTwo
      facts.sourceLayerCap facts.one facts.completedLayers facts.ownerLayers facts.budgetLayers facts.sourceCaps
      facts.completed facts.budget facts.R facts.empty facts.ordered facts.sel facts.cutoff facts.lower
      facts.full facts.noTwo facts.lowerLayer facts.cap facts.closed facts.positive facts.reduction
      facts.numericConstants D input cTwo cThree cFour k constants cEight facts.threePower facts.fourPower
      facts.fivePower large nonweakLarge facts.six facts.seven facts.fiveEight facts.fiveThin
      facts.hierarchy facts.scale facts.tenPower facts.twelvePower facts.rootConstants facts.thirteen
      facts.rootSmall facts.gainSmall facts.halfDensity threshold packet.measurable packet.phases code produced branch
  exact sparse_entry_selected_slot gain input.full facts.trace splitting packet.measurable
    packet.phases constants input D old oldClass oldLower entry

private def coarse_leaf_equiv
    {M N : LabeledMolecule} (gain : InitialGainSet M.data) {d : ℕ}
    (full : M.data.IsFull) (trace : ODeletionPrefix M.data N.data)
    (splitting : Splitting (Definition73AllEdgeRealAssociatedVariables d M.data.incidence))
    (measurable : ∀ code, MeasurableSet {state | splitting.Part code state})
    (phases : Fin splitting.numCases → CutStaged d (.leaf N.data N.wellFormed)) :
    Leaf (actualNonweakProfileAssembledWord gain full trace splitting measurable phases) ≃
      Σ code : Fin splitting.numCases, (CutStaged.normalize (phases code)).Branch where
  toFun := fun ⟨.split code .leaf, branch⟩ => ⟨code, branch⟩
  invFun := fun ⟨code, branch⟩ =>
    actualNonweakProfileAssembledLeaf gain full trace splitting measurable phases code branch
  left_inv := by
    rintro ⟨first, second⟩
    cases first with
    | split code rest => cases rest; rfl
  right_inv := by rintro ⟨code, branch⟩; rfl

private theorem mixed_coarse_case_sum
    {M N : LabeledMolecule} (gain : InitialGainSet M.data) {d : ℕ}
    (full : M.data.IsFull) (trace : ODeletionPrefix M.data N.data)
    (splitting : Splitting (Definition73AllEdgeRealAssociatedVariables d M.data.incidence))
    (measurable : ∀ code, MeasurableSet {state | splitting.Part code state})
    (phases : Fin splitting.numCases → CutStaged d (.leaf N.data N.wellFormed))
    {family : Family} {epsilon : ℝ}
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) family d epsilon)
    (D : M.data.incidence.SplittingData d)
    (weak : Leaf (actualNonweakProfileAssembledWord gain full trace splitting measurable phases) → Bool)
    (replacements : ∀ _old : Leaf
      (actualNonweakProfileAssembledWord gain full trace splitting measurable phases),
      Option N.data.incidence.proposition1217Tally) :
    let word := actualNonweakProfileAssembledWord gain full trace splitting measurable phases
    Fintype.card (Leaf (actualSomeMixedLeafProgramWord input word D weak replacements)) =
      ∑ code : Fin splitting.numCases, ∑ branch : (CutStaged.normalize (phases code)).Branch,
        (q97ActualSomeMixedLeafProgram input word D weak replacements
          (actualNonweakProfileAssembledLeaf gain full trace splitting measurable phases code branch)).subCases := by
  intro word
  rw [actual_some_mixed_leaf_program_word_card]
  trans ∑ indexed : Σ code : Fin splitting.numCases,
      (CutStaged.normalize (phases code)).Branch,
    (q97ActualSomeMixedLeafProgram input word D weak replacements
      (actualNonweakProfileAssembledLeaf gain full trace splitting measurable phases indexed.1 indexed.2)).subCases
  · refine Fintype.sum_equiv
      (coarse_leaf_equiv gain full trace splitting measurable phases) _ _ ?_
    rintro ⟨first, second⟩
    cases first with
    | split code rest => cases rest; rfl
  · exact Fintype.sum_sigma _

private theorem actual_selected_program_actors
    {parameters : MoleculeData.Definition320Parameters} {M N : LabeledMolecule}
    {gain : InitialGainSet M.data} {d : ℕ} {K : LayerSelectionConstants}
    {cTwo cThree cFour cEight : ℝ} {constants : CombinationConstants}
    (facts : q97ActualSomeFinalCellSource parameters M N gain d K cTwo cThree cFour cEight constants)
    {family : Family} (D : M.data.incidence.SplittingData d)
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) family d D.eps) (k : ℕ)
    (packet : q97ActualSomeFinalCoarsePacket facts D input k)
    (weak : Leaf (actualNonweakProfileAssembledWord gain input.full facts.trace
      (q1217InitialGainBoundedErrorNonweakProfileSplitting M N facts.trace
        (facts.R.atomsThinIcc facts.lowerLayer facts.sel.zetaU) (q97ActualFreeSparseSourceData M.data D))
        packet.measurable packet.phases) → Bool)
    (replacements : ∀ _old : Leaf (actualNonweakProfileAssembledWord gain input.full facts.trace
      (q1217InitialGainBoundedErrorNonweakProfileSplitting M N facts.trace
        (facts.R.atomsThinIcc facts.lowerLayer facts.sel.zetaU) (q97ActualFreeSparseSourceData M.data D))
        packet.measurable packet.phases), Option N.data.incidence.proposition1217Tally)
    (active : ∀ code,
      q97ActualSomeSparseProducedAtPhase M N gain facts.trace facts.R facts.sel facts.lower
        facts.full facts.lowerLayer D input.presentations input.tau cTwo cThree cFour k code (packet.phases code) →
      ∀ branch, weak (actualNonweakProfileAssembledLeaf gain input.full facts.trace
        (q1217InitialGainBoundedErrorNonweakProfileSplitting M N facts.trace
          (facts.R.atomsThinIcc facts.lowerLayer facts.sel.zetaU) (q97ActualFreeSparseSourceData M.data D))
          packet.measurable packet.phases code branch) = false) :
    let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N facts.trace
      (facts.R.atomsThinIcc facts.lowerLayer facts.sel.zetaU) (q97ActualFreeSparseSourceData M.data D)
    let word := actualNonweakProfileAssembledWord gain input.full facts.trace splitting
      packet.measurable packet.phases
    let A := facts.R.atomsThinIcc facts.lowerLayer facts.sel.zetaU
    let prefixD := q1218_actual_prefix_splittingData facts.trace (q97ActualFreeSparseSourceData M.data D)
    let freeGain := q1217ActualOutputGain N.data N.wellFormed A
      (q1218ActualInitialGain facts.trace gain) true
    ∀ code, q97ActualSomeCoarseCaseActor N facts.full facts.R facts.sel.zetaU A prefixD
      parameters.L freeGain k (packet.phases code)
      (fun branch => q97ActualSomeMixedLeafProgram input word D weak replacements
        (actualNonweakProfileAssembledLeaf gain input.full facts.trace splitting
          packet.measurable packet.phases code branch)) := by
  intro splitting word A prefixD freeGain code
  rcases packet.chosen code with fallback | produced
  · refine Or.inr ⟨fallback.2, ?_⟩
    intro branch
    beta_reduce
    set old := actualNonweakProfileAssembledLeaf gain input.full facts.trace splitting
      packet.measurable packet.phases code branch with hold
    by_cases selected : weak old = true
    · unfold q97ActualSomeMixedLeafProgram
      rw [ite_eq_left selected]
      cases replaced : replacements old with
      | none =>
        exact Or.inl (by
          simp only [leafWeakWitnessProgram, replaced]
          exact old.2.forcedProgram_isCuttingSequence)
      | some tally =>
        exact Or.inr ⟨tally, by simp only [leafWeakWitnessProgram, replaced]; rfl⟩
    · exact Or.inl (actual_some_mixed_cutting_program_isCuttingSequence
        input word D weak replacements old selected)
  · refine Or.inl ?_
    have activeFlags := active code produced
    dsimp only [q97ActualSomeSparseProducedAtPhase] at produced
    obtain ⟨_reference, _qualifiedReference, _referencePart, _prefix, _tail, complete,
      _prefixStart, _tailStart, _completeStart, _steps, _four, _prefixFour, _prefixShapes, _no44,
      _referenceGoodB, _referenceUnionGain, _referenceStaticGain, _certificate, _epsilon,
      _clocks, _layers, _phases, _portPhases, _links, _history, _portHistory,
      _operation, _physicalReaders, _wholePart, _pointUnionGain, _phaseBound, execution⟩ := produced
    refine ⟨complete, q97ActualNonweakProfileSupport N A prefixD input.tau code, execution, ?_⟩
    intro branch
    apply actual_some_mixed_cutting_program_isCuttingSequence
    have selected := activeFlags branch
    rw [selected]
    decide

/-- This is the selected actual word and its actual actors. The source
producer must construct every field; no final success field is an input. -/
structure q97ActualSomeFinalCellResult
    {parameters : MoleculeData.Definition320Parameters} {M N : LabeledMolecule}
    {gain : InitialGainSet M.data} {d : ℕ} {K : LayerSelectionConstants}
    {cTwo cThree cFour cEight : ℝ} {constants : CombinationConstants}
    (facts : q97ActualSomeFinalCellSource parameters M N gain d K cTwo cThree cFour cEight constants)
    {family : Family} (D : M.data.incidence.SplittingData d)
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) family d D.eps) (k : ℕ)
    (TW TE : N.data.incidence.proposition1217Tally) where
  coarse : q97ActualSomeFinalCoarsePacket facts D input k
  weak : Leaf (actualNonweakProfileAssembledWord gain input.full facts.trace
    (q1217InitialGainBoundedErrorNonweakProfileSplitting M N facts.trace
      (facts.R.atomsThinIcc facts.lowerLayer facts.sel.zetaU) (q97ActualFreeSparseSourceData M.data D))
      coarse.measurable coarse.phases) → Bool
  replacements : ∀ _old : Leaf (actualNonweakProfileAssembledWord gain input.full facts.trace
    (q1217InitialGainBoundedErrorNonweakProfileSplitting M N facts.trace
      (facts.R.atomsThinIcc facts.lowerLayer facts.sel.zetaU) (q97ActualFreeSparseSourceData M.data D))
      coarse.measurable coarse.phases), Option N.data.incidence.proposition1217Tally
  whole : ∀ old tally, replacements old = some tally → tally.start = Finset.univ
  /-- A replacement is the actual no-33B completion, or the actual cutting
  tally with its produced shapes on a genuinely empty supported cell. -/
  replacementNoBOrEmpty : ∀ old tally, replacements old = some tally →
    (∀ X ∈ q1217TallyComponents tally, ¬ X.IsThirtyThreeB) ∨
      (input.support ∩ originalCell input
        (actualNonweakProfileAssembledWord gain input.full facts.trace
          (q1217InitialGainBoundedErrorNonweakProfileSplitting M N facts.trace
            (facts.R.atomsThinIcc facts.lowerLayer facts.sel.zetaU) (q97ActualFreeSparseSourceData M.data D))
          coarse.measurable coarse.phases) old = ∅ ∧ weak old = false ∧
        ∀ sa ∈ tally.steps, N.data.incidence.PieceIsTwo sa.1 sa.2 ∨
          N.data.incidence.PieceIsThree sa.1 sa.2 ∨ N.data.incidence.PieceIsFour sa.1 sa.2 ∨
          N.data.incidence.PieceIsThirtyThree sa.1 sa.2)
  /-- Only an active source phase can be kept without a replacement. -/
  keptActive : ∀ code,
    ∀ branch,
      replacements (actualNonweakProfileAssembledLeaf gain input.full facts.trace
        (q1217InitialGainBoundedErrorNonweakProfileSplitting M N facts.trace
          (facts.R.atomsThinIcc facts.lowerLayer facts.sel.zetaU) (q97ActualFreeSparseSourceData M.data D))
        coarse.measurable coarse.phases code branch) = none →
      q97ActualSomeSparseProducedAtPhase M N gain facts.trace facts.R facts.sel facts.lower
        facts.full facts.lowerLayer D input.presentations input.tau cTwo cThree cFour k code (coarse.phases code)
  cuttingActive : ∀ code,
    q97ActualSomeSparseProducedAtPhase M N gain facts.trace facts.R facts.sel facts.lower
      facts.full facts.lowerLayer D input.presentations input.tau cTwo cThree cFour k code (coarse.phases code) →
    ∀ branch, weak (actualNonweakProfileAssembledLeaf gain input.full facts.trace
      (q1217InitialGainBoundedErrorNonweakProfileSplitting M N facts.trace
        (facts.R.atomsThinIcc facts.lowerLayer facts.sel.zetaU) (q97ActualFreeSparseSourceData M.data D))
        coarse.measurable coarse.phases code branch) = false
  weakSelected : ∀ old, weak old = true → replacements old = some TW
  emptySelected : ∀ code,
    ¬ q97ActualSomeSparseProducedAtPhase M N gain facts.trace facts.R facts.sel facts.lower
      facts.full facts.lowerLayer D input.presentations input.tau cTwo cThree cFour k code (coarse.phases code) →
    ∀ branch,
      let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N facts.trace
        (facts.R.atomsThinIcc facts.lowerLayer facts.sel.zetaU) (q97ActualFreeSparseSourceData M.data D)
      let oldWord := actualNonweakProfileAssembledWord gain input.full facts.trace splitting
        coarse.measurable coarse.phases
      let old := actualNonweakProfileAssembledLeaf gain input.full facts.trace splitting
        coarse.measurable coarse.phases code branch
      input.support ∩ originalCell input oldWord old = ∅ →
        weak old = false ∧ replacements old = some TE
  certified :
    let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N facts.trace
      (facts.R.atomsThinIcc facts.lowerLayer facts.sel.zetaU) (q97ActualFreeSparseSourceData M.data D)
    let oldWord := actualNonweakProfileAssembledWord gain input.full facts.trace splitting
      coarse.measurable coarse.phases
    let word := actualSomeMixedLeafProgramWord input oldWord D weak replacements
    ∀ leaf : Leaf word, leaf.2.Legal (initialState (word.target leaf.1)) ∧
      GainPaidOnce (epsilon := D.eps) word leaf ∧ Classified input word leaf ∧
      NineFiftyOne constants.toConstants input word leaf ∧ q97ActualSomeLowerNoWeakAt input word leaf

def q97ActualSomeFinalCellResult.word
    {parameters : MoleculeData.Definition320Parameters} {M N : LabeledMolecule}
    {gain : InitialGainSet M.data} {d : ℕ} {K : LayerSelectionConstants}
    {cTwo cThree cFour cEight : ℝ} {constants : CombinationConstants}
    {facts : q97ActualSomeFinalCellSource parameters M N gain d K cTwo cThree cFour cEight constants}
    {family : Family} {D : M.data.incidence.SplittingData d}
    {input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) family d D.eps} {k : ℕ}
    {TW TE : N.data.incidence.proposition1217Tally}
    (result : q97ActualSomeFinalCellResult facts D input k TW TE) : Word (⟨M, gain⟩ : InitialGainMolecule) d :=
  let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N facts.trace
    (facts.R.atomsThinIcc facts.lowerLayer facts.sel.zetaU) (q97ActualFreeSparseSourceData M.data D)
  let oldWord := actualNonweakProfileAssembledWord gain input.full facts.trace splitting
    result.coarse.measurable result.coarse.phases
  actualSomeMixedLeafProgramWord input oldWord D result.weak result.replacements

/-- Both fallback tallies are selected from the same genuine source
before the physical datum/input. Each input then has one actual coarse
selection, one sparse-owner phase per active cell, and one mixed assembly. -/
theorem q97_actual_some_final_cell_word_of_source_clauses
    {parameters : MoleculeData.Definition320Parameters} {M N : LabeledMolecule}
    {gain : InitialGainSet M.data} {d : ℕ} {K : LayerSelectionConstants}
    {cTwo cThree cFour cEight : ℝ} {constants : CombinationConstants}
    (facts : q97ActualSomeFinalCellSource parameters M N gain d K cTwo cThree cFour cEight constants) :
    ∃ TW TE : N.data.incidence.proposition1217Tally,
      TW.start = Finset.univ ∧ TE.start = Finset.univ ∧
      ∀ {family : Family} (D : M.data.incidence.SplittingData d)
        (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) family d D.eps),
        Nonempty (q97ActualSomeFinalCellResult facts D input
          (⌊(facts.lower.rhoThird : ℝ) / 160⌋₊ + 1) TW TE) := by
  have weakLarge : max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo :=
    (le_max_left _ _).trans facts.large
  have fiveFromTwo : K.cFive = (((cTwo ^ (100 : ℕ)) ^ (100 : ℕ)) ^ (100 : ℕ)) := by
    rw [facts.fivePower, facts.fourPower, facts.threePower]
  obtain ⟨TW, weakWhole, _weakNoB, _weakNo44, _weakFour, weakNormal, _singletons, weakInstalled⟩ :=
    q97_actual_some_weak_uniform_installed_coarse_support_nine_fifty_one_of_source_clauses_with_budget_layers
      M N gain facts.sourceLowest facts.sourceClauseB facts.sourceForests facts.sourceLifespans
      facts.one facts.budgetLayers facts.trace facts.budget facts.R facts.empty facts.cap facts.ordered
      facts.forests facts.zero facts.positive facts.sel facts.lower facts.sameCutoff facts.regular facts.noTwo
      facts.full facts.reduction parameters.L facts.sourceLayerCap facts.six facts.fiveThin facts.sixGrowth
      facts.sevenGrowth facts.hierarchy cEight facts.fiveEight facts.eightTwo facts.scale facts.tenPower
      facts.twelvePower d facts.dimension cTwo cThree cFour facts.threePower facts.fourPower facts.fivePower
      weakLarge constants facts.rootConstants facts.thirteen facts.gainSmall facts.lowerLayer facts.selected
  obtain ⟨TE, emptyWhole, _emptyNo44, emptyShapes, emptyInstalled⟩ :=
    q97_actual_some_empty_mixed_installed_nine_fifty_one_of_source_clauses M N gain facts.sourceLowest
      facts.sourceClauseB facts.sourceForests facts.sourceLifespans facts.trace facts.budgetLayers facts.budget
      facts.regular facts.noTwo facts.full facts.R facts.positive (fun layer => (facts.zero layer).2)
      facts.empty facts.ordered facts.closed K facts.reduction facts.cap facts.sel facts.lower facts.seven
      facts.numericConstants facts.thinConstants facts.lowerLayer facts.selected facts.forestUpper facts.forestLower
      parameters.L facts.sourceLayerCap facts.six cEight facts.fiveEight facts.eightTwo facts.scale facts.tenPower
      facts.twelvePower d facts.dimension cTwo fiveFromTwo facts.large constants facts.rootConstants facts.thirteen
      facts.gainSmall
  refine ⟨TW, TE, weakWhole, emptyWhole, ?_⟩
  intro family D input
  let k := ⌊(facts.lower.rhoThird : ℝ) / 160⌋₊ + 1
  have threshold : (facts.lower.rhoThird : ℝ) / 160 < (k : ℝ) := by
    simpa only [k, Nat.cast_add, Nat.cast_one] using
      (Nat.lt_floor_add_one ((facts.lower.rhoThird : ℝ) / 160))
  obtain ⟨packet⟩ := select_actual_coarse_packet facts D input k
  let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N facts.trace
    (facts.R.atomsThinIcc facts.lowerLayer facts.sel.zetaU) (q97ActualFreeSparseSourceData M.data D)
  let oldWord := actualNonweakProfileAssembledWord gain input.full facts.trace splitting
    packet.measurable packet.phases
  let indexed := coarse_leaf_equiv gain input.full facts.trace splitting packet.measurable packet.phases
  let active : Leaf oldWord → Prop := fun old =>
    q97ActualSomeSparseProducedAtPhase M N gain facts.trace facts.R facts.sel facts.lower
      facts.full facts.lowerLayer D input.presentations input.tau cTwo cThree cFour k
        (indexed old).1 (packet.phases (indexed old).1)
  let control : ∀ old : Leaf oldWord, Bool →
      Option (oldWord.target old.1).incidence.proposition1217Tally → Prop :=
    fun old flag replacement => (active old → flag = false) ∧
      (flag = true → replacement = some TW) ∧
      (¬ active old → input.support ∩ originalCell input oldWord old = ∅ →
        flag = false ∧ replacement = some TE) ∧
      (replacement = none → active old)
  have slots : ∀ old : Leaf oldWord, ∃ flag : Bool,
      ∃ replacement : Option (oldWord.target old.1).incidence.proposition1217Tally,
        selected_slot_certificate constants input oldWord D old flag replacement ∧ control old flag replacement := by
    rintro ⟨first, branch⟩
    cases first with
    | split code rest =>
      cases rest
      let old := actualNonweakProfileAssembledLeaf gain input.full facts.trace splitting
        packet.measurable packet.phases code branch
      by_cases produced : q97ActualSomeSparseProducedAtPhase M N gain facts.trace facts.R facts.sel facts.lower
          facts.full facts.lowerLayer D input.presentations input.tau cTwo cThree cFour k code (packet.phases code)
      · obtain ⟨replacement, installed⟩ := actual_active_phase_slots facts D input k threshold packet code produced branch
        refine ⟨false, replacement, installed, ?_⟩
        refine ⟨fun _ => rfl, ?_, ?_, fun _ => produced⟩
        · intro impossible
          exact False.elim (Bool.noConfusion impossible)
        · intro absent
          exact False.elim (absent produced)
      · have fallback := packet.chosen code
        rcases fallback with ⟨emptyQualified, phaseLeaf⟩ | contradiction
        swap
        · exact False.elim (produced contradiction)
        have dominance := actual_fallback_support_dominance facts D input k packet code emptyQualified branch
        by_cases blank : input.support ∩ originalCell input oldWord old = ∅
        · refine ⟨false, some TE, ⟨?_, ?_, ?_⟩, ?_⟩
          · intro tally selected
            have same : TE = tally := Option.some.inj selected
            subst tally
            exact emptyWhole
          · intro tally selected
            have same : TE = tally := Option.some.inj selected
            subst tally
            exact Or.inr ⟨blank, rfl, emptyShapes⟩
          · intro weak replacements _oldLegal whole selected replaced leaf sameOld next
            have cutting : weak old ≠ true := by rw [show weak old = false from selected]; decide
            obtain ⟨_blank, legal, paid, classified, _bad, nine, lower⟩ :=
              emptyInstalled (q97ActualFreeSparseSourceData M.data D) input packet.measurable packet.phases
                code branch blank weak replacements whole leaf sameOld cutting replaced
            exact ⟨legal, paid, classified, nine, lower⟩
          · exact ⟨fun present => False.elim (produced present),
              fun impossible => False.elim (Bool.noConfusion impossible), fun _ _ => ⟨rfl, rfl⟩,
              by intro impossible; cases impossible⟩
        · have present : (input.support ∩ originalCell input oldWord old).Nonempty :=
            Set.nonempty_iff_ne_empty.mpr blank
          obtain ⟨_point, _insidePoint, _pointWeak, installed⟩ :=
            weakInstalled (q97ActualFreeSparseSourceData M.data D) input packet.measurable packet.phases
              code phaseLeaf branch dominance present
          refine ⟨true, some TW, ⟨?_, ?_, ?_⟩, ?_⟩
          · intro tally selected
            have same : TW = tally := Option.some.inj selected
            subst tally
            exact weakWhole
          · intro tally selected
            have same : TW = tally := Option.some.inj selected
            subst tally
            exact Or.inl (normal_tally_no_thirtyThreeB N facts.regular TW weakNormal)
          · intro weak replacements oldLegal whole selected replaced leaf sameOld next
            have selectedProgram : weak (actualSomeMixedLeafProgramOldLeaf input oldWord D weak replacements leaf) = true := by
              rw [sameOld]
              exact selected
            let other := actualSomeMixedLeafProgramWeakLeaf input oldWord D weak replacements leaf selectedProgram
            have read := actual_some_mixed_leaf_program_weak_readback input oldWord D weak replacements leaf selectedProgram
            have otherOld : actualLeafWeakWitnessOldLeaf input oldWord D replacements other = old :=
              read.1.trans sameOld
            obtain ⟨otherLegal, _otherPaid, otherClass, _otherBad, otherNine⟩ :=
              installed replacements whole other otherOld replaced
            have actual := actual_leaf_weak_witness_word_readback input oldWord D replacements oldLegal whole other
            have tallyOutput : outputMolecule (actualLeafWeakWitnessWord input oldWord D replacements) other =
                q1217TallyComponents TW := by
              have same : replacements (actualLeafWeakWitnessOldLeaf input oldWord D replacements other) = some TW := by
                let r : Leaf oldWord → Option N.data.incidence.proposition1217Tally := fun o => replacements o
                exact (congrArg r otherOld).trans replaced
              have read := actual.2.2.2.2
              rw [same] at read
              exact read
            have lower : q97ActualSomeLowerNoWeakAt input
                (actualLeafWeakWitnessWord input oldWord D replacements) other := by
              intro X member bad
              rw [tallyOutput] at member
              exact False.elim (normal_tally_no_thirtyThreeB N facts.regular TW weakNormal X member bad)
            have legal : leaf.2.Legal (initialState (next.target leaf.1)) := read.2.2.2.2.1.mpr otherLegal
            exact ⟨legal, gainPaidOnce_of_legal input next leaf legal,
              read.2.2.2.2.2.1.mpr otherClass,
              (read.2.2.2.2.2.2 constants.toConstants).mpr otherNine,
              mixed_weak_lower_read input oldWord D weak replacements leaf selectedProgram lower⟩
          · exact ⟨fun present => False.elim (produced present), fun _ => rfl,
              fun _ impossible => False.elim (blank impossible),
              by intro impossible; cases impossible⟩
  obtain ⟨weak, replacements, whole, replacementSources, controls, _caseSum, certified⟩ :=
    assemble_selected_slots constants input oldWord D packet.legal control slots
  refine ⟨⟨packet, weak, replacements, whole, replacementSources, ?_, ?_, ?_, ?_, certified⟩⟩
  · intro code branch kept
    exact (controls (actualNonweakProfileAssembledLeaf gain input.full facts.trace splitting
      packet.measurable packet.phases code branch)).2.2.2 kept
  · intro code produced branch
    exact (controls (actualNonweakProfileAssembledLeaf gain input.full facts.trace splitting
      packet.measurable packet.phases code branch)).1 produced
  · intro old selected
    exact (controls old).2.1 selected
  · intro code absent branch oldWordSplit oldWordRead old blank
    exact (controls old).2.2.1 absent blank

/-- The actual final cardinal is the sum of the programs installed on the
actual coarse/phase branches. No requested cardinal bound is an input. -/
theorem q97ActualSomeFinalCellResult.card
    {parameters : MoleculeData.Definition320Parameters} {M N : LabeledMolecule}
    {gain : InitialGainSet M.data} {d : ℕ} {K : LayerSelectionConstants}
    {cTwo cThree cFour cEight : ℝ} {constants : CombinationConstants}
    {facts : q97ActualSomeFinalCellSource parameters M N gain d K cTwo cThree cFour cEight constants}
    {family : Family} {D : M.data.incidence.SplittingData d}
    {input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) family d D.eps} {k : ℕ}
    {TW TE : N.data.incidence.proposition1217Tally}
    (result : q97ActualSomeFinalCellResult facts D input k TW TE) :
    let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N facts.trace
      (facts.R.atomsThinIcc facts.lowerLayer facts.sel.zetaU) (q97ActualFreeSparseSourceData M.data D)
    let oldWord := actualNonweakProfileAssembledWord gain input.full facts.trace splitting
      result.coarse.measurable result.coarse.phases
    Fintype.card (Leaf result.word) =
      ∑ code : Fin splitting.numCases,
        ∑ branch : (CutStaged.normalize (result.coarse.phases code)).Branch,
          (q97ActualSomeMixedLeafProgram input oldWord D result.weak result.replacements
            (actualNonweakProfileAssembledLeaf gain input.full facts.trace splitting
              result.coarse.measurable result.coarse.phases code branch)).subCases := by
  exact mixed_coarse_case_sum gain input.full facts.trace _ result.coarse.measurable
    result.coarse.phases input D result.weak result.replacements

/-- These are the real supplied sparse-owner or literal fallback actors
paid by the branchwise case theorem. Active branches have one cutting
program; weak-port programs occur only on actual coarse leaf slots. -/
theorem q97ActualSomeFinalCellResult.actors
    {parameters : MoleculeData.Definition320Parameters} {M N : LabeledMolecule}
    {gain : InitialGainSet M.data} {d : ℕ} {K : LayerSelectionConstants}
    {cTwo cThree cFour cEight : ℝ} {constants : CombinationConstants}
    {facts : q97ActualSomeFinalCellSource parameters M N gain d K cTwo cThree cFour cEight constants}
    {family : Family} {D : M.data.incidence.SplittingData d}
    {input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) family d D.eps} {k : ℕ}
    {TW TE : N.data.incidence.proposition1217Tally}
    (result : q97ActualSomeFinalCellResult facts D input k TW TE) :
    let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N facts.trace
      (facts.R.atomsThinIcc facts.lowerLayer facts.sel.zetaU) (q97ActualFreeSparseSourceData M.data D)
    let oldWord := actualNonweakProfileAssembledWord gain input.full facts.trace splitting
      result.coarse.measurable result.coarse.phases
    let A := facts.R.atomsThinIcc facts.lowerLayer facts.sel.zetaU
    let prefixD := q1218_actual_prefix_splittingData facts.trace (q97ActualFreeSparseSourceData M.data D)
    let freeGain := q1217ActualOutputGain N.data N.wellFormed A
      (q1218ActualInitialGain facts.trace gain) true
    ∀ code, q97ActualSomeCoarseCaseActor N facts.full facts.R facts.sel.zetaU A prefixD
      parameters.L freeGain k (result.coarse.phases code)
      (fun branch => q97ActualSomeMixedLeafProgram input oldWord D result.weak result.replacements
        (actualNonweakProfileAssembledLeaf gain input.full facts.trace splitting
          result.coarse.measurable result.coarse.phases code branch)) := by
  exact actual_selected_program_actors facts D input k result.coarse
    result.weak result.replacements result.cuttingActive

/-- All four actual leaf properties and the literal lower-carrier export
refer to this one installed Word, including its genuine empty cells. -/
theorem q97ActualSomeFinalCellResult.installed
    {parameters : MoleculeData.Definition320Parameters} {M N : LabeledMolecule}
    {gain : InitialGainSet M.data} {d : ℕ} {K : LayerSelectionConstants}
    {cTwo cThree cFour cEight : ℝ} {constants : CombinationConstants}
    {facts : q97ActualSomeFinalCellSource parameters M N gain d K cTwo cThree cFour cEight constants}
    {family : Family} {D : M.data.incidence.SplittingData d}
    {input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) family d D.eps} {k : ℕ}
    {TW TE : N.data.incidence.proposition1217Tally}
    (result : q97ActualSomeFinalCellResult facts D input k TW TE) :
    ∀ leaf : Leaf result.word,
      leaf.2.Legal (initialState (result.word.target leaf.1)) ∧
        GainPaidOnce (epsilon := D.eps) result.word leaf ∧ Classified input result.word leaf ∧
        NineFiftyOne constants.toConstants input result.word leaf ∧
        q97ActualSomeLowerNoWeakAt input result.word leaf := by
  exact result.certified

end
end Boltzmann.HardSphere.Proposition97Qualified
