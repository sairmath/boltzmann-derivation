module

public import Boltzmann.Estimates.Prop97C12RecLargeSameOwnerSmallBottomChoiceTwoCompletionExpense
public import Boltzmann.Estimates.Prop97C12RecLargeSameOwnerComplementUpperComponentBudget
public import Boltzmann.Estimates.Prop97C12RecLargeChoiceTwoPaymentUpper
public import Boltzmann.Estimates.Prop97LargeRootProducer
public import Boltzmann.Estimates.Prop97QualifiedGainLedger
public import Boltzmann.Estimates.Prop97C12NoThirtyThreeB

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem same_owner_original_upper_sum_le
    (source : InitialGainMolecule) (one : AtomLayer source.molecule.data.layers.bounds)
    (L : ℕ) (K : LayerSelectionConstants)
    (lowest : source.molecule.data.layers.bounds.ellLo = 1)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ L)
    (tail : ∀ later : AtomLayer source.molecule.data.layers.bounds, one.val < later.val →
      (layerSelectionLayerRecollisions source.molecule.data.layers
        source.molecule.wellFormed.bondOrientation later : ℝ) ≤
        K.cSix⁻¹ * (layerSelectionLayerRecollisions source.molecule.data.layers
          source.molecule.wellFormed.bondOrientation one : ℝ)) :
    ((∑ layer ∈ (Finset.univ : Finset
        (AtomLayer source.molecule.data.layers.bounds)).filter
          (fun layer => one.val < layer.val),
      layerSelectionLayerRecollisions source.molecule.data.layers
        source.molecule.wellFormed.bondOrientation layer : ℕ) : ℝ) ≤
      (L : ℝ) * (K.cSix⁻¹ *
        (layerSelectionLayerRecollisions source.molecule.data.layers
          source.molecule.wellFormed.bondOrientation one : ℝ)) := by
  classical
  let chosen := (Finset.univ : Finset (AtomLayer source.molecule.data.layers.bounds)).filter
    (fun layer => one.val < layer.val)
  have layerCount : chosen.card ≤ L := by
    have wholeCount : Fintype.card (AtomLayer source.molecule.data.layers.bounds) ≤ L := by
      rw [LayerBounds.card_atomLayer, lowest]
      have nonempty := source.molecule.data.layers.bounds.nonempty
      omega
    have chosenCount : chosen.card ≤ Fintype.card (AtomLayer source.molecule.data.layers.bounds) := by
      simpa only [Finset.card_univ] using
        (Finset.card_le_card (Finset.subset_univ chosen))
    exact chosenCount.trans wholeCount
  have tailNonnegative : 0 ≤ K.cSix⁻¹ *
      (layerSelectionLayerRecollisions source.molecule.data.layers
        source.molecule.wellFormed.bondOrientation one : ℝ) :=
    mul_nonneg (inv_nonneg.mpr (zero_le_one.trans K.one_le_cSix)) (Nat.cast_nonneg _)
  calc
    _ = ∑ layer ∈ chosen,
        (layerSelectionLayerRecollisions source.molecule.data.layers
          source.molecule.wellFormed.bondOrientation layer : ℝ) := by
      simp only [chosen, Nat.cast_sum]
    _ ≤ ∑ _layer ∈ chosen, K.cSix⁻¹ *
        (layerSelectionLayerRecollisions source.molecule.data.layers
          source.molecule.wellFormed.bondOrientation one : ℝ) :=
      Finset.sum_le_sum (fun layer member => tail layer (Finset.mem_filter.mp member).2)
    _ = (chosen.card : ℝ) * (K.cSix⁻¹ *
        (layerSelectionLayerRecollisions source.molecule.data.layers
          source.molecule.wellFormed.bondOrientation one : ℝ)) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr layerCount) tailNonnegative

theorem c12_recLarge_same_owner_small_bottom_choice_two_output
    {physical : Proposition325Parameters} {family : Family} {d : ℕ}
    (ell : PositiveCumulantLayerIndex physical.L)
    (source : InitialGainMolecule) (N : LabeledMolecule)
    (trace : ODeletionPrefix source.molecule.data N.data)
    (member : QualifiedMember (physical.fParameters ell) family source)
    (input : QualifiedSourceInput source family d physical.epsilon)
    (one : AtomLayer source.molecule.data.layers.bounds)
    (K : LayerSelectionConstants) (cEight : ℝ) (constants : CombinationConstants)
    (caseBaseTwo : 2 ≤ constants.caseBase)
    (eightTwo : 2 ≤ cEight)
    (sixGrowth : 10 * K.cFive ^ (physical.L * (physical.Gamma + 2) + 1) + 1 ≤ K.cSix)
    (sevenGrowth : 2 * K.cSix ^ (physical.Gamma + 1) *
      K.cFive ^ (physical.L * (physical.Gamma + 2) + 1) ≤ K.cSeven)
    (scale : 4 * K.cSeven ^ physical.L * K.cSix ^ (physical.Gamma + 1) *
      K.cFive ^ (physical.L * (physical.Gamma + 2)) ≤ cEight)
    (tenPower : K.cTen = (cEight ^ 100) ^ 100)
    (twelvePower : K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100)
    (fiveDebt : 8 * ((d : ℝ) + upsilon d / 2) ≤
      (upsilon d ^ 2 / (8 * (upsilon d * ((physical.Gamma : ℝ) + 1) + (d : ℝ))) /
        (160 * (physical.L : ℝ))) * K.cFive)
    (rootPayment : 9 * K.cTwelve ≤ constants.cTwelve)
    (largeRootGain : 34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve ≤ constants.cThirteen)
    (gainSmall : source.gain.ends.card < 8 * source.molecule.definition71Rho)
    (rootSmall : (source.molecule.data.layers.rootLineNumber : ℝ) <
      constants.cTwelve⁻¹ * (source.definition71Rho : ℝ))
    (oneLower : K.cSix⁻¹ ^ one.val * (K.cTen⁻¹ *
      (source.molecule.definition71Rho : ℝ)) < C12ChoiceTwo.layerR source one)
    (tail : ∀ later : AtomLayer source.molecule.data.layers.bounds, one.val < later.val →
      (layerSelectionLayerRecollisions source.molecule.data.layers
        source.molecule.wellFormed.bondOrientation later : ℝ) ≤
        K.cSix⁻¹ * C12ChoiceTwo.layerR source one)
    (indices : ∀ layer : AtomLayer N.data.layers.bounds,
      (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ)
    (actual : q97ActualRecLargeUpperThinSource source.molecule N trace one
      physical.L physical.Gamma K indices)
    (smallBottom :
      let R := actualGlobalThinRefinement N.data N.wellFormed indices
      let bot : ThinLayer N.data.layers.bounds := ⟨AtomLayer.cast trace.bounds_eq one, 0⟩
      let X := q97ActualRecLargeCyclicSeedFamily source.molecule N trace one
      (N.data.incidence.p1211ComponentNumber (R.atomsThinIcc bot bot) X : ℝ) <
        K.cFive⁻¹ * C12ChoiceTwo.layerR source one) :
    Nonempty (Output constants.toConstants input) := by
  classical
  have layerRange : 1 ≤ ell.val ∧ ell.val ≤ physical.L :=
    Finset.mem_Icc.mp ell.property
  have positiveLayers : 0 < physical.L :=
    Nat.zero_lt_one.trans_le (layerRange.1.trans layerRange.2)

  have sourceBounds : source.molecule.data.layers.bounds.ellLo = 1 ∧
      source.molecule.data.layers.bounds.ellHi = ell.val := by
    cases family with
    | regular =>
      have bounded : source.ExactIsFRepresentative (physical.fParameters ell) := member.1
      exact ⟨bounded.1, bounded.2.1⟩
    | error =>
      have bounded : source.ExactIsFErrorRepresentativeBounded
          (physical.fParameters ell) := member.1
      exact ⟨bounded.1.1, bounded.1.2.1⟩
  have lowest : source.molecule.data.layers.bounds.ellLo = 1 := sourceBounds.1
  have highest : source.molecule.data.layers.bounds.ellHi ≤ physical.L :=
    sourceBounds.2.le.trans layerRange.2

  have forest : source.molecule.data.ExactLayerClusterGraphIsForest
      source.molecule.wellFormed one := by
    cases family with
    | regular =>
      have bounded : source.ExactIsFRepresentative (physical.fParameters ell) := member.1
      exact bounded.2.2.2.2.2.1.1 one
    | error =>
      have bounded : source.ExactIsFErrorRepresentativeBounded
          (physical.fParameters ell) := member.1
      exact bounded.1.2.2.2.2.2.2.1.1 one

  have logOne : (1 : ℝ) ≤ |Real.log physical.epsilon| := by
    have capOne : (1 : ℝ) ≤ (physical.A physical.L : ℝ) := by
      exact_mod_cast physical.A_positive physical.L le_rfl
    exact capOne.trans physical.A_terminal_cast_le_log

  have rankPositive : 0 < C12ChoiceTwo.layerR source one := by
    have lowerNonnegative : 0 ≤ K.cSix⁻¹ ^ one.val *
        (K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ)) :=
      mul_nonneg (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans K.one_le_cSix)) _)
        (mul_nonneg (inv_nonneg.mpr (zero_le_one.trans K.one_le_cTen))
          (Nat.cast_nonneg _))
    exact lt_of_le_of_lt lowerNonnegative oneLower

  let R := actualGlobalThinRefinement N.data N.wellFormed indices
  let bot : ThinLayer N.data.layers.bounds := ⟨AtomLayer.cast trace.bounds_eq one, 0⟩
  let X := q97ActualRecLargeCyclicSeedFamily source.molecule N trace one
  let A := R.atomsThinIcc bot bot
  let Y := N.data.incidence.p1211MarkedUnion A X
  let D := R.atomsThinIio bot
  let U := ((Finset.univ : Finset N.data.incidence.Atom) \ Y) \ D
  obtain ⟨roots, _rootsSubset, _rootsCard, C, _Qcard, credit, small, combinedExpense⟩ :=
    c12_recLarge_same_owner_small_bottom_choice_two_completion_expense
      source N trace member input one forest physical.L K indices actual smallBottom
  have actualCredit : C12ChoiceTwo.layerR source one ≤ (physical.Gamma : ℝ) *
      ((Fintype.card C.Q : ℝ) + (roots.card : ℝ)) := credit
  have gammaPositive : 0 < physical.Gamma := by
    by_contra absent
    have zero : physical.Gamma = 0 := Nat.eq_zero_of_not_pos absent
    have rankNonpositive : C12ChoiceTwo.layerR source one ≤ 0 := by
      simpa only [zero, Nat.cast_zero, zero_mul] using actualCredit
    exact (not_le_of_gt rankPositive) rankNonpositive

  have originalUpperBound := same_owner_original_upper_sum_le source one
    physical.L K lowest highest tail
  let H : ℕ := source.molecule.data.layers.rootLineNumber
  let Ucomp : ℕ := N.data.incidence.bondComponentNumber U
  let upperR : ℕ :=
    ∑ layer ∈ (Finset.univ : Finset
      (AtomLayer source.molecule.data.layers.bounds)).filter
        (fun layer => one.val < layer.val),
      layerSelectionLayerRecollisions source.molecule.data.layers
        source.molecule.wellFormed.bondOrientation layer
  let extra : ℕ := Ucomp + H + trace.stepCount

  -- The new actual U producer is called on the SAME source/trace/one/indices.
  have uBudget : Ucomp ≤ H + 2 * trace.stepCount + 2 * ((physical.Gamma + 1) * upperR) := by
    exact c12_recLarge_same_owner_complement_upper_component_budget
      source N trace member one physical.L K indices actual

  -- This is only Nat arithmetic on the actual produced U bound.
  have extraBound : extra ≤ 2 * source.molecule.data.layers.rootLineNumber +
      3 * trace.stepCount + 2 * ((physical.Gamma + 1) * upperR) := by
    change Ucomp + H + trace.stepCount ≤ 2 * H +
      3 * trace.stepCount + 2 * ((physical.Gamma + 1) * upperR)
    calc
      _ ≤ (H + 2 * trace.stepCount + 2 * ((physical.Gamma + 1) * upperR)) +
          H + trace.stepCount :=
        Nat.add_le_add_right (Nat.add_le_add_right uBudget H) trace.stepCount
      _ = _ := by omega

  have sigmaBound : (trace.stepCount : ℝ) ≤
      (physical.L : ℝ) * (K.cSix⁻¹ * C12ChoiceTwo.layerR source one) := actual.tailBudget
  have upperBound : (upperR : ℝ) ≤
      (physical.L : ℝ) * (K.cSix⁻¹ * C12ChoiceTwo.layerR source one) := originalUpperBound

  -- Only the cc-owned scalar producer is used. It is not re-proved here.
  have extraPaid : (d : ℝ) * (extra : ℝ) ≤ upsilon d / 16 *
      ((physical.Gamma : ℝ)⁻¹ * C12ChoiceTwo.layerR source one) :=
    C12ChoiceTwo.caseA_upper_extraPaid source d physical.L physical.Gamma positiveLayers gammaPositive
      K cEight constants highest eightTwo sixGrowth sevenGrowth scale tenPower
      twelvePower fiveDebt rootPayment largeRootGain gainSmall rootSmall one oneLower
      trace.stepCount upperR extra sigmaBound upperBound extraBound

  have mergedBound : C.fourTotal + GoodnessContext.emptyEndCount N.data.incidence ≤
      roots.card + extra := by
    simpa only [extra, H, Ucomp, Nat.add_assoc] using combinedExpense
  have fourBound : C.fourTotal ≤ roots.card + extra :=
    (Nat.le_add_right C.fourTotal (GoodnessContext.emptyEndCount N.data.incidence)).trans
      mergedBound

  -- The same original source/trace supplies the separate empty-end bound required
  -- by the EXISTING chainWord score consumer. No new geometric estimate is used.
  have componentEmpty := q97_qualified_prefix_component_empty_budget
    (physical.fParameters ell) family source member trace
  have emptyBound : GoodnessContext.emptyEndCount N.data.incidence ≤
      source.molecule.data.layers.rootLineNumber + trace.stepCount :=
    (Nat.le_add_left (GoodnessContext.emptyEndCount N.data.incidence)
      (N.data.incidence.bondComponentNumber Finset.univ)).trans componentEmpty

  have dimension : 1 ≤ d := by
    have atLeastTwo := input.dimension
    omega
  have scalarScore := C12ChoiceTwo.caseA_score source d physical.L physical.Gamma dimension
    positiveLayers K cEight constants highest eightTwo sixGrowth sevenGrowth
    scale tenPower twelvePower fiveDebt rootPayment largeRootGain gainSmall
    rootSmall one oneLower (Fintype.card C.Q) roots.card C.fourTotal
    (GoodnessContext.emptyEndCount N.data.incidence) trace.stepCount extra
    credit small sigmaBound fourBound extraPaid emptyBound

  have nonempty : (Finset.univ : Finset N.data.incidence.Atom).Nonempty := by
    classical
    by_contra absent
    have emptyUniverse : (Finset.univ : Finset N.data.incidence.Atom) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp absent
    have cardBound := C.card_Q_le (d := d)
    have emptyCard : (Finset.univ : Finset N.data.incidence.Atom).card = 0 := by
      rw [emptyUniverse, Finset.card_empty]
    have noGoods : Fintype.card C.Q = 0 :=
      Nat.eq_zero_of_le_zero (cardBound.trans_eq emptyCard)
    have dReal : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast dimension
    have costNonnegative : 0 ≤ ((d : ℝ) - 1) *
        ((C.fourTotal : ℝ) + (GoodnessContext.emptyEndCount N.data.incidence : ℝ)) :=
      mul_nonneg (sub_nonneg.mpr dReal)
        (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have targetNonnegative : 0 ≤
        (source.definition71Rho : ℝ) / constants.cThirteen :=
      div_nonneg (Nat.cast_nonneg _) constants.cThirteen_pos.le
    have negativeScore : (source.definition71Rho : ℝ) / constants.cThirteen <
        -(((d : ℝ) - 1) *
          ((C.fourTotal : ℝ) + (GoodnessContext.emptyEndCount N.data.incidence : ℝ))) := by
      simpa only [noGoods, Nat.cast_zero, mul_zero, zero_sub] using scalarScore
    have targetNegative : (source.definition71Rho : ℝ) / constants.cThirteen < 0 :=
      negativeScore.trans_le (neg_nonpos.mpr costNonnegative)
    exact (not_lt_of_ge targetNonnegative) targetNegative

  -- No second tree, chain, support or gain is selected by this application.
  -- `nonempty` must be a previously proved same-N atom-universe fact.
  have nineFiftyOne
      (leaf : Leaf (C12ChoiceTwo.chainWord source trace actual.full C)) :
      NineFiftyOne constants.toConstants input
        (C12ChoiceTwo.chainWord source trace actual.full C) leaf :=
    C12ChoiceTwo.chainWord_nineFiftyOne input trace actual.full C nonempty
      physical.L physical.Gamma positiveLayers K cEight constants highest eightTwo sixGrowth
      sevenGrowth scale tenPower twelvePower fiveDebt rootPayment largeRootGain
      gainSmall rootSmall one oneLower (Fintype.card C.Q) roots.card extra
      (Nat.le_refl _) credit small sigmaBound fourBound extraPaid emptyBound leaf
  let word : Word source d := C12ChoiceTwo.chainWord source trace actual.full C

  have atomBound : N.data.incidence.atomCount <=
      source.molecule.data.incidence.atomCount := by
    simpa only [Identity.card] using
      Fintype.card_le_of_injective trace.retainedAtomEmbedding
        trace.retainedAtomEmbedding.injective

  have casesN : Fintype.card (Leaf word) <= 2 ^ N.data.incidence.atomCount := by
    simpa only [word, Finset.card_univ, Identity.card] using
      C12ChoiceTwo.chainWord_card_leaf_le trace actual.full C

  have samewordLeafCount : (Fintype.card (Leaf word) : Real) <=
      constants.caseBase ^ source.molecule.data.incidence.atomCount *
        Real.rpow |Real.log physical.epsilon| (constants.cStar * (source.definition71Rho : Real)) :=
    Proposition97LargeRoot.largeRoot_leafCount_real caseBaseTwo
      (zero_le_one.trans constants.cStar_one) logOne casesN atomBound
      source.definition71Rho

  have samewordLegal (leaf : Leaf word) :
      leaf.2.Legal (initialState (word.target leaf.1)) :=
    (C12ChoiceTwo.chainWord_run trace actual.full C nonempty leaf).1

  have samewordGainPaidOnce (leaf : Leaf word) :
      GainPaidOnce (epsilon := physical.epsilon) word leaf :=
    gainPaidOnce_of_legal input word leaf (samewordLegal leaf)

  exact ⟨{
    word := word
    legal := samewordLegal
    leafCount := samewordLeafCount
    classified := fun leaf => C12ChoiceTwo.chainWord_classified input trace actual.full C nonempty leaf
    paidOnce := samewordGainPaidOnce
    estimate := nineFiftyOne }⟩


/-- Case A of Proposition 12.11 from the source facts it reads, with the lower
no-weak export: the Choice 2 word has no `{33B}` component. -/
theorem c12_recLarge_same_owner_small_bottom_choice_two_output_export_of_facts
    {physical : Proposition325Parameters} {family : Family} {d : ℕ}
    (ell : PositiveCumulantLayerIndex physical.L)
    (source : InitialGainMolecule) (N : LabeledMolecule)
    (trace : ODeletionPrefix source.molecule.data N.data)
    (lowest : source.molecule.data.layers.bounds.ellLo = 1)
    (highestEll : source.molecule.data.layers.bounds.ellHi = (physical.fParameters ell).ell)
    (lifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (carrier : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
      ExactLayerCarrierBounded source.molecule.data source.molecule.wellFormed layer
        ((physical.fParameters ell).particleCap layer.1)
        ((physical.fParameters ell).clusterCap layer.1) (physical.fParameters ell).recollisionCap)
    (clauseB : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
      source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
    (forests : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
      source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
    (sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (input : QualifiedSourceInput source family d physical.epsilon)
    (one : AtomLayer source.molecule.data.layers.bounds)
    (K : LayerSelectionConstants) (cEight : ℝ) (constants : CombinationConstants)
    (caseBaseTwo : 2 ≤ constants.caseBase)
    (eightTwo : 2 ≤ cEight)
    (sixGrowth : 10 * K.cFive ^ (physical.L * (physical.Gamma + 2) + 1) + 1 ≤ K.cSix)
    (sevenGrowth : 2 * K.cSix ^ (physical.Gamma + 1) *
      K.cFive ^ (physical.L * (physical.Gamma + 2) + 1) ≤ K.cSeven)
    (scale : 4 * K.cSeven ^ physical.L * K.cSix ^ (physical.Gamma + 1) *
      K.cFive ^ (physical.L * (physical.Gamma + 2)) ≤ cEight)
    (tenPower : K.cTen = (cEight ^ 100) ^ 100)
    (twelvePower : K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100)
    (fiveDebt : 8 * ((d : ℝ) + upsilon d / 2) ≤
      (upsilon d ^ 2 / (8 * (upsilon d * ((physical.Gamma : ℝ) + 1) + (d : ℝ))) /
        (160 * (physical.L : ℝ))) * K.cFive)
    (rootPayment : 9 * K.cTwelve ≤ constants.cTwelve)
    (largeRootGain : 34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve ≤ constants.cThirteen)
    (gainSmall : source.gain.ends.card < 8 * source.molecule.definition71Rho)
    (rootSmall : (source.molecule.data.layers.rootLineNumber : ℝ) <
      constants.cTwelve⁻¹ * (source.definition71Rho : ℝ))
    (oneLower : K.cSix⁻¹ ^ one.val * (K.cTen⁻¹ *
      (source.molecule.definition71Rho : ℝ)) < C12ChoiceTwo.layerR source one)
    (tail : ∀ later : AtomLayer source.molecule.data.layers.bounds, one.val < later.val →
      (layerSelectionLayerRecollisions source.molecule.data.layers
        source.molecule.wellFormed.bondOrientation later : ℝ) ≤
        K.cSix⁻¹ * C12ChoiceTwo.layerR source one)
    (indices : ∀ layer : AtomLayer N.data.layers.bounds,
      (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ)
    (actual : q97ActualRecLargeUpperThinSource source.molecule N trace one
      physical.L physical.Gamma K indices)
    (smallBottom :
      let R := actualGlobalThinRefinement N.data N.wellFormed indices
      let bot : ThinLayer N.data.layers.bounds := ⟨AtomLayer.cast trace.bounds_eq one, 0⟩
      let X := q97ActualRecLargeCyclicSeedFamily source.molecule N trace one
      (N.data.incidence.p1211ComponentNumber (R.atomsThinIcc bot bot) X : ℝ) <
        K.cFive⁻¹ * C12ChoiceTwo.layerR source one) :
    ∃ output : Output constants.toConstants input,
      Boltzmann.Molecule.MixedFixedRootComposition.Blocks.LowerNoWeakExport output := by
  classical
  have layerRange : 1 ≤ ell.val ∧ ell.val ≤ physical.L :=
    Finset.mem_Icc.mp ell.property
  have positiveLayers : 0 < physical.L :=
    Nat.zero_lt_one.trans_le (layerRange.1.trans layerRange.2)

  have highest : source.molecule.data.layers.bounds.ellHi ≤ physical.L := by
    rw [highestEll]
    exact (physical.fParameters ell).ell_le_L
  have forest : source.molecule.data.ExactLayerClusterGraphIsForest
      source.molecule.wellFormed one := forests one

  have logOne : (1 : ℝ) ≤ |Real.log physical.epsilon| := by
    have capOne : (1 : ℝ) ≤ (physical.A physical.L : ℝ) := by
      exact_mod_cast physical.A_positive physical.L le_rfl
    exact capOne.trans physical.A_terminal_cast_le_log

  have rankPositive : 0 < C12ChoiceTwo.layerR source one := by
    have lowerNonnegative : 0 ≤ K.cSix⁻¹ ^ one.val *
        (K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ)) :=
      mul_nonneg (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans K.one_le_cSix)) _)
        (mul_nonneg (inv_nonneg.mpr (zero_le_one.trans K.one_le_cTen))
          (Nat.cast_nonneg _))
    exact lt_of_le_of_lt lowerNonnegative oneLower

  let R := actualGlobalThinRefinement N.data N.wellFormed indices
  let bot : ThinLayer N.data.layers.bounds := ⟨AtomLayer.cast trace.bounds_eq one, 0⟩
  let X := q97ActualRecLargeCyclicSeedFamily source.molecule N trace one
  let A := R.atomsThinIcc bot bot
  let Y := N.data.incidence.p1211MarkedUnion A X
  let D := R.atomsThinIio bot
  let U := ((Finset.univ : Finset N.data.incidence.Atom) \ Y) \ D
  obtain ⟨roots, _rootsSubset, _rootsCard, C, _Qcard, credit, small, combinedExpense⟩ :=
    c12_recLarge_same_owner_small_bottom_choice_two_completion_expense_of_facts
      source N trace sourceNoTwo clauseB lifespans input one
      (fun cluster => ((carrier one).2.2 cluster).2) forest physical.L K indices actual smallBottom
  have actualCredit : C12ChoiceTwo.layerR source one ≤ (physical.Gamma : ℝ) *
      ((Fintype.card C.Q : ℝ) + (roots.card : ℝ)) := credit
  have gammaPositive : 0 < physical.Gamma := by
    by_contra absent
    have zero : physical.Gamma = 0 := Nat.eq_zero_of_not_pos absent
    have rankNonpositive : C12ChoiceTwo.layerR source one ≤ 0 := by
      simpa only [zero, Nat.cast_zero, zero_mul] using actualCredit
    exact (not_le_of_gt rankPositive) rankNonpositive

  have originalUpperBound := same_owner_original_upper_sum_le source one
    physical.L K lowest highest tail
  let H : ℕ := source.molecule.data.layers.rootLineNumber
  let Ucomp : ℕ := N.data.incidence.bondComponentNumber U
  let upperR : ℕ :=
    ∑ layer ∈ (Finset.univ : Finset
      (AtomLayer source.molecule.data.layers.bounds)).filter
        (fun layer => one.val < layer.val),
      layerSelectionLayerRecollisions source.molecule.data.layers
        source.molecule.wellFormed.bondOrientation layer
  let extra : ℕ := Ucomp + H + trace.stepCount

  -- The new actual U producer is called on the SAME source/trace/one/indices.
  have uBudget : Ucomp ≤ H + 2 * trace.stepCount + 2 * ((physical.Gamma + 1) * upperR) := by
    exact c12_recLarge_same_owner_complement_upper_component_budget_of_facts
      (parameters := physical.fParameters ell)
      source N trace clauseB forests one physical.L K indices actual

  -- This is only Nat arithmetic on the actual produced U bound.
  have extraBound : extra ≤ 2 * source.molecule.data.layers.rootLineNumber +
      3 * trace.stepCount + 2 * ((physical.Gamma + 1) * upperR) := by
    change Ucomp + H + trace.stepCount ≤ 2 * H +
      3 * trace.stepCount + 2 * ((physical.Gamma + 1) * upperR)
    calc
      _ ≤ (H + 2 * trace.stepCount + 2 * ((physical.Gamma + 1) * upperR)) +
          H + trace.stepCount :=
        Nat.add_le_add_right (Nat.add_le_add_right uBudget H) trace.stepCount
      _ = _ := by omega

  have sigmaBound : (trace.stepCount : ℝ) ≤
      (physical.L : ℝ) * (K.cSix⁻¹ * C12ChoiceTwo.layerR source one) := actual.tailBudget
  have upperBound : (upperR : ℝ) ≤
      (physical.L : ℝ) * (K.cSix⁻¹ * C12ChoiceTwo.layerR source one) := originalUpperBound

  -- Only the cc-owned scalar producer is used. It is not re-proved here.
  have extraPaid : (d : ℝ) * (extra : ℝ) ≤ upsilon d / 16 *
      ((physical.Gamma : ℝ)⁻¹ * C12ChoiceTwo.layerR source one) :=
    C12ChoiceTwo.caseA_upper_extraPaid source d physical.L physical.Gamma positiveLayers gammaPositive
      K cEight constants highest eightTwo sixGrowth sevenGrowth scale tenPower
      twelvePower fiveDebt rootPayment largeRootGain gainSmall rootSmall one oneLower
      trace.stepCount upperR extra sigmaBound upperBound extraBound

  have mergedBound : C.fourTotal + GoodnessContext.emptyEndCount N.data.incidence ≤
      roots.card + extra := by
    simpa only [extra, H, Ucomp, Nat.add_assoc] using combinedExpense
  have fourBound : C.fourTotal ≤ roots.card + extra :=
    (Nat.le_add_right C.fourTotal (GoodnessContext.emptyEndCount N.data.incidence)).trans
      mergedBound

  -- The same original source/trace supplies the separate empty-end bound required
  -- by the EXISTING chainWord score consumer. No new geometric estimate is used.
  have componentEmpty : N.data.incidence.bondComponentNumber Finset.univ +
      GoodnessContext.emptyEndCount N.data.incidence ≤
        source.molecule.data.layers.rootLineNumber + trace.stepCount :=
    (q97_actual_prefix_component_empty_growth trace).trans
      (Nat.add_le_add_right (source.molecule.data.bondComponentNumber_univ_add_emptyEndCount_le_rootLineNumber
        source.molecule.wellFormed clauseB lifespans) trace.stepCount)
  have emptyBound : GoodnessContext.emptyEndCount N.data.incidence ≤
      source.molecule.data.layers.rootLineNumber + trace.stepCount :=
    (Nat.le_add_left (GoodnessContext.emptyEndCount N.data.incidence)
      (N.data.incidence.bondComponentNumber Finset.univ)).trans componentEmpty

  have dimension : 1 ≤ d := by
    have atLeastTwo := input.dimension
    omega
  have scalarScore := C12ChoiceTwo.caseA_score source d physical.L physical.Gamma dimension
    positiveLayers K cEight constants highest eightTwo sixGrowth sevenGrowth
    scale tenPower twelvePower fiveDebt rootPayment largeRootGain gainSmall
    rootSmall one oneLower (Fintype.card C.Q) roots.card C.fourTotal
    (GoodnessContext.emptyEndCount N.data.incidence) trace.stepCount extra
    credit small sigmaBound fourBound extraPaid emptyBound

  have nonempty : (Finset.univ : Finset N.data.incidence.Atom).Nonempty := by
    classical
    by_contra absent
    have emptyUniverse : (Finset.univ : Finset N.data.incidence.Atom) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp absent
    have cardBound := C.card_Q_le (d := d)
    have emptyCard : (Finset.univ : Finset N.data.incidence.Atom).card = 0 := by
      rw [emptyUniverse, Finset.card_empty]
    have noGoods : Fintype.card C.Q = 0 :=
      Nat.eq_zero_of_le_zero (cardBound.trans_eq emptyCard)
    have dReal : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast dimension
    have costNonnegative : 0 ≤ ((d : ℝ) - 1) *
        ((C.fourTotal : ℝ) + (GoodnessContext.emptyEndCount N.data.incidence : ℝ)) :=
      mul_nonneg (sub_nonneg.mpr dReal)
        (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have targetNonnegative : 0 ≤
        (source.definition71Rho : ℝ) / constants.cThirteen :=
      div_nonneg (Nat.cast_nonneg _) constants.cThirteen_pos.le
    have negativeScore : (source.definition71Rho : ℝ) / constants.cThirteen <
        -(((d : ℝ) - 1) *
          ((C.fourTotal : ℝ) + (GoodnessContext.emptyEndCount N.data.incidence : ℝ))) := by
      simpa only [noGoods, Nat.cast_zero, mul_zero, zero_sub] using scalarScore
    have targetNegative : (source.definition71Rho : ℝ) / constants.cThirteen < 0 :=
      negativeScore.trans_le (neg_nonpos.mpr costNonnegative)
    exact (not_lt_of_ge targetNonnegative) targetNegative

  -- No second tree, chain, support or gain is selected by this application.
  -- `nonempty` must be a previously proved same-N atom-universe fact.
  have nineFiftyOne
      (leaf : Leaf (C12ChoiceTwo.chainWord source trace actual.full C)) :
      NineFiftyOne constants.toConstants input
        (C12ChoiceTwo.chainWord source trace actual.full C) leaf :=
    C12ChoiceTwo.chainWord_nineFiftyOne input trace actual.full C nonempty
      physical.L physical.Gamma positiveLayers K cEight constants highest eightTwo sixGrowth
      sevenGrowth scale tenPower twelvePower fiveDebt rootPayment largeRootGain
      gainSmall rootSmall one oneLower (Fintype.card C.Q) roots.card extra
      (Nat.le_refl _) credit small sigmaBound fourBound extraPaid emptyBound leaf
  let word : Word source d := C12ChoiceTwo.chainWord source trace actual.full C

  have atomBound : N.data.incidence.atomCount <=
      source.molecule.data.incidence.atomCount := by
    simpa only [Identity.card] using
      Fintype.card_le_of_injective trace.retainedAtomEmbedding
        trace.retainedAtomEmbedding.injective

  have casesN : Fintype.card (Leaf word) <= 2 ^ N.data.incidence.atomCount := by
    simpa only [word, Finset.card_univ, Identity.card] using
      C12ChoiceTwo.chainWord_card_leaf_le trace actual.full C

  have samewordLeafCount : (Fintype.card (Leaf word) : Real) <=
      constants.caseBase ^ source.molecule.data.incidence.atomCount *
        Real.rpow |Real.log physical.epsilon| (constants.cStar * (source.definition71Rho : Real)) :=
    Proposition97LargeRoot.largeRoot_leafCount_real caseBaseTwo
      (zero_le_one.trans constants.cStar_one) logOne casesN atomBound
      source.definition71Rho

  have samewordLegal (leaf : Leaf word) :
      leaf.2.Legal (initialState (word.target leaf.1)) :=
    (C12ChoiceTwo.chainWord_run trace actual.full C nonempty leaf).1

  have samewordGainPaidOnce (leaf : Leaf word) :
      GainPaidOnce (epsilon := physical.epsilon) word leaf :=
    gainPaidOnce_of_legal input word leaf (samewordLegal leaf)

  let output : Output constants.toConstants input :=
    { word := word
      legal := samewordLegal
      leafCount := samewordLeafCount
      classified := fun leaf =>
        C12ChoiceTwo.chainWord_classified input trace actual.full C nonempty leaf
      paidOnce := samewordGainPaidOnce
      estimate := nineFiftyOne }
  refine ⟨output, c12_lowerNoWeakExport_of_noThirtyThreeB output ?_⟩
  intro leaf X member
  obtain ⟨i, position⟩ := List.getElem?_of_mem member
  exact C12ChoiceTwo.chainWord_noThirtyThreeB trace actual.full C nonempty leaf i X position

/-- Case A of Proposition 12.11 from the source facts it reads (the fields of
the shared small-root package), with no family membership. -/
theorem c12_recLarge_same_owner_small_bottom_choice_two_output_of_facts
    {physical : Proposition325Parameters} {family : Family} {d : ℕ}
    (ell : PositiveCumulantLayerIndex physical.L)
    (source : InitialGainMolecule) (N : LabeledMolecule)
    (trace : ODeletionPrefix source.molecule.data N.data)
    (lowest : source.molecule.data.layers.bounds.ellLo = 1)
    (highestEll : source.molecule.data.layers.bounds.ellHi = (physical.fParameters ell).ell)
    (lifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (carrier : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
      ExactLayerCarrierBounded source.molecule.data source.molecule.wellFormed layer
        ((physical.fParameters ell).particleCap layer.1)
        ((physical.fParameters ell).clusterCap layer.1) (physical.fParameters ell).recollisionCap)
    (clauseB : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
      source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
    (forests : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
      source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
    (sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (input : QualifiedSourceInput source family d physical.epsilon)
    (one : AtomLayer source.molecule.data.layers.bounds)
    (K : LayerSelectionConstants) (cEight : ℝ) (constants : CombinationConstants)
    (caseBaseTwo : 2 ≤ constants.caseBase)
    (eightTwo : 2 ≤ cEight)
    (sixGrowth : 10 * K.cFive ^ (physical.L * (physical.Gamma + 2) + 1) + 1 ≤ K.cSix)
    (sevenGrowth : 2 * K.cSix ^ (physical.Gamma + 1) *
      K.cFive ^ (physical.L * (physical.Gamma + 2) + 1) ≤ K.cSeven)
    (scale : 4 * K.cSeven ^ physical.L * K.cSix ^ (physical.Gamma + 1) *
      K.cFive ^ (physical.L * (physical.Gamma + 2)) ≤ cEight)
    (tenPower : K.cTen = (cEight ^ 100) ^ 100)
    (twelvePower : K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100)
    (fiveDebt : 8 * ((d : ℝ) + upsilon d / 2) ≤
      (upsilon d ^ 2 / (8 * (upsilon d * ((physical.Gamma : ℝ) + 1) + (d : ℝ))) /
        (160 * (physical.L : ℝ))) * K.cFive)
    (rootPayment : 9 * K.cTwelve ≤ constants.cTwelve)
    (largeRootGain : 34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve ≤ constants.cThirteen)
    (gainSmall : source.gain.ends.card < 8 * source.molecule.definition71Rho)
    (rootSmall : (source.molecule.data.layers.rootLineNumber : ℝ) <
      constants.cTwelve⁻¹ * (source.definition71Rho : ℝ))
    (oneLower : K.cSix⁻¹ ^ one.val * (K.cTen⁻¹ *
      (source.molecule.definition71Rho : ℝ)) < C12ChoiceTwo.layerR source one)
    (tail : ∀ later : AtomLayer source.molecule.data.layers.bounds, one.val < later.val →
      (layerSelectionLayerRecollisions source.molecule.data.layers
        source.molecule.wellFormed.bondOrientation later : ℝ) ≤
        K.cSix⁻¹ * C12ChoiceTwo.layerR source one)
    (indices : ∀ layer : AtomLayer N.data.layers.bounds,
      (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ)
    (actual : q97ActualRecLargeUpperThinSource source.molecule N trace one
      physical.L physical.Gamma K indices)
    (smallBottom :
      let R := actualGlobalThinRefinement N.data N.wellFormed indices
      let bot : ThinLayer N.data.layers.bounds := ⟨AtomLayer.cast trace.bounds_eq one, 0⟩
      let X := q97ActualRecLargeCyclicSeedFamily source.molecule N trace one
      (N.data.incidence.p1211ComponentNumber (R.atomsThinIcc bot bot) X : ℝ) <
        K.cFive⁻¹ * C12ChoiceTwo.layerR source one) :
    Nonempty (Output constants.toConstants input) := by
  obtain ⟨output, _export⟩ := c12_recLarge_same_owner_small_bottom_choice_two_output_export_of_facts
    ell source N trace lowest highestEll lifespans carrier clauseB forests sourceNoTwo input one K
    cEight constants caseBaseTwo eightTwo sixGrowth sevenGrowth scale tenPower twelvePower fiveDebt
    rootPayment largeRootGain gainSmall rootSmall oneLower tail indices actual smallBottom
  exact ⟨output⟩

end
end Boltzmann.HardSphere.Proposition97Qualified
