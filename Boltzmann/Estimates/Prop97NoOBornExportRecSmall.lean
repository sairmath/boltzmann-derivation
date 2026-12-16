module

public import Boltzmann.Estimates.Prop97ActualHalfNoneFullProfileOutput
public import Boltzmann.Estimates.Prop97ActualSomeFinalOutput
public import Boltzmann.Estimates.Prop97NoOBornExportBase

/-!
# The no-O-born trace export: the recollision-small branch (NONE and SOME)

Locked arXiv:2408.07818v3: Proposition 9.7 (printed pp. 84–85), Definition 12.8
and Proposition 12.9 (the layer refining), Proposition 12.17 (the selected
half, NONE and SOME).

Both executions of the recollision-small branch run on the completed original
layer refinement of the selected packet: the NONE word is assembled on
`packet.trace`, the SOME word on `facts.trace`, and every assembly step keeps
these prefixes. A completed refinement splices no empty end
(`ODeletionPrefix.splicesNoEmptyEnd_of_isCompletedOriginalLayerRefinement`).
Twins, in the namespace `Proposition97Qualified.NoOBorn`, of the SOME
certified/final producers, the NONE replacement Output and producer, and
`actual_selected_all_layer_half_output_uniform_of_source_clauses`, with the
same proofs and the trace conjunct `∀ β, (output.word.trace β).SplicesNoEmptyEnd`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified.NoOBorn

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

section Some

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open scoped BigOperators

private theorem certificate_of_paid_native_result_traces
    {parameters : MoleculeData.Definition320Parameters} {M N : LabeledMolecule}
    {gain : InitialGainSet M.data} {d : ℕ} {K : LayerSelectionConstants}
    {cTwo cThree cFour cEight : ℝ} {constants : CombinationConstants}
    {facts : q97ActualSomeFinalCellSource parameters M N gain d K cTwo cThree cFour cEight
      (q97ActualSomeBranchwiseCaseConstants constants)}
    {family : Family} {D : M.data.incidence.SplittingData d}
    {input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) family d D.eps} {k : ℕ}
    {TW TE : N.data.incidence.proposition1217Tally}
    (result : q97ActualSomeFinalCellResult facts D input k TW TE)
    (paid : (Fintype.card (Leaf (q97ActualSomeNativeEWord input D
      (q97ActualSomeBranchwiseCaseConstants constants) N.data facts.trace result.word)) : ℝ) ≤
      (68719476736 : ℝ) ^ M.data.incidence.atomCount *
        |Real.log D.eps| ^ (constants.cStar * ((⟨M, gain⟩ : InitialGainMolecule).definition71Rho : ℝ)))
    (traceNo : facts.trace.SplicesNoEmptyEnd) :
    ∃ certificate : CertifiedOutput (q97ActualSomeBranchwiseCaseConstants constants).toConstants input,
      ∀ β, (certificate.output.word.trace β).SplicesNoEmptyEnd := by
  let word := q97ActualSomeNativeEWord input D
    (q97ActualSomeBranchwiseCaseConstants constants) N.data facts.trace result.word
  have leaves := result.native_e_installed
  let output : Output (q97ActualSomeBranchwiseCaseConstants constants).toConstants input :=
    { word := word
      legal := fun leaf => (leaves leaf).1
      leafCount := paid.trans (q97_actual_some_branchwise_case_constants_fee
        constants (⟨M, gain⟩ : InitialGainMolecule) D.eps)
      classified := fun leaf => (leaves leaf).2.2.1
      paidOnce := fun leaf => (leaves leaf).2.1
      estimate := fun leaf => (leaves leaf).2.2.2.1 }
  have sources := result.native_e_sources
  exact ⟨{ output := output
           thirtyThreeBSource := fun leaf => Classical.choice (sources leaf) }, fun _ => traceNo⟩

/-- The selected numerical packet and real E/sparse exponents fix epsilon
before any source datum. Source/half facts contain no wanted Output field.
Each input calls the actual final selector once, keeps both preselected
fallback tallies, and installs the real E classifier on that SAME Word. -/
theorem q97_actual_some_final_certified_output_uniform_of_source_clauses
    (d L Gamma : ℕ) (dimension : 2 ≤ d)
    (K : LayerSelectionConstants) (sixTwo : 2 ≤ K.cSix)
    (cTwo cThree cFour cEight : ℝ) (constants : CombinationConstants) :
    let next := q97ActualSomeBranchwiseCaseConstants constants
    let B : ℕ := ((10 * d) ^ 2) ^ (L - 1) * (1 + 20 * d)
    2 * ((B : ℝ) + 1) / next.cTwelve + (7 * (B : ℝ) + 1) / 160 ≤ next.cStar →
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
      ∀ (parameters : Proposition325Parameters)
        (_compatible : parameters.DimensionCompatible d)
        (_sameL : parameters.L = L) (_sameGamma : parameters.Gamma = Gamma)
        (_small : parameters.epsilon < epsilon0)
        (ell : PositiveCumulantLayerIndex parameters.L) (M N : LabeledMolecule)
        (gain : InitialGainSet M.data)
        (_highest : M.data.layers.bounds.ellHi = (parameters.fParameters ell).ell)
        (_carrier : ∀ layer : AtomLayer M.data.layers.bounds,
          ExactLayerCarrierBounded M.data M.wellFormed layer
            ((parameters.fParameters ell).particleCap layer.1)
            ((parameters.fParameters ell).clusterCap layer.1)
            (parameters.fParameters ell).recollisionCap)
        (_facts : q97ActualSomeFinalCellSource (parameters.fParameters ell)
          M N gain d K cTwo cThree cFour cEight next),
        ∃ TW TE : N.data.incidence.proposition1217Tally,
          TW.start = Finset.univ ∧ TE.start = Finset.univ ∧
          ∀ (family : Family) (D : M.data.incidence.SplittingData d)
            (_originalEpsilon : D.eps = parameters.epsilon)
            (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) family d D.eps),
            ∃ certificate : CertifiedOutput next.toConstants input,
              ∀ β, (certificate.output.word.trace β).SplicesNoEmptyEnd := by
  intro next B exponent
  have feePacket := q97_actual_some_branchwise_case_sum_uniform_cost_of_source_clauses
    d L Gamma dimension K sixTwo next
  dsimp only at feePacket
  obtain ⟨epsilon0, positive, atMostOne, fee⟩ := feePacket exponent
  refine ⟨epsilon0, positive, atMostOne, ?_⟩
  intro parameters compatible sameL sameGamma small ell M N gain highest carrier facts
  obtain ⟨TW, TE, weakWhole, emptyWhole, selected⟩ :=
    q97_actual_some_final_cell_word_of_source_clauses facts
  refine ⟨TW, TE, weakWhole, emptyWhole, ?_⟩
  intro family D originalEpsilon input
  obtain ⟨result⟩ := selected D input
  let source : InitialGainMolecule := ⟨M, gain⟩
  let actualInput : QualifiedSourceInput source family d parameters.epsilon := originalEpsilon ▸ input
  let A := facts.R.atomsThinIcc facts.lowerLayer facts.sel.zetaU
  let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N facts.trace A
    (q97ActualFreeSparseSourceData M.data D)
  let oldWord := actualNonweakProfileAssembledWord gain input.full facts.trace splitting
    result.coarse.measurable result.coarse.phases
  let E := q97PrimitivePortWitnessTree N.data (q1218_actual_prefix_splittingData facts.trace D)
    (q97PrimitivePortWitnessRhoThreshold source next)
  let phases : E.Branch → Fin splitting.numCases → CutStaged d (.leaf N.data N.wellFormed) :=
    fun _e => result.coarse.phases
  let programs : ∀ e : E.Branch, ∀ code : Fin splitting.numCases,
      (CutStaged.normalize (phases e code)).Branch → OperationTree N.data.incidence
        (Definition73RealAssociatedVariables d N.data.incidence) :=
    fun _e code branch => q97ActualSomeMixedLeafProgram input oldWord D result.weak result.replacements
      (actualNonweakProfileAssembledLeaf gain input.full facts.trace splitting
        result.coarse.measurable result.coarse.phases code branch)
  have actors := result.native_e_actors
  have paid := fee parameters compatible sameL sameGamma small ell family source
    facts.sourceLowest highest facts.sourceLifespans carrier facts.sourceClauseB facts.sourceForests
    actualInput D originalEpsilon N facts.trace facts.R facts.sel facts.lower A phases programs actors
  have card := result.native_e_card
  have total : (Fintype.card (Leaf (q97ActualSomeNativeEWord input D next N.data
        facts.trace result.word)) : ℝ) ≤
      (68719476736 : ℝ) ^ M.data.incidence.atomCount *
        |Real.log D.eps| ^ (constants.cStar * (source.definition71Rho : ℝ)) := by
    rw [card]
    simp only [Nat.cast_sum]
    rw [← originalEpsilon] at paid
    exact paid
  exact certificate_of_paid_native_result_traces result total
    (ODeletionPrefix.splicesNoEmptyEnd_of_isCompletedOriginalLayerRefinement _ _ _ facts.completed)

/-- Project the literal Output from the same certified native result. The
final selector and native E word are executed only by the stronger producer. -/
theorem q97_actual_some_final_output_uniform_of_source_clauses
    (d L Gamma : ℕ) (dimension : 2 ≤ d)
    (K : LayerSelectionConstants) (sixTwo : 2 ≤ K.cSix)
    (cTwo cThree cFour cEight : ℝ) (constants : CombinationConstants) :
    let next := q97ActualSomeBranchwiseCaseConstants constants
    let B : ℕ := ((10 * d) ^ 2) ^ (L - 1) * (1 + 20 * d)
    2 * ((B : ℝ) + 1) / next.cTwelve + (7 * (B : ℝ) + 1) / 160 ≤ next.cStar →
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
      ∀ (parameters : Proposition325Parameters)
        (_compatible : parameters.DimensionCompatible d)
        (_sameL : parameters.L = L) (_sameGamma : parameters.Gamma = Gamma)
        (_small : parameters.epsilon < epsilon0)
        (ell : PositiveCumulantLayerIndex parameters.L) (M N : LabeledMolecule)
        (gain : InitialGainSet M.data)
        (_highest : M.data.layers.bounds.ellHi = (parameters.fParameters ell).ell)
        (_carrier : ∀ layer : AtomLayer M.data.layers.bounds,
          ExactLayerCarrierBounded M.data M.wellFormed layer
            ((parameters.fParameters ell).particleCap layer.1)
            ((parameters.fParameters ell).clusterCap layer.1)
            (parameters.fParameters ell).recollisionCap)
        (_facts : q97ActualSomeFinalCellSource (parameters.fParameters ell)
          M N gain d K cTwo cThree cFour cEight next),
        ∃ TW TE : N.data.incidence.proposition1217Tally,
          TW.start = Finset.univ ∧ TE.start = Finset.univ ∧
          ∀ (family : Family) (D : M.data.incidence.SplittingData d)
            (_originalEpsilon : D.eps = parameters.epsilon)
            (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) family d D.eps),
            ∃ output : Output next.toConstants input,
              Boltzmann.Molecule.MixedFixedRootComposition.Blocks.LowerNoWeakExport output ∧
                ∀ β, (output.word.trace β).SplicesNoEmptyEnd := by
  intro next B exponent
  have certified := q97_actual_some_final_certified_output_uniform_of_source_clauses
    d L Gamma dimension K sixTwo cTwo cThree cFour cEight constants
  dsimp only at certified
  obtain ⟨epsilon0, positive, atMostOne, producer⟩ := certified exponent
  refine ⟨epsilon0, positive, atMostOne, ?_⟩
  intro parameters compatible sameL sameGamma small ell M N gain highest carrier facts
  obtain ⟨TW, TE, weakWhole, emptyWhole, outputs⟩ := producer parameters compatible
    sameL sameGamma small ell M N gain highest carrier facts
  refine ⟨TW, TE, weakWhole, emptyWhole, ?_⟩
  intro family D originalEpsilon input
  obtain ⟨certificate, traces⟩ := outputs family D originalEpsilon input
  exact ⟨certificate.output, q97_lowerNoWeakExport_of_certifiedC12Output certificate, traces⟩

end Some

section None

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open scoped BigOperators

/-- Assemble/count the actual supplied replacement phases. The numerical fee
proofs come from the original E and sparse fee producers on these SAME objects. -/
private theorem output_of_selected_none_replacement_traces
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
      input originalD)
    (traceNo : trace.SplicesNoEmptyEnd) :
    ∀ _absent : lower.zetaD = none,
      ∃ output : Output constants.toConstants input,
        (∀ leaf : Leaf output.word, ∀ X ∈ outputMolecule output.word leaf, ¬ X.IsThirtyThreeB) ∧
        Boltzmann.Molecule.MixedFixedRootComposition.Blocks.LowerNoWeakExport output ∧
          ∀ β, (output.word.trace β).SplicesNoEmptyEnd := by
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
            estimate := fun leaf => (leaves leaf).2.2.2.1 }, ?_, ?_, ?_⟩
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
  · exact fun _ => traceNo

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
            Boltzmann.Molecule.MixedFixedRootComposition.Blocks.LowerNoWeakExport output ∧
              ∀ β, (output.word.trace β).SplicesNoEmptyEnd := by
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
  exact output_of_selected_none_replacement_traces d K constants B parameters source input originalD
    packet.N packet.trace packet.R packet.upper packet.lower caseBase numeric.casePayment logOne original
    (fun T => sparsePaid parameters compatible sameL sameGamma sparseSmall ell source
      clauses.lowest clauses.highest clauses.lifespans clauses.carrier clauses.clauseB clauses.forests
      packet.N packet.trace packet.R packet.upper packet.lower originalD originalEpsilon T) replacement
    (ODeletionPrefix.splicesNoEmptyEnd_of_isCompletedOriginalLayerRefinement _ _ _ packet.completed)

private theorem selected_output_at_source_epsilon_traces
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {constants : Constants}
    {epsilon originalEpsilon : ℝ} (read : epsilon = originalEpsilon)
    (input : QualifiedSourceInput source family d originalEpsilon)
    (produced : ∃ output : Output constants (read.symm ▸ input),
      Boltzmann.Molecule.MixedFixedRootComposition.Blocks.LowerNoWeakExport output ∧
        ∀ β, (output.word.trace β).SplicesNoEmptyEnd) :
    ∃ output : Output constants input,
      Boltzmann.Molecule.MixedFixedRootComposition.Blocks.LowerNoWeakExport output ∧
        ∀ β, (output.word.trace β).SplicesNoEmptyEnd := by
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
              Boltzmann.Molecule.MixedFixedRootComposition.Blocks.LowerNoWeakExport output ∧
                ∀ β, (output.word.trace β).SplicesNoEmptyEnd := by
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
      obtain ⟨output, _noThirtyThreeB, lowerNoWeak, traces⟩ := noneProducer parameters compatible sameL sameGamma
        (small.trans_le (min_le_left _ _)) ell family source clauses rootSmall recSmall input D
        originalEpsilon packet selected
      exact ⟨q97ActualSomeCommonBaseOutput constants output,
        q97_actual_some_common_base_output_lower_no_weak constants output lowerNoWeak, traces⟩
  | some lowerLayer =>
      let facts := packet.toq97ActualSomeAllLayerHalfPacket.final_source_of_selected constants numeric
        sameL sameGamma ell clauses rootSmall gainSmall lowerLayer selected
      obtain ⟨_TW, _TE, _weakWhole, _emptyWhole, outputs⟩ := someProducer parameters compatible sameL sameGamma
        (small.trans_le (min_le_right _ _)) ell source.molecule packet.N source.gain clauses.highest
        clauses.carrier facts
      intro D originalEpsilon
      let actualInput : QualifiedSourceInput source family d D.eps := originalEpsilon.symm ▸ input
      exact selected_output_at_source_epsilon_traces originalEpsilon input
        (outputs family D originalEpsilon actualInput)

end None

end

end Boltzmann.HardSphere.Proposition97Qualified.NoOBorn
