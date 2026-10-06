module

public import Boltzmann.Estimates.Prop97ActualSomeNativeECellWord
public import Boltzmann.Estimates.Prop97C12CertifiedLowerNoWeakTransport
public import Boltzmann.Estimates.Prop97ActualSomeBranchwiseCaseConstants
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBLowerNoWeakExport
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
# Actual SOME Output with the common counting base

The selected source packet supplies the same actual prefix, half and
numeric constants. Before epsilon, the counting base includes 2^36 and
the real E/sparse fee fixes its threshold. One final cell selection and
its real native E classifier then produce the six Output fields and the
literal lower no-weak export. No final estimate or cardinal is an input.
The same-word base transport also lets the green NONE Output use this
common constant packet without executing its Word again.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Update only the counting base of an already produced Output. The
Word, classification, once-gain allocation and true estimate are retained. -/
def q97ActualSomeCommonBaseOutput
    (constants : CombinationConstants)
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    {input : QualifiedSourceInput source family d epsilon}
    (output : Output constants.toConstants input) :
    Output (q97ActualSomeBranchwiseCaseConstants constants).toConstants input where
  word := output.word
  legal := output.legal
  classified := output.classified
  paidOnce := output.paidOnce
  estimate leaf := (q97_actual_some_branchwise_case_constants_nine
    constants input output.word leaf).mpr (output.estimate leaf)
  leafCount := output.leafCount.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (zero_le_one.trans constants.caseBase_one)
      (q97_actual_some_branchwise_case_constants_readback constants).1
      source.molecule.data.incidence.atomCount)
    (Real.rpow_nonneg (abs_nonneg _) _))

/-- The literal lower export uses the SAME Word after the counting-base
update. This applies directly to the already green NONE Output. -/
theorem q97_actual_some_common_base_output_lower_no_weak
    (constants : CombinationConstants)
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    {input : QualifiedSourceInput source family d epsilon}
    (output : Output constants.toConstants input)
    (lower : Boltzmann.Molecule.MixedFixedRootComposition.Blocks.LowerNoWeakExport output) :
    Boltzmann.Molecule.MixedFixedRootComposition.Blocks.LowerNoWeakExport
      (q97ActualSomeCommonBaseOutput constants output) := lower

private theorem certificate_of_paid_native_result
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
        |Real.log D.eps| ^ (constants.cStar * ((⟨M, gain⟩ : InitialGainMolecule).definition71Rho : ℝ))) :
    Nonempty (CertifiedOutput (q97ActualSomeBranchwiseCaseConstants constants).toConstants input) := by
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
           thirtyThreeBSource := fun leaf => Classical.choice (sources leaf) }⟩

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
            Nonempty (CertifiedOutput next.toConstants input) := by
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
  exact certificate_of_paid_native_result result total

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
              Boltzmann.Molecule.MixedFixedRootComposition.Blocks.LowerNoWeakExport output := by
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
  obtain ⟨certificate⟩ := outputs family D originalEpsilon input
  exact ⟨certificate.output, q97_lowerNoWeakExport_of_certifiedC12Output certificate⟩

end
end Boltzmann.HardSphere.Proposition97Qualified
