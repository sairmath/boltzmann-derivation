module

public import Boltzmann.Estimates.Prop97ActualHalfSomeWeakCellGain
public import Boltzmann.Estimates.Prop97ActualSomeMixedLeafProgramWord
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
Install the once selected original-empty static tally in the final mixed
Word's literal Some-T cutting slot. The existing local program equality
transports the same actual source cell, prefix, inherited gain and output;
it does not choose another tally or Word/table, and does not multiply weak
witness cases onto this direct cutting slot.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open Boltzmann.Molecule.RawIncidence.OperationTree.P818 Boltzmann.Molecule.ActualProfileCutTree.P818
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

namespace Proposition97Qualified

/-- The same original-empty tally executes as the real one-case mixed
cutting program; raw B satisfies the exact lower export at the genuine
empty final context. -/
theorem q97_actual_some_empty_mixed_installed_nine_fifty_one_of_source_clauses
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
      ∀ (weak : Leaf word → Bool)
        (replacements : ∀ old : Leaf word,
          Option (word.target old.1).incidence.proposition1217Tally)
        (_wholeReplacements : ∀ old tally, replacements old = some tally → tally.start = Finset.univ)
        (leaf : Leaf (actualSomeMixedLeafProgramWord input word originalD weak replacements))
        (_sameOld : actualSomeMixedLeafProgramOldLeaf input word originalD weak replacements leaf = originalLeaf)
        (_cutting : weak originalLeaf ≠ true)
        (_replaced : replacements originalLeaf = some T),
      let next := actualSomeMixedLeafProgramWord input word originalD weak replacements
      let ctx := goodnessContext input next leaf
      ctx.restriction = ∅ ∧ leaf.2.Legal (initialState (next.target leaf.1)) ∧
        GainPaidOnce (epsilon := originalD.eps) next leaf ∧
        Classified input next leaf ∧
        badCount next leaf = T.fourCount + GoodnessContext.emptyEndCount N.data.incidence ∧
        NineFiftyOne constants.toConstants input next leaf ∧
        ∀ X ∈ outputMolecule next leaf, X.IsThirtyThreeB →
          ∀ state ∈ ctx.restriction,
            ∃ L : Finset (next.target leaf.1).incidence.Atom, X.atoms ⊆ L ∧
              ∃ D : (next.target leaf.1).incidence.SplittingData d,
                D.eps = originalD.eps ∧ (∀ edge, D.v edge = (state.1 edge).2) ∧
                  D.t = state.2 ∧
                    (next.target leaf.1).incidence.definition1216WeakDegeneracyCount D L = 0) := by
  obtain ⟨T, whole, no44, shapes, installed⟩ :=
    q97_actual_some_empty_direct_installed_nine_fifty_one_of_source_clauses
      (parameters := parameters) M N gain lowestSource clauseB sourceForests lifespans
      trace selectedLayers budget regular noTwo full R positive zeroFiber empty parent closed
      K reduction cap sel lower seven numericConstants thinConstants lowerLayer selected
      forestUpper forestLower L layerCap six cEight eightOrder eightTwo scale tenPower
      twelvePower d dimension cTwo fivePower large constants twelveBound thirteenBound gainSmall
  refine ⟨T, whole, no44, shapes, ?_⟩
  intro family originalD input splitting partMeasurable phases code branch word originalLeaf
    supportEmpty weak replacements wholeReplacements leaf sameOld cutting replaced next ctx
  have selectedProgram :
      weak (actualSomeMixedLeafProgramOldLeaf input word originalD weak replacements leaf) ≠ true := by
    rw [sameOld]
    exact cutting
  let other := actualSomeMixedLeafProgramCuttingLeaf input word originalD weak replacements leaf selectedProgram
  obtain ⟨same, _cell, context, output, legality, classification, numeric⟩ :=
    actual_some_mixed_leaf_program_cutting_readback input word originalD weak replacements leaf selectedProgram
  have sameOther : actualLeafReplacementWordOldLeaf input word replacements other = originalLeaf :=
    same.trans sameOld
  obtain ⟨blank, otherLegal, _otherPaid, _otherCard, otherClassified, otherBad, otherNine, _otherLower⟩ :=
    installed originalD input partMeasurable phases code branch supportEmpty replacements
      wholeReplacements other sameOther replaced
  have actualBlank : ctx.restriction = ∅ := by
    change (goodnessContext input next leaf).restriction = ∅
    rw [context]
    exact blank
  have actualLegal : leaf.2.Legal (initialState (next.target leaf.1)) :=
    legality.mpr otherLegal
  have actualBad : badCount next leaf = T.fourCount + GoodnessContext.emptyEndCount N.data.incidence := by
    change GoodnessContext.fourCount (outputMolecule next leaf) +
      GoodnessContext.emptyEndCount N.data.incidence = _
    rw [output]
    exact otherBad
  refine ⟨actualBlank, actualLegal, gainPaidOnce_of_legal input next leaf actualLegal,
    classification.mpr otherClassified, actualBad, (numeric constants.toConstants).mpr otherNine, ?_⟩
  intro _X _inOutput _rawB state member
  have impossible : False := by
    simp only [actualBlank, Set.mem_empty_iff_false] at member
  exact impossible.elim

end Proposition97Qualified
end
end Boltzmann.HardSphere
