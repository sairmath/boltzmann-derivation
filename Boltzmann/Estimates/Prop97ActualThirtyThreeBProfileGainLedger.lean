module

public import Boltzmann.Estimates.Prop97ActualThirtyThreeBProfileBadLedger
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
Read the structural 33A credit into the SAME actual produced word once.
The resulting weighted gain keeps the exact final native bad charge,
upper-region Four cost, original EMPTY/root cost and actual surgery debt.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open Proposition97Qualified
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem structural_pair_count_le_initial_charge
    {data : MoleculeData} {d : ℕ}
    (path : data.incidence.LinePathWellFormed)
    (acyclic : data.incidence.ParentAcyclic) (regular : data.incidence.IsRegular)
    (gain : InitialGainSet data) (T : data.incidence.proposition1217Tally)
    (ctx : GoodnessContext d data.incidence) :
    T.toproposition1217Run.thirtyThreeACount ≤
      (q1217ActualRefinementChargedPositions gain ctx
        ⟨q1217TallyComponents T, ctx.restriction⟩).card := by
  let rawCharged := T.steps.toFinset.filter fun sa =>
    data.incidence.PieceIsThirtyThreeA sa.1 sa.2
  let indices := q1217ActualRefinementChargedPositions gain ctx
    ⟨q1217TallyComponents T, ctx.restriction⟩
  have hasIndex (step : rawCharged) :
      ∃ j : ℕ, j < T.steps.length ∧ T.steps[j]? = some step.val := by
    have member : step.val ∈ T.steps :=
      List.mem_toFinset.mp (Finset.mem_filter.mp step.property).1
    obtain ⟨j, bound, value⟩ := List.mem_iff_getElem.mp member
    exact ⟨j, bound, by rw [List.getElem?_eq_getElem bound, value]⟩
  choose position positionBound positionAt using hasIndex
  have inIndices (step : rawCharged) : position step ∈ indices := by
    dsimp only [indices, q1217ActualRefinementChargedPositions]
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr ?_, ?_⟩
    · simpa only [q1217TallyComponents, List.length_map] using positionBound step
    · let sa := step.val
      refine ⟨(CutComponent.remainderOf data.incidence sa.1).piece sa.2, ?_, ?_⟩
      · rw [q1217TallyComponents, List.getElem?_map, positionAt step]
        rfl
      · exact Or.inr
          ((CutComponent.piece_remainderOf_isThirtyThreeA_iff
            data.incidence path acyclic regular sa.1 sa.2).mpr
              (Finset.mem_filter.mp step.property).2)
  let embedding : rawCharged → indices := fun step => ⟨position step, inIndices step⟩
  have injective : Function.Injective embedding := by
    intro first second same
    have samePosition : position first = position second := congrArg Subtype.val same
    have firstAt := positionAt first
    rw [samePosition] at firstAt
    exact Subtype.ext (Option.some.inj (firstAt.symm.trans (positionAt second)))
  have bound := Fintype.card_le_of_injective embedding injective
  have finiteBound : rawCharged.card ≤ indices.card := by
    simpa only [Fintype.card_coe] using bound
  have rawCard : rawCharged.card = T.toproposition1217Run.thirtyThreeACount := by
    change rawCharged.card = T.steps.countP (fun sa => decide
      (data.incidence.PieceIsThirtyThreeA sa.1 sa.2))
    have same : rawCharged = (T.steps.filter (fun sa => decide
        (data.incidence.PieceIsThirtyThreeA sa.1 sa.2))).toFinset := by
      ext sa
      simp only [rawCharged, Finset.mem_filter, List.mem_toFinset, List.mem_filter,
        decide_eq_true_eq]
    rw [same, List.toFinset_card_of_nodup
      (T.toproposition1217Run.steps_nodup.filter (fun sa => decide
        (data.incidence.PieceIsThirtyThreeA sa.1 sa.2))),
      ← List.countP_eq_length_filter]
  rw [rawCard] at finiteBound
  exact finiteBound

/-- SAME native branch and full scalar gain transfer, with all genuine debts. -/
def q97ActualNonweakProfileGainLedgerAtPhase (M N : LabeledMolecule)
    (gain : InitialGainSet M.data) (trace : ODeletionPrefix M.data N.data)
    (thinR : N.data.layers.Refinement) (upper : ThinLayer N.data.layers.bounds)
    (A : Finset N.data.incidence.Atom) (full : N.data.IsFull)
    {d : ℕ} (D : M.data.incidence.SplittingData d)
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) .error d D.eps)
    (partMeasurable : ∀ code : Fin
      (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A D).numCases,
      MeasurableSet {state | (q1217InitialGainBoundedErrorNonweakProfileSplitting
        M N trace A D).Part code state})
    (phases : Fin (q1217InitialGainBoundedErrorNonweakProfileSplitting
      M N trace A D).numCases → CutStaged d (.leaf N.data N.wellFormed))
    (code : Fin (q1217InitialGainBoundedErrorNonweakProfileSplitting
      M N trace A D).numCases) (L : ℕ) : Prop :=
  let F := q97ActualNonweakProfileNative N A
  let prefixD := q1218_actual_prefix_splittingData trace D
  let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A D
  let word := actualNonweakProfileAssembledWord gain input.full trace splitting partMeasurable phases
  let nativeGain := q1217ActualOutputGain N.data N.wellFormed A (q1218ActualInitialGain trace gain) true
  let support := q97ActualNonweakProfileSupport N A prefixD input.tau code
  let ctx : GoodnessContext d F.incidence := ⟨D.eps, support, F.links, F.layers⟩
  let initial : OperationTree.State F.incidence (Definition94Variables d F.incidence) :=
    ⟨CutMolecule.optional (CutComponent.remainderOf F.incidence Finset.univ), support⟩
  ∀ T : F.incidence.proposition1217Tally, T.fortyFourCount = 0 →
    ∀ packet : q97ActualNonweakProfileExecutionPacket N full thinR upper A prefixD input.tau
        code nativeGain T (phases code) L,
      ∀ branch : (CutStaged.normalize (phases code)).Branch,
        let leaf := actualNonweakProfileAssembledLeaf gain input.full trace splitting
          partMeasurable phases code branch
        ∃ native : (q97ActualNonweakProfileProgram N A T packet.refiner).Branch,
          let output := native.run initial
          native.Legal initial ∧
          Branch.cells branch =
            (q1217ActualOutputState N.data N.wellFormed A true d ∘
              definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full) ⁻¹'
                Branch.cells native ∧
          let J := (q1217FinalBadIndices F nativeGain
            ({ ctx with restriction := output.restriction } : GoodnessContext d F.incidence)
            output.molecule).card
          let debt := N.data.incidence.bondComponentNumber (thinR.atomsThinIoi upper) +
            M.data.layers.rootLineNumber + trace.stepCount
          T.toproposition1217Run.thirtyThreeACount ≤ goodComponentCount input word leaf + J ∧
          proposition1217Gain d T.toproposition1217Run.thirtyThreeACount T.fourCount ≤
            proposition1217Gain d (goodComponentCount input word leaf)
                (GoodnessContext.badCount (outputMolecule word leaf)) +
              upsilon d / 2 * (J : ℝ) + (d : ℝ) * (debt : ℝ)

private theorem gain_ledger_of_same_packet
    (M N : LabeledMolecule)
    (gain : InitialGainSet M.data)
    (trace : ODeletionPrefix M.data N.data)
    (thinR : N.data.layers.Refinement) (upper : ThinLayer N.data.layers.bounds)
    (A : Finset N.data.incidence.Atom) (full : N.data.IsFull)
    {d : ℕ} (D : M.data.incidence.SplittingData d)
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) .error d D.eps)
    (partMeasurable : ∀ code : Fin
      (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A D).numCases,
      MeasurableSet {state | (q1217InitialGainBoundedErrorNonweakProfileSplitting
        M N trace A D).Part code state})
    (phases : Fin (q1217InitialGainBoundedErrorNonweakProfileSplitting
      M N trace A D).numCases → CutStaged d (.leaf N.data N.wellFormed))
    (code : Fin (q1217InitialGainBoundedErrorNonweakProfileSplitting
      M N trace A D).numCases) (L : ℕ)
    (good : q97ActualNonweakProfileGoodLedgerAtPhase M N gain trace thinR upper A full D input
      partMeasurable phases code L)
    (bad : q97ActualNonweakProfileBadLedgerAtPhase M N gain trace thinR upper A full D input
      partMeasurable phases code L) :
    q97ActualNonweakProfileGainLedgerAtPhase M N gain trace thinR upper A full D input
      partMeasurable phases code L := by
  let F := q97ActualNonweakProfileNative N A
  let prefixD := q1218_actual_prefix_splittingData trace D
  let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A D
  let word := actualNonweakProfileAssembledWord gain input.full trace splitting partMeasurable phases
  let nativeGain := q1217ActualOutputGain N.data N.wellFormed A (q1218ActualInitialGain trace gain) true
  let support := q97ActualNonweakProfileSupport N A prefixD input.tau code
  let ctx : GoodnessContext d F.incidence := ⟨D.eps, support, F.links, F.layers⟩
  let initial : OperationTree.State F.incidence (Definition94Variables d F.incidence) :=
    ⟨CutMolecule.optional (CutComponent.remainderOf F.incidence Finset.univ), support⟩
  intro T no44 packet branch leaf
  obtain ⟨native, nativeLegal, cells, _positions, _goodCount, chargeBound⟩ :=
    good T no44 packet branch
  let output := native.run initial
  let J := (q1217FinalBadIndices F nativeGain
    ({ ctx with restriction := output.restriction } : GoodnessContext d F.incidence)
    output.molecule).card
  let debt := N.data.incidence.bondComponentNumber (thinR.atomsThinIoi upper) +
    M.data.layers.rootLineNumber + trace.stepCount
  have structural : T.toproposition1217Run.thirtyThreeACount ≤
      goodComponentCount input word leaf + J :=
    (structural_pair_count_le_initial_charge
      (generalCutOutputData_wellFormed N.data N.wellFormed A true).linePathWellFormed
      (generalCutOutputData_wellFormed N.data N.wellFormed A true).parentAcyclic
      (generalCutOutputData_isRegular N.data N.wellFormed A
        (N.data.incidence.isRegular_of_isFull full) true) nativeGain T ctx).trans chargeBound
  have badBound : GoodnessContext.badCount (outputMolecule word leaf) ≤ T.fourCount + debt := by
    have bound := (bad T packet branch).2
    change GoodnessContext.badCount (outputMolecule word leaf) ≤
      T.fourCount + N.data.incidence.bondComponentNumber (thinR.atomsThinIoi upper) +
        M.data.layers.rootLineNumber + trace.stepCount at bound
    simpa only [debt, Nat.add_assoc] using bound
  have chargedReal : (T.toproposition1217Run.thirtyThreeACount : ℝ) ≤
      (goodComponentCount input word leaf : ℝ) + J := by exact_mod_cast structural
  have badReal : (GoodnessContext.badCount (outputMolecule word leaf) : ℝ) ≤
      (T.fourCount : ℝ) + debt := by exact_mod_cast badBound
  have weightedCharge := mul_le_mul_of_nonneg_left chargedReal
    (show 0 ≤ upsilon d / 2 from div_nonneg (upsilon_pos d).le (by norm_num))
  have weightedBad := mul_le_mul_of_nonneg_left badReal (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  refine ⟨native, nativeLegal, cells, structural, ?_⟩
  dsimp only [proposition1217Gain]
  linarith

/-- Consume the same all-code execution once, retaining its actual corrected
good and bad ledgers and the structural gain they pay. -/
theorem q97_actual_thirtyThreeB_profile_terminal_gain_ledger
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
    (full : N.data.IsFull) (reduction : q1213OriginalReduction M K)
    (seven : 2 ≤ K.cSeven)
    (numericConstants : b1213ConstantRelations K (q1213BoundaryIndex sel.boundary + 1)
      sel.thinIndex lower.exponent parameters.recollisionCap)
    (thinConstants : C1215Constants N.data.layers.bounds parameters.recollisionCap K)
    (lowerLayer : ThinLayer N.data.layers.bounds) (selected : lower.zetaD = some lowerLayer)
    (d : ℕ) (originalD : M.data.incidence.SplittingData d)
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) .error d originalD.eps)
    (cTwo cThree cFour : ℝ)
    (threePower : cThree = cTwo ^ (100 : ℕ))
    (fourPower : cFour = cThree ^ (100 : ℕ))
    (fivePower : K.cFive = cFour ^ (100 : ℕ))
    (large : max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ (3 : ℕ) / 512)))
      (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
        (upsilon d / 2 * (upsilon d ^ (2 : ℕ) / 10000000))))
        (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo) :
    let presentations := input.presentations
    let Y := proposition1213Y R N.wellFormed.bondOrientation (q1213BoundaryLines N sel.boundary)
      sel.lineSet (some lowerLayer) sel.zetaU
    let originalV := N.data.incidence.definition1214LayerV N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    let G := N.data.incidence.definition1214LayerG N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    let A := R.atomsThinIcc lowerLayer sel.zetaU
    let band := generalCutOutputData N.data N.wellFormed A true
    let bandWf := generalCutOutputData_wellFormed N.data N.wellFormed A true
    let bandReader : Definition73AllEdgeRealAssociatedVariables d M.data.incidence →
        Definition73AllEdgeRealAssociatedVariables d band.incidence :=
      fun state => q1217ActualOutputState N.data N.wellFormed A true d (trace.stateTransport state)
    let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A originalD
    let qualified : Set (Definition73AllEdgeRealAssociatedVariables d M.data.incidence) :=
      {state | (∀ atom : M.data.incidence.Atom,
          state ∈ (presentations atom).definition73RegularContactStateSet originalD.eps) ∧
        ¬ ((G : ℝ) ≤ cThree⁻¹ * (lower.rhoThird : ℝ) ∧
          cTwo⁻¹ * (lower.rhoThird : ℝ) ≤
            (N.data.incidence.definition1216WeakDegeneracyCount
              (q1218_actual_prefix_splittingData trace (q1217PhysicalStateData originalD state))
              originalV : ℝ))}
    Measurable splitting.subCase ∧
      splitting.numCases = (32 : ℕ) ^ band.incidence.atomCount ∧
      splitting.numCases ≤ (32 : ℕ) ^ M.data.incidence.atomCount ∧
      (∀ code : Fin splitting.numCases,
        MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence |
          splitting.Part code state}) ∧
      (∀ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
        state ∈ qualified → ∃! code : Fin splitting.numCases,
          state ∈ qualified ∧ splitting.Part code state) ∧
      (∀ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
        state ∈ qualified → ∀ atom : band.incidence.Atom,
          bandReader state ∈
            (bandWf.definition73AtomBranchPresentationFamily atom).definition73RegularContactStateSet
              originalD.eps) ∧
      ∃ partMeasurable : ∀ code : Fin splitting.numCases,
          MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence |
            splitting.Part code state},
      ∃ phases : Fin splitting.numCases → CutStaged d (.leaf N.data N.wellFormed),
        (∀ code : Fin splitting.numCases,
          (qualified ∩ {state | splitting.Part code state} = ∅ ∧ phases code = .leaf) ∨
          q97ActualNonweakProfileProducedAtPhase M N gain trace R sel lower full lowerLayer
            originalD input cTwo cThree cFour code (phases code)) ∧
        let word := actualNonweakProfileAssembledWord gain input.full trace splitting
          partMeasurable phases
        Fintype.card (Leaf word) ≤ 256 ^ M.data.incidence.atomCount ∧
        (∀ leaf : Leaf word, leaf.2.Legal (initialState (word.target leaf.1))) ∧
        (∀ leaf : Leaf word, GainPaidOnce (epsilon := originalD.eps) word leaf) ∧
        (∀ code : Fin splitting.numCases,
          qualified ∩ {state | splitting.Part code state} = ∅ →
          ∀ branch : (CutStaged.normalize (phases code)).Branch,
            (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full) ⁻¹' qualified ∩
              originalCell input word
                (actualNonweakProfileAssembledLeaf gain input.full trace splitting
                  partMeasurable phases code branch) = ∅) ∧
        ∀ code : Fin splitting.numCases,
          (qualified ∩ {state | splitting.Part code state} = ∅ ∧ phases code = .leaf ∧
            ∀ branch : (CutStaged.normalize (phases code)).Branch,
              outputMolecule word (actualNonweakProfileAssembledLeaf gain input.full trace splitting
                partMeasurable phases code branch) =
                CutMolecule.optional (CutComponent.remainderOf N.data.incidence Finset.univ) ∧
              ∀ state ∈ input.support ∩ originalCell input word
                  (actualNonweakProfileAssembledLeaf gain input.full trace splitting
                    partMeasurable phases code branch),
                q97ActualProfileWeakDominance (parameters := parameters) trace R sel lower lowerLayer
                  originalD cTwo cThree
                  (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full state)) ∨
          (q97ActualNonweakProfileProducedAtPhase M N gain trace R sel lower full lowerLayer
            originalD input cTwo cThree cFour code (phases code) ∧
            (∀ branch : (CutStaged.normalize (phases code)).Branch,
              Classified input word (actualNonweakProfileAssembledLeaf gain input.full trace splitting
                partMeasurable phases code branch)) ∧
            q97ActualNonweakProfileGoodLedgerAtPhase M N gain trace R sel.zetaU A full originalD
              input partMeasurable phases code parameters.L ∧
            q97ActualNonweakProfileBadLedgerAtPhase M N gain trace R sel.zetaU A full originalD
              input partMeasurable phases code parameters.L ∧
            q97ActualNonweakProfileGainLedgerAtPhase M N gain trace R sel.zetaU A full originalD
              input partMeasurable phases code parameters.L) := by
  intro _presentations _Y _originalV _G A _band _bandWf _bandReader splitting _qualified
  obtain ⟨splittingMeasurable, splittingCost, totalCost, originalParts, coverage, bandContact,
    partMeasurable, phases, chosen, caseBound, legal, paid, emptyRead, dispatch⟩ :=
    q97_actual_thirtyThreeB_profile_terminal_ledger M N gain member one trace budget R empty cap
      ordered forests zero positive sel lower sameCutoff regular noTwo full reduction seven
      numericConstants thinConstants lowerLayer selected d originalD input cTwo cThree cFour
      threePower fourPower fivePower large
  refine ⟨splittingMeasurable, splittingCost, totalCost, originalParts, coverage, bandContact,
    partMeasurable, phases, chosen, ?_⟩
  intro word
  refine ⟨caseBound, legal, paid, emptyRead, ?_⟩
  intro code
  rcases dispatch code with fallback | ⟨produced, classified, good, bad⟩
  · exact Or.inl fallback
  · exact Or.inr ⟨produced, classified, good, bad,
      gain_ledger_of_same_packet M N gain trace R sel.zetaU A full originalD input
        partMeasurable phases code parameters.L good bad⟩
/-- Raw 33A entries in the supplied actual tally are initial charges at the
same native list indices, independently of the physical restriction. -/
theorem q97_actual_structural_thirtyThreeA_count_le_initial_charge
    {data : MoleculeData} {d : ℕ}
    (path : data.incidence.LinePathWellFormed)
    (acyclic : data.incidence.ParentAcyclic) (regular : data.incidence.IsRegular)
    (gain : InitialGainSet data) (T : data.incidence.proposition1217Tally)
    (ctx : GoodnessContext d data.incidence) :
    T.toproposition1217Run.thirtyThreeACount ≤
      (q1217ActualRefinementChargedPositions gain ctx
        ⟨q1217TallyComponents T, ctx.restriction⟩).card := by
  exact structural_pair_count_le_initial_charge path acyclic regular gain T ctx


end
end Boltzmann.HardSphere
