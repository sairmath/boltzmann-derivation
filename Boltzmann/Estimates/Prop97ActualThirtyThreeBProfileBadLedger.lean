module

public import Boltzmann.Estimates.Prop97ActualThirtyThreeBProfileGoodLedger
public import Boltzmann.Estimates.Prop97ActualPrefixComponentEmptyBudget
public import Boltzmann.Estimates.Prop1217ActualTallyShapeContext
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
The same produced profile phase has its literal Four count and original
EMPTY/root ledger. The remaining upper-region component and actual prefix
surgery terms are retained for genuine downstream numerical absorption.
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

private def parentPiece (N : LabeledMolecule) (A : Finset N.data.incidence.Atom)
    (sa : Finset (q97ActualNonweakProfileNative N A).incidence.Atom ×
      Finset (q97ActualNonweakProfileNative N A).incidence.Atom) : N.data.incidence.CutComponent :=
  (CutComponent.remainderOf N.data.incidence
    (Finset.univ \ (A \ sa.1.map (outputAtomEmbedding N.data N.wellFormed A true)))).piece
      (sa.2.map (outputAtomEmbedding N.data N.wellFormed A true))

private theorem parent_four (N : LabeledMolecule) (full : N.data.IsFull)
    (A : Finset N.data.incidence.Atom)
    (V B : Finset (q97ActualNonweakProfileNative N A).incidence.Atom) (inside : B ⊆ V) :
    ((CutComponent.remainderOf (q97ActualNonweakProfileNative N A).incidence V).piece B).IsFour ↔
      (parentPiece N A (V, B)).IsFour := by
  let F := q97ActualNonweakProfileNative N A
  let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
  let decode := fun a : F.incidence.Atom => (atoms a).val
  let D := A \ V.image decode
  have regular := N.data.incidence.isRegular_of_isFull full
  have injective : Function.Injective decode := fun _ _ same => atoms.injective (Subtype.ext same)
  have state : (Finset.univ.filter fun a : F.incidence.Atom => decode a ∉ D) = V := by
    ext a
    have selected : decode a ∈ A := of_decide_eq_true (atoms a).property
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      selected, true_and, not_not, Finset.mem_image, injective.eq_iff, exists_eq_right]
  have comparison := (p1218_lower_actual_free_piece_shapes N.data N.wellFormed regular A D
    Finset.sdiff_subset B (by rwa [state])).1
  change F.incidence.PieceIsFour
      (Finset.univ.filter fun a => decode a ∉ D) B ↔
    N.data.incidence.PieceIsFour (Finset.univ \ D) (B.image decode) at comparison
  rw [state] at comparison
  change ((CutComponent.remainderOf F.incidence V).piece B).IsFour ↔
    ((CutComponent.remainderOf N.data.incidence
      (Finset.univ \ (A \ V.map (outputAtomEmbedding N.data N.wellFormed A true)))).piece
      (B.map (outputAtomEmbedding N.data N.wellFormed A true))).IsFour
  rw [CutComponent.piece_remainderOf_isFour_iff F.incidence
      (generalCutOutputData_wellFormed N.data N.wellFormed A true).linePathWellFormed
      (generalCutOutputData_wellFormed N.data N.wellFormed A true).parentAcyclic
      (generalCutOutputData_isRegular N.data N.wellFormed A regular true) V B,
    CutComponent.piece_remainderOf_isFour_iff N.data.incidence
      N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular
      (Finset.univ \ (A \ V.map (outputAtomEmbedding N.data N.wellFormed A true)))
      (B.map (outputAtomEmbedding N.data N.wellFormed A true))]
  simp only [Finset.map_eq_image]
  exact comparison

private theorem history_four (N : LabeledMolecule) (full : N.data.IsFull)
    (A : Finset N.data.incidence.Atom)
    (history : List (Finset (q97ActualNonweakProfileNative N A).incidence.Atom ×
      Finset (q97ActualNonweakProfileNative N A).incidence.Atom))
    (valid : ∀ sa ∈ history, sa.2 ⊆ sa.1) :
    GoodnessContext.fourCount (history.map (parentPiece N A)) =
      GoodnessContext.fourCount (history.map (fun sa =>
        (CutComponent.remainderOf (q97ActualNonweakProfileNative N A).incidence sa.1).piece sa.2)) := by
  simp only [GoodnessContext.fourCount, ← List.countP_eq_length_filter, List.countP_map]
  apply List.countP_congr
  intro sa member
  have shapes := parent_four N full A sa.1 sa.2 (valid sa member)
  simpa only [Function.comp_apply, decide_eq_true_eq] using shapes.symm

private theorem parent_history_fixed_four (N : LabeledMolecule) (full : N.data.IsFull)
    (A : Finset N.data.incidence.Atom)
    (history : List (Finset (q97ActualNonweakProfileNative N A).incidence.Atom ×
      Finset (q97ActualNonweakProfileNative N A).incidence.Atom))
    (valid : ∀ sa ∈ history, sa.2 ⊆ sa.1) (nativeCount : ℕ)
    (nativeFour : GoodnessContext.fourCount (history.map (fun sa =>
      (CutComponent.remainderOf (q97ActualNonweakProfileNative N A).incidence sa.1).piece sa.2)) =
        nativeCount)
    (fixedT : N.data.incidence.proposition1217Tally) :
    GoodnessContext.fourCount (history.map (parentPiece N A) ++ q1217TallyComponents fixedT) =
      nativeCount + fixedT.fourCount := by
  have regular := N.data.incidence.isRegular_of_isFull full
  have add : GoodnessContext.fourCount
      (history.map (parentPiece N A) ++ q1217TallyComponents fixedT) =
      GoodnessContext.fourCount (history.map (parentPiece N A)) +
        GoodnessContext.fourCount (q1217TallyComponents fixedT) := by
    unfold GoodnessContext.fourCount
    rw [List.filter_append, List.length_append]
  exact add.trans (congrArg₂ Nat.add
    ((history_four N full A history valid).trans nativeFour)
    (q1217_actual_tally_context_four_count N.wellFormed.linePathWellFormed
      N.wellFormed.parentAcyclic regular fixedT))

private theorem fixed_four_le_components (N : LabeledMolecule)
    (thinR : N.data.layers.Refinement) (upper : ThinLayer N.data.layers.bounds)
    (A : Finset N.data.incidence.Atom) (fixedT : N.data.incidence.proposition1217Tally)
    (fixedFour : fixedT.fourCount ≤ N.data.incidence.bondComponentNumber (thinR.atomsThinIoi upper) +
      (Finset.univ.filter (fun c : N.data.incidence.BondComponent Finset.univ =>
        (∀ a ∈ N.data.incidence.toyBondComponentAtoms Finset.univ c,
          N.data.incidence.degreeIn Finset.univ a = 4) ∧
        N.data.incidence.toyBondComponentAtoms Finset.univ c ⊆ Aᶜ)).card) :
    fixedT.fourCount ≤ N.data.incidence.bondComponentNumber (thinR.atomsThinIoi upper) +
      N.data.incidence.bondComponentNumber Finset.univ := by
  apply fixedFour.trans
  apply Nat.add_le_add_left
  rw [← N.data.incidence.def128_card_bondComponent, ← Finset.card_univ]
  exact Finset.card_filter_le _ _

/-- Exact same-phase Four plus the genuine original-root/EMPTY budget.
No region term or surgery debt is silently dropped. -/
def q97ActualNonweakProfileBadLedgerAtPhase (M N : LabeledMolecule)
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
  ∀ T : F.incidence.proposition1217Tally,
    ∀ packet : q97ActualNonweakProfileExecutionPacket N full thinR upper A prefixD input.tau
        code nativeGain T (phases code) L,
      ∀ branch : (CutStaged.normalize (phases code)).Branch,
        let leaf := actualNonweakProfileAssembledLeaf gain input.full trace splitting
          partMeasurable phases code branch
        GoodnessContext.fourCount (outputMolecule word leaf) = T.fourCount + packet.fixedT.fourCount ∧
        GoodnessContext.badCount (outputMolecule word leaf) ≤
          T.fourCount + N.data.incidence.bondComponentNumber (thinR.atomsThinIoi upper) +
            M.data.layers.rootLineNumber + trace.stepCount

private theorem bad_ledger_from_original_member
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFErrorRepresentativeBounded parameters)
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
      M N trace A D).numCases) (L : ℕ) :
    q97ActualNonweakProfileBadLedgerAtPhase M N gain trace thinR upper A full D input
      partMeasurable phases code L := by
  let F := q97ActualNonweakProfileNative N A
  let word := actualNonweakProfileAssembledWord gain input.full trace
    (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A D) partMeasurable phases
  intro T packet branch leaf
  obtain ⟨_legal, native, _nativeLegal, _cells, history, valid, nativeSame, parentSame⟩ :=
    packet.phaseRead branch
  obtain ⟨refined, programSame⟩ := packet.programRead native
  have nativeFour := (packet.refinerOutputs refined).2.2.2.2.2.1
  rw [← programSame] at nativeFour
  have freeFour : GoodnessContext.fourCount (history.map (fun sa =>
      (CutComponent.remainderOf F.incidence sa.1).piece sa.2)) = T.fourCount := by
    rw [← nativeSame]
    exact nativeFour
  have four : GoodnessContext.fourCount (outputMolecule word leaf) =
      T.fourCount + packet.fixedT.fourCount := by
    change GoodnessContext.fourCount (branch.run (initialState (d := d) N.data)).molecule = _
    rw [parentSame]
    exact parent_history_fixed_four N full A history
      (fun sa inHistory => (valid sa inHistory).1) T.fourCount freeFour packet.fixedT
  have fixed := fixed_four_le_components N thinR upper A packet.fixedT packet.fixedFour
  have original : M.data.incidence.bondComponentNumber Finset.univ +
      GoodnessContext.emptyEndCount M.data.incidence ≤ M.data.layers.rootLineNumber :=
    M.data.bondComponentNumber_univ_add_emptyEndCount_le_rootLineNumber M.wellFormed
      member.1.2.2.2.2.2.1 member.1.2.2.1
  have roots := (q97_actual_prefix_component_empty_growth trace).trans
    (Nat.add_le_add_right original trace.stepCount)
  refine ⟨four, ?_⟩
  unfold GoodnessContext.badCount
  change GoodnessContext.fourCount (outputMolecule word leaf) +
    GoodnessContext.emptyEndCount N.data.incidence ≤ _
  rw [four]
  omega

/-- Consume the same all-code program once and retain both corrected good/charge
and literal Four/EMPTY/root ledgers on each actual produced phase. -/
theorem q97_actual_thirtyThreeB_profile_terminal_ledger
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
              input partMeasurable phases code parameters.L) := by
  intro _presentations _Y _originalV _G A _band _bandWf _bandReader splitting _qualified
  obtain ⟨splittingMeasurable, splittingCost, totalCost, originalParts, coverage, bandContact,
    partMeasurable, phases, chosen, caseBound, legal, paid, emptyRead, dispatch⟩ :=
    q97_actual_thirtyThreeB_profile_good_ledger M N gain member one trace budget R empty cap
      ordered forests zero positive sel lower sameCutoff regular noTwo full reduction seven
      numericConstants thinConstants lowerLayer selected d originalD input cTwo cThree cFour
      threePower fourPower fivePower large
  refine ⟨splittingMeasurable, splittingCost, totalCost, originalParts, coverage, bandContact,
    partMeasurable, phases, chosen, ?_⟩
  intro word
  refine ⟨caseBound, legal, paid, emptyRead, ?_⟩
  intro code
  rcases dispatch code with fallback | ⟨produced, classified, good⟩
  · exact Or.inl fallback
  · exact Or.inr ⟨produced, classified, good, bad_ledger_from_original_member M N gain member trace R
      sel.zetaU A full originalD input partMeasurable phases code parameters.L⟩

/-- Literal count projection for the SAME supplied actual sparse-before-owner
execution; no source, physical point, tally or program is selected. -/
theorem q97_actual_native_parent_history_fixed_four (N : LabeledMolecule) (full : N.data.IsFull)
    (A : Finset N.data.incidence.Atom)
    (history : List (Finset (q97ActualNonweakProfileNative N A).incidence.Atom ×
      Finset (q97ActualNonweakProfileNative N A).incidence.Atom))
    (valid : ∀ sa ∈ history, sa.2 ⊆ sa.1) (nativeCount : ℕ)
    (nativeFour : GoodnessContext.fourCount (history.map (fun sa =>
      (CutComponent.remainderOf (q97ActualNonweakProfileNative N A).incidence sa.1).piece sa.2)) =
        nativeCount)
    (fixedT : N.data.incidence.proposition1217Tally) :
    GoodnessContext.fourCount (history.map (parentPiece N A) ++ q1217TallyComponents fixedT) =
      nativeCount + fixedT.fourCount := by
  exact parent_history_fixed_four N full A history valid nativeCount nativeFour fixedT


end
end Boltzmann.HardSphere
