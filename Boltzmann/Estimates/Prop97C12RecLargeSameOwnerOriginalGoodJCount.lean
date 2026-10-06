module

public import Boltzmann.Estimates.Prop97C12RecLargeSameSelectedOwnerWord
public import Boltzmann.Estimates.Prop97C12RecLargeSameOwnerHistoryGoodReadback

/-!
# Original good and owner counts of the same supplied history

Read the native count and the original owner family from the same Word witness.
The accepted same-history good reader transports only its native good positions.
Choice 2 credit and classification of the optional complement remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open Boltzmann.Molecule.ActualProfileCutTree.P818

noncomputable section

theorem c12_recLarge_same_owner_original_good_J_count
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word) :
    let data := word.target leaf.1
    let wf := (word.trace leaf.1).target_wellFormed
    ∀ (R : data.layers.Refinement) (empty : R.deleted = ∅)
      (ordered : ∀ a b : data.incidence.Atom, data.incidence.Parent a b →
        (R.thinLayer b).Le (R.thinLayer a))
      (lower upper : ThinLayer data.layers.bounds) {J : Type*}
      (X : J → Finset data.incidence.Atom),
    let A := data.incidence.p1211MarkedUnion (R.atomsThinIcc lower upper) X
    let F := generalCutOutputData data wf A true
    ∀ T : (data.toyCutOutput wf A true).incidence.proposition1217Tally,
      T.thirtyThreeBCount = 0 → T.fortyFourCount = 0 →
    let actualT := q97ActualMarkedGeneralFreeTally data wf R empty ordered lower upper X T
    ∀ output : OperationTree.State F.incidence (Definition94Variables d F.incidence),
      (∀ Z ∈ output.molecule, 2 ≤ Z.atoms.card → Z ∈ q1217TallyComponents actualT) →
      (∀ Z ∈ output.molecule, Z.IsElementary) →
    ∀ history : List (Finset F.incidence.Atom × Finset F.incidence.Atom),
      (∀ sa ∈ history, sa.2 ⊆ sa.1) →
    let decode := fun a : F.incidence.Atom => (generalCutOutputAtomEquiv data wf A true a).val
    let nativePiece := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
      (CutComponent.remainderOf F.incidence sa.1).piece sa.2
    let parentPiece := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
      (CutComponent.remainderOf data.incidence
        (Finset.univ \ (A \ sa.1.image decode))).piece (sa.2.image decode)
    output.molecule = history.map nativePiece →
    outputMolecule word leaf = history.map parentPiece ++
      CutMolecule.optional (CutComponent.remainderOf data.incidence (Finset.univ \ A)) →
    q1217ActualOutputState data wf A true d ''
      (goodnessContext input word leaf).restriction = output.restriction →
    let gain := q1217ActualOutputGain data wf A (inheritedGain word leaf) true
    let ctx : GoodnessContext d F.incidence :=
      ⟨epsilon, output.restriction, F.links, F.layers⟩
    ∀ ownerPairs : Finset (data.incidence.Atom × data.incidence.Atom),
      ownerPairs.card = (q1217FinalBadIndices F gain ctx output.molecule).card →
      T.toproposition1217Run.thirtyThreeACount ≤
        (q1217ActualRefinementGoodPositions gain ctx output).card +
          (q1217FinalBadIndices F gain ctx output.molecule).card →
      T.toproposition1217Run.thirtyThreeACount ≤
        goodComponentCount input word leaf + ownerPairs.card := by
  intro data wf R empty ordered lower upper J X A F T noB no44 actualT output
    origins elementary history valid decode nativePiece parentPiece nativeHistory
    originalHistory restriction gain ctx ownerPairs sameOwners nativeCount
  have readback := c12_recLarge_same_owner_history_good_readback input word leaf
    R empty ordered lower upper X T noB no44 output origins elementary history valid
    nativeHistory originalHistory restriction
  exact nativeCount.trans (Nat.add_le_add readback.2.2 sameOwners.symm.le)

private theorem sameSelectedOwnerWord_original_count
    {parameters : MoleculeData.Definition320Parameters} {family : Family} {epsilon : ℝ}
    (source : InitialGainMolecule) (N : LabeledMolecule)
    (trace : ODeletionPrefix source.molecule.data N.data)
    (sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (one : AtomLayer source.molecule.data.layers.bounds)
    (d L : ℕ) (K : LayerSelectionConstants) (cEight : ℝ) (constants : CombinationConstants)
    (member : QualifiedMember parameters family source)
    (input : QualifiedSourceInput source family d epsilon)
    (lowest : source.molecule.data.layers.bounds.ellLo = 1)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ L)
    (clauseB : ∀ layer, source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
    (forests : ∀ layer,
      source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
    (gammaPositive : 1 ≤ parameters.recollisionCap)
    (eightTwo : 2 ≤ cEight)
    (fiveThin : 10 * ((L * (parameters.recollisionCap + 2) : ℕ) : ℝ) ≤ K.cFive)
    (sixGrowth : 10 * K.cFive ^ (L * (parameters.recollisionCap + 2) + 1) + 1 ≤ K.cSix)
    (sevenGrowth : 2 * K.cSix ^ (parameters.recollisionCap + 1) *
      K.cFive ^ (L * (parameters.recollisionCap + 2) + 1) ≤ K.cSeven)
    (scale : 4 * K.cSeven ^ L * K.cSix ^ (parameters.recollisionCap + 1) *
      K.cFive ^ (L * (parameters.recollisionCap + 2)) ≤ cEight)
    (tenPower : K.cTen = (cEight ^ 100) ^ 100)
    (twelvePower : K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100)
    (rootPayment : 9 * K.cTwelve ≤ constants.cTwelve)
    (gainSmall : source.gain.ends.card < 8 * source.molecule.definition71Rho)
    (rootSmall : (source.molecule.data.layers.rootLineNumber : ℝ) <
      constants.cTwelve⁻¹ * (source.definition71Rho : ℝ))
    (oneLower : K.cSix⁻¹ ^ one.val * (K.cTen⁻¹ *
        (source.molecule.definition71Rho : ℝ)) <
      (layerSelectionLayerRecollisions source.molecule.data.layers
        source.molecule.wellFormed.bondOrientation one : ℝ))
    (tail : ∀ later : AtomLayer source.molecule.data.layers.bounds, one.val < later.val →
      (layerSelectionLayerRecollisions source.molecule.data.layers
        source.molecule.wellFormed.bondOrientation later : ℝ) ≤
        K.cSix⁻¹ * (layerSelectionLayerRecollisions source.molecule.data.layers
          source.molecule.wellFormed.bondOrientation one : ℝ))
    (indices : ∀ layer : AtomLayer N.data.layers.bounds,
      (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ)
    (actual : q97ActualRecLargeUpperThinSource source.molecule N trace one L
      parameters.recollisionCap K indices) :
    let R := actualGlobalThinRefinement N.data N.wellFormed indices
    let bot : ThinLayer N.data.layers.bounds := ⟨AtomLayer.cast trace.bounds_eq one, 0⟩
    let X := q97ActualRecLargeCyclicSeedFamily source.molecule N trace one
    let Nz := fun thin => N.data.incidence.p1211ComponentNumber (R.atomsThinIcc bot thin) X
    let r : ℝ := layerSelectionLayerRecollisions source.molecule.data.layers
      source.molecule.wellFormed.bondOrientation one
    (Nz bot : ℝ) < K.cFive⁻¹ * r ∨
      ∃ thin plus : ThinLayer N.data.layers.bounds,
        bot.Le thin ∧ thin.Lt plus ∧
        let A := R.atomsThinIcc bot plus
        let Y := N.data.incidence.p1211MarkedUnion A X
        let F := (N.data.p1211MarkedFreeOutput N.wellFormed A X).incidence
        let G := generalCutOutputData N.data N.wellFormed Y true
        ∃ T : F.proposition1217Tally,
          ∀ originalD : source.molecule.data.incidence.SplittingData d,
            originalD.eps = epsilon →
          ∃ cuttingPhase : CutStaged d (.leaf N.data N.wellFormed),
            let frame := c12RecLargeFrameWord source d N trace
            let phases : ∀ _ : Leaf frame, CutStaged d (.leaf N.data N.wellFormed) :=
              fun _ => cuttingPhase
            let assembled := leafPhaseWord input frame phases
            ∀ leaf : Leaf assembled,
              ∃ output : OperationTree.State G.incidence (Definition94Variables d G.incidence),
                q1217ActualOutputState N.data N.wellFormed Y true d ''
                  (goodnessContext input assembled leaf).restriction = output.restriction ∧
                ∃ ownerPairs : Finset (N.data.incidence.Atom × N.data.incidence.Atom),
                  let gain := q1217ActualOutputGain N.data N.wellFormed Y
                    (inheritedGain assembled leaf) true
                  let ctx : GoodnessContext d G.incidence :=
                    ⟨epsilon, output.restriction, G.links, G.layers⟩
                  ownerPairs.card = (q1217FinalBadIndices G gain ctx output.molecule).card ∧
                  T.toproposition1217Run.thirtyThreeACount ≤
                    goodComponentCount input assembled leaf + ownerPairs.card := by
  intro R bot X Nz r
  have supplied := c12_recLarge_same_selected_owner_word source N trace sourceNoTwo
    one d L K cEight constants member input lowest highest clauseB forests gammaPositive
    eightTwo fiveThin sixGrowth sevenGrowth scale tenPower twelvePower rootPayment
    gainSmall rootSmall oneLower tail indices actual
  rcases supplied with small | selected
  · exact Or.inl small
  rcases selected with ⟨thin, plus, _thinWidth, botLe, thinLt, _plusWidth, _plusLe,
    _forest, _union, _lower, markedRun, T, _finished, _start, _steps, noB, no44,
    _four, _drop, _thirtyThree, _gain, _reader, _tallyLegal, P, _pStart, _pRemaining,
    _pSteps, _pFour, _pThirtyThree, _pShapes, _pNoB, _pNo44, _pInside, _pLegal, perD⟩
  refine Or.inr ⟨thin, plus, botLe, thinLt, T, ?_⟩
  intro originalD epsilonEq
  rcases perD originalD epsilonEq with ⟨nativeEpsilon, tree, _treeCount, _treeCertified,
    branches, _programCount, _programCertified, _nativeProgram, cuttingPhase,
    _cutCount, _cutBound, _cutCertified, _cutBranches, _leafCount, _leafBound, leaves⟩
  refine ⟨cuttingPhase, ?_⟩
  intro frame phases assembled leaf
  rcases leaves leaf with ⟨_target, _trace, _legal, _cell, native, _nativeLegal,
    _nativeCells, _restriction, image, refined, sameOutput, history, valid,
    nativeHistory, originalHistory, _takes, _indices⟩
  rcases branches refined with ⟨_refinedLegal, _sound, _subset, elementary, _nativeFour,
    nativeCount, _owners, origins, _goodIndices, _charged, _nativeGain, ownerPairs,
    sameOwners, _ownerImage, _ownerPorts, _disjoint, _layerLower, _split, _splitDisjoint,
    _splitCard, _half, _bottomLayers, _upperLayers⟩
  let Y := N.data.incidence.p1211MarkedUnion (R.atomsThinIcc bot plus) X
  let G := generalCutOutputData N.data N.wellFormed Y true
  let actualT := q97ActualMarkedGeneralFreeTally N.data N.wellFormed R actual.empty
    actual.ordered bot plus X T
  let output := refined.run ⟨q1217TallyComponents actualT,
    (q1217ActualOutputState N.data N.wellFormed Y true d ∘ trace.stateTransport) ''
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full ''
        (input.support ∩ originalCell input frame
          ⟨OperationTree.Branch.leaf, OperationTree.Branch.leaf⟩))⟩
  have imageOutput : q1217ActualOutputState N.data N.wellFormed Y true d ''
      (goodnessContext input assembled leaf).restriction = output.restriction := by
    simpa only [sameOutput] using image
  have inherited : inheritedGain assembled leaf = inheritedGain frame
      ⟨OperationTree.Branch.leaf, OperationTree.Branch.leaf⟩ := by rfl
  have decodeEmbedding :
      (outputAtomEmbedding N.data N.wellFormed Y true :
        G.incidence.Atom → N.data.incidence.Atom) =
      (fun a => (generalCutOutputAtomEquiv N.data N.wellFormed Y true a).val) := rfl
  have decodeSet (U : Finset G.incidence.Atom) :
      U.map (outputAtomEmbedding N.data N.wellFormed Y true) =
        U.image (fun a => (generalCutOutputAtomEquiv N.data N.wellFormed Y true a).val) := by
    rw [Finset.map_eq_image]
    exact congrArg (fun f => U.image f) decodeEmbedding
  have originalHistoryImage : outputMolecule assembled leaf =
      history.map (fun sa => (CutComponent.remainderOf N.data.incidence
        (Finset.univ \ (Y \ sa.1.image (fun a =>
          (generalCutOutputAtomEquiv N.data N.wellFormed Y true a).val)))).piece
        (sa.2.image (fun a =>
          (generalCutOutputAtomEquiv N.data N.wellFormed Y true a).val))) ++
      CutMolecule.optional (CutComponent.remainderOf N.data.incidence (Finset.univ \ Y)) := by
    have originalHistoryFold : outputMolecule assembled leaf =
        history.map (fun sa => (CutComponent.remainderOf N.data.incidence
          (Finset.univ \ (Y \ sa.1.map (outputAtomEmbedding N.data N.wellFormed Y true)))).piece
          (sa.2.map (outputAtomEmbedding N.data N.wellFormed Y true))) ++
        CutMolecule.optional (CutComponent.remainderOf N.data.incidence (Finset.univ \ Y)) :=
      originalHistory
    simpa only [decodeSet] using originalHistoryFold
  have bound := c12_recLarge_same_owner_original_good_J_count input assembled leaf
    R actual.empty actual.ordered bot plus X T noB no44 output origins elementary
    history (fun sa member => (valid sa member).1) nativeHistory originalHistoryImage
    imageOutput ownerPairs
  have sameOwnersOutput : ownerPairs.card =
      (q1217FinalBadIndices G
        (q1217ActualOutputGain N.data N.wellFormed Y (inheritedGain assembled leaf) true)
        ⟨epsilon, output.restriction, G.links, G.layers⟩ output.molecule).card := by
    simpa only [inherited, nativeEpsilon] using sameOwners
  have nativeCountOutput : T.toproposition1217Run.thirtyThreeACount ≤
      (q1217ActualRefinementGoodPositions
        (q1217ActualOutputGain N.data N.wellFormed Y (inheritedGain assembled leaf) true)
        ⟨epsilon, output.restriction, G.links, G.layers⟩ output).card +
      (q1217FinalBadIndices G
        (q1217ActualOutputGain N.data N.wellFormed Y (inheritedGain assembled leaf) true)
        ⟨epsilon, output.restriction, G.links, G.layers⟩ output.molecule).card := by
    simpa only [inherited, nativeEpsilon, q1217ActualRefinementGoodPositions] using nativeCount
  exact ⟨output, imageOutput, ownerPairs, sameOwnersOutput,
    bound sameOwnersOutput nativeCountOutput⟩

end
end Boltzmann.HardSphere.Proposition97Qualified
