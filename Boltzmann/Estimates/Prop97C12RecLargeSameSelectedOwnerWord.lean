module

public import Boltzmann.Estimates.Prop97C12RecLargeMarkedProfileProgram
public import Boltzmann.Estimates.Prop97C12RecLargeFrameWord
public import Boltzmann.Estimates.Prop97ActualLeafFreeRefinementInputs
public import Boltzmann.Estimates.Prop97ActualLeafFreeRefinementInputsSourceClauses
public import Boltzmann.Estimates.Prop97ActualLeafPhaseWordAssembly

/-!
# One selected Case B packet, one owner program, one original Word

Retain the first selected marked tally and its original recorded run.  The
supplied Program chooses its owner tree once.  Install only its returned phase
on the uncut frame.  Its native cells are intersected with the actual qualified
support, and its original output retains the literal optional complement.
The small-bottom alternative is retained.  No TwoGood or final Output budget
is asserted here.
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

private theorem frameLeaf_eq (source : InitialGainMolecule) (d : ℕ)
    (N : LabeledMolecule) (trace : ODeletionPrefix source.molecule.data N.data)
    (leaf : Leaf (c12RecLargeFrameWord source d N trace)) :
    leaf = ⟨OperationTree.Branch.leaf, OperationTree.Branch.leaf⟩ := by
  rcases leaf with ⟨first, last⟩
  cases first
  cases last
  rfl

private theorem frame_originalCell {source : InitialGainMolecule} {family : Family}
    {d : ℕ} {epsilon : ℝ} (input : QualifiedSourceInput source family d epsilon)
    (N : LabeledMolecule) (trace : ODeletionPrefix source.molecule.data N.data)
    (leaf : Leaf (c12RecLargeFrameWord source d N trace)) :
    originalCell input (c12RecLargeFrameWord source d N trace) leaf = Set.univ := by
  rw [frameLeaf_eq source d N trace leaf]
  simp [originalCell, c12RecLargeFrameWord, Branch.cells]

/-- (Source-fact version: no family membership is read.) Retain the original selected disjunction and the same complete T/P packet.
For each later original splitting datum, one owner Program produces an actual
original Word and its exact qualified-cell, native-output and complement readback. -/
theorem c12_recLarge_same_selected_owner_word_of_forests
    {parameters : MoleculeData.Definition320Parameters} {family : Family} {epsilon : ℝ}
    (source : InitialGainMolecule) (N : LabeledMolecule)
    (trace : ODeletionPrefix source.molecule.data N.data)
    (sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (one : AtomLayer source.molecule.data.layers.bounds)
    (d L : ℕ) (K : LayerSelectionConstants) (cEight : ℝ) (constants : CombinationConstants)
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
    let top : ThinLayer N.data.layers.bounds := ⟨N.data.layers.bounds.top, parameters.recollisionCap + 1⟩
    let X := q97ActualRecLargeCyclicSeedFamily source.molecule N trace one
    let Nz := fun thin => N.data.incidence.p1211ComponentNumber (R.atomsThinIcc bot thin) X
    let r : ℝ := layerSelectionLayerRecollisions source.molecule.data.layers
      source.molecule.wellFormed.bondOrientation one
    (Nz bot : ℝ) < K.cFive⁻¹ * r ∨
      ∃ thin plus : ThinLayer N.data.layers.bounds,
        thin.index < parameters.recollisionCap + 2 ∧ bot.Le thin ∧ thin.Lt plus ∧
        plus.index < parameters.recollisionCap + 2 ∧ plus.Le top ∧
        N.data.incidence.IsForestIn N.wellFormed.bondOrientation (R.atomsAtThin plus) ∧
        R.atomsThinIcc bot plus = R.atomsAtThin plus ∪ R.atomsThinIcc bot thin ∧
        K.cFive⁻¹ ^ p1211ThinDepth N.data.layers.bounds parameters.recollisionCap bot thin * r ≤
          (Nz thin : ℝ) ∧
        let A := R.atomsThinIcc bot plus
        let F := (N.data.p1211MarkedFreeOutput N.wellFormed A X).incidence
        ∃ (markedRun : F.p1210Run) (T : F.proposition1217Tally),
          markedRun.finalState.remaining = ∅ ∧ T.start = Finset.univ ∧
          T.steps = F.proposition1218UpCutSteps
            (q97ActualP1210RecordedEntries markedRun 0 markedRun.length) ∧
          T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
          (T.fourCount : ℝ) ≤ (Nz plus : ℝ) ∧
          (Nz plus : ℝ) < K.cFive⁻¹ * (Nz thin : ℝ) ∧
          (Nz thin : ℝ) / 4 ≤ (T.toproposition1217Run.thirtyThreeACount : ℝ) ∧
          (upsilon d / 8 - (d : ℝ) * K.cFive⁻¹) * (Nz thin : ℝ) ≤
            proposition1217Gain d T.toproposition1217Run.thirtyThreeACount T.fourCount ∧
          (∀ (physicalDimension : ℕ) (D : F.SplittingData physicalDimension),
            T.goodCount D = F.toyUpCount (fun S C => F.IsGoodPiece S C D)
              (q97ActualP1210RecordedEntries markedRun 0 markedRun.length)) ∧
          (∀ (W : Type) (restriction : Set W),
            let tree := OperationTree.ofCuts F W (T.steps.map Prod.snd) 0
            let branch := OperationTree.branchOfCuts F W (T.steps.map Prod.snd) 0
            let state : OperationTree.State F W :=
              ⟨CutMolecule.optional (CutComponent.remainderOf F Finset.univ), restriction⟩
            tree.IsCuttingSequence ∧ tree.subCases = 1 ∧ branch.Legal state ∧
              branch.run state = ⟨q1217TallyComponents T, restriction⟩) ∧
          let Y := N.data.incidence.p1211MarkedUnion A X
          let G := MoleculeData.GeneralCutComponents.generalCutOutputData N.data N.wellFormed Y true
          let decode := fun a : G.incidence.Atom =>
            (MoleculeData.GeneralCutComponents.generalCutOutputAtomEquiv N.data N.wellFormed Y true a).val
          let actualT := q97ActualMarkedGeneralFreeTally N.data N.wellFormed R actual.empty
            actual.ordered bot plus X T
          ∃ P : N.data.incidence.proposition1217Run,
            P.start = Finset.univ ∧ P.remaining = Finset.univ \ Y ∧
            P.steps = actualT.steps.map (fun sa =>
              (Finset.univ \ (Y \ sa.1.image decode), sa.2.image decode)) ∧
            P.fourCount = T.fourCount ∧
            T.toproposition1217Run.thirtyThreeACount ≤ P.thirtyThreeACount ∧
            (∀ sa ∈ P.steps, N.data.incidence.PieceIsTwo sa.1 sa.2 ∨
              N.data.incidence.PieceIsThree sa.1 sa.2 ∨ N.data.incidence.PieceIsFour sa.1 sa.2 ∨
              N.data.incidence.PieceIsThirtyThree sa.1 sa.2) ∧
            (∀ sa ∈ P.steps, ¬ N.data.incidence.PieceIsThirtyThreeB sa.1 sa.2) ∧
            (∀ sa ∈ P.steps, ¬ N.data.incidence.PieceIsFortyFour sa.1 sa.2) ∧
            (∀ sa ∈ P.steps, sa.2 ⊆ Y) ∧
            (∀ (W : Type) (restriction : Set W),
              let tree := OperationTree.ofCuts N.data.incidence W (P.steps.map Prod.snd) 0
              let branch := OperationTree.branchOfCuts N.data.incidence W (P.steps.map Prod.snd) 0
              let state : OperationTree.State N.data.incidence W :=
                ⟨CutMolecule.optional (CutComponent.remainderOf N.data.incidence Finset.univ), restriction⟩
              tree.IsCuttingSequence ∧ tree.subCases = 1 ∧ branch.Legal state ∧
                branch.run state = ⟨P.steps.map
                  (fun sa => (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2) ++
                    CutMolecule.optional (CutComponent.remainderOf N.data.incidence (Finset.univ \ Y)),
                  restriction⟩) ∧
          ∀ (originalD : source.molecule.data.incidence.SplittingData d),
            originalD.eps = epsilon →
          let frame := c12RecLargeFrameWord source d N trace
          let old : Leaf frame := ⟨OperationTree.Branch.leaf, OperationTree.Branch.leaf⟩
          let F := G
          let currentD := q1218_actual_prefix_splittingData trace originalD
          let nativeD := p1218_actual_output_splittingData N.data N.wellFormed Y true currentD
          let originalBase := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
            input.full '' (input.support ∩ originalCell input frame old)
          let support : Set (Definition94Variables d F.incidence) :=
            (q1217ActualOutputState N.data N.wellFormed Y true d ∘ trace.stateTransport) ''
              originalBase
          let gain := q1217ActualOutputGain N.data N.wellFormed Y (inheritedGain frame old) true
          let ctx : GoodnessContext d F.incidence :=
            ⟨nativeD.eps, support, F.links, F.layers⟩
          nativeD.eps = epsilon ∧
          ∃ tree : OperationTree F.incidence (Definition94Variables d F.incidence),
            tree.subCases ≤ 8 ^ N.data.incidence.atomCount ∧
            OperationTree.P818.SplitCertified tree ∧
            (∀ branch : tree.Branch,
              let output := branch.run ⟨q1217TallyComponents actualT, support⟩
              let outputCtx : GoodnessContext d F.incidence :=
                { ctx with restriction := output.restriction }
              let good := (q1217ActualRefinementGoodPositions gain ctx output).card
              let bad := q1217FinalBadIndices F gain outputCtx output.molecule
              let decode := fun a : F.incidence.Atom =>
                (generalCutOutputAtomEquiv N.data N.wellFormed Y true a).val
              let originalCell := (q1217ActualOutputState N.data N.wellFormed Y true d) ⁻¹'
                output.restriction
              branch.Legal ⟨q1217TallyComponents actualT, support⟩ ∧
              output.molecule.Sound ∧ output.restriction ⊆ support ∧
              (∀ Z ∈ output.molecule, Z.IsElementary) ∧
              GoodnessContext.fourCount output.molecule = T.fourCount ∧
              T.toproposition1217Run.thirtyThreeACount ≤ good + bad.card ∧
              q97ActualProfileOwnerFamily N.data N.wellFormed Y currentD nativeD.eps gain output ∧
              (∀ Z ∈ output.molecule, 2 ≤ Z.atoms.card → Z ∈ q1217TallyComponents actualT) ∧
              (∃ index : ℕ → ℕ, StrictMono index ∧ ∀ j Z,
                List.get?Internal (α := F.incidence.CutComponent)
                  (q1217TallyComponents actualT) j = some Z →
                InitialGainGoodness.Component.IsGood gain ctx
                  ((q1217TallyComponents actualT).take j) Z →
                ∃ Z', output.molecule[index j]? = some Z' ∧
                  InitialGainGoodness.Component.IsGood gain outputCtx
                    (output.molecule.take (index j)) Z') ∧
              (q1217ActualRefinementChargedPositions gain ctx
                ⟨q1217TallyComponents actualT, ∅⟩).card ≤
                (q1217ActualRefinementChargedPositions gain ctx
                  ⟨output.molecule, ∅⟩).card ∧
              proposition1217Gain d T.toproposition1217Run.thirtyThreeACount T.fourCount ≤
                proposition1217Gain d (good + bad.card) (GoodnessContext.fourCount output.molecule) ∧
              ∃ J : Finset (N.data.incidence.Atom × N.data.incidence.Atom),
                J.card = bad.card ∧
                J.image pairAtoms = bad.image
                  (fun i => (output.molecule[i.val]'i.isLt).atoms.image decode) ∧
                (∀ pr ∈ J, pr.1 ∈ Y ∧ pr.2 ∈ Y ∧
                  N.data.layers.atomLayer pr.1 = N.data.layers.atomLayer pr.2 ∧
                  N.data.incidence.PrimitivePair N.data.layers pr.1 pr.2 ∧
                  N.data.incidence.ActualUniformStrongPairPorts currentD originalCell pr.1 pr.2) ∧
                (∀ pr ∈ J, ∀ pr' ∈ J, pr ≠ pr' → Disjoint (pairAtoms pr) (pairAtoms pr')) ∧
                (∀ pr ∈ J,
                  one.val ≤ (N.data.layers.atomLayer pr.1).val ∧
                  one.val ≤ (N.data.layers.atomLayer pr.2).val) ∧
                let J1 := J.filter (fun pr => (N.data.layers.atomLayer pr.1).val = one.val)
                let Jup := J.filter (fun pr => one.val < (N.data.layers.atomLayer pr.1).val)
                J = J1 ∪ Jup ∧ Disjoint J1 Jup ∧
                J.card = J1.card + Jup.card ∧
                (J.card ≤ 2 * J1.card ∨ J.card ≤ 2 * Jup.card) ∧
                (∀ pr ∈ J1,
                  (N.data.layers.atomLayer pr.1).val = one.val ∧
                  (N.data.layers.atomLayer pr.2).val = one.val) ∧
                (∀ pr ∈ Jup,
                  one.val < (N.data.layers.atomLayer pr.1).val ∧
                  one.val < (N.data.layers.atomLayer pr.2).val)) ∧
            let tallyTree := OperationTree.ofCuts F.incidence
              (Definition94Variables d F.incidence) (actualT.steps.map Prod.snd) 0
            let program := q1217RefinementTreeCompose tallyTree (fun _ => tree)
            let initial : OperationTree.State F.incidence (Definition94Variables d F.incidence) :=
              ⟨CutMolecule.optional (CutComponent.remainderOf F.incidence Finset.univ), support⟩
            let readAll := q1217ActualOutputState N.data N.wellFormed Y true d ∘
              definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
                (trace.target_isFull input.full)
            program.subCases = tree.subCases ∧ SplitCertified program ∧
            (∀ native : program.Branch, native.Legal initial ∧
              ∃ refined : tree.Branch,
                native.run initial = refined.run ⟨q1217TallyComponents actualT, support⟩) ∧
            ∃ cuttingPhase : CutStaged d (.leaf N.data N.wellFormed),
              (CutStaged.normalize cuttingPhase).subCases = program.subCases ∧
              (CutStaged.normalize cuttingPhase).subCases ≤ 8 ^ N.data.incidence.atomCount ∧
              SplitCertified (CutStaged.normalize cuttingPhase) ∧
              (∀ original : (CutStaged.normalize cuttingPhase).Branch,
                original.Legal (initialState (d := d) N.data) ∧
                ∃ native : program.Branch,
                  native.Legal initial ∧
                  OperationTree.P818.Branch.cells original =
                    readAll ⁻¹' OperationTree.P818.Branch.cells native ∧
                  OperationTree.P818.Branch.cutList original =
                    List.append (α := ℕ × Finset N.data.incidence.Atom)
                      (if (Finset.univ : Finset N.data.incidence.Atom) ≠ ∅ then [((0 : ℕ), Y)] else [])
                      ((OperationTree.P818.Branch.cutList native).map
                        (fun cut => (cut.1, cut.2.map
                          (outputAtomEmbedding N.data N.wellFormed Y true)))) ∧
                  ∃ refined : tree.Branch,
                    native.run initial = refined.run ⟨q1217TallyComponents actualT, support⟩ ∧
                    let e := outputAtomEmbedding N.data N.wellFormed Y true
                    let nativePiece := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
                      (CutComponent.remainderOf F.incidence sa.1).piece sa.2
                    let parentPiece := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
                      (CutComponent.remainderOf N.data.incidence
                        (Finset.univ \ (Y \ sa.1.map e))).piece (sa.2.map e)
                    ∃ steps : List (Finset F.incidence.Atom × Finset F.incidence.Atom),
                      (∀ sa ∈ steps, sa.2 ⊆ sa.1 ∧ sa.2 ≠ ∅) ∧
                      (refined.run ⟨q1217TallyComponents actualT, support⟩).molecule =
                        steps.map nativePiece ∧
                      (original.run (initialState (d := d) N.data)).molecule =
                        steps.map parentPiece ++ CutMolecule.optional
                          (CutComponent.remainderOf N.data.incidence (Finset.univ \ Y)) ∧
                      (∀ i : ℕ, i ≤ steps.length →
                        (refined.run ⟨q1217TallyComponents actualT, support⟩).molecule.take i =
                          (steps.take i).map nativePiece ∧
                        (original.run (initialState (d := d) N.data)).molecule.take i =
                          (steps.take i).map parentPiece) ∧
                      (∀ (i : ℕ) (sa : Finset F.incidence.Atom × Finset F.incidence.Atom),
                        List.get?Internal steps i = some sa →
                        List.get?Internal
                          (refined.run ⟨q1217TallyComponents actualT, support⟩).molecule i =
                          some (nativePiece sa) ∧
                        List.get?Internal
                          (original.run (initialState (d := d) N.data)).molecule i =
                          some (parentPiece sa))) ∧
              let phases : ∀ _ : Leaf frame, CutStaged d (.leaf N.data N.wellFormed) :=
                fun _ => cuttingPhase
              let assembled := leafPhaseWord input frame phases
              Fintype.card (Leaf assembled) = program.subCases ∧
              Fintype.card (Leaf assembled) ≤ 8 ^ source.molecule.data.incidence.atomCount ∧
              ∀ leaf : Leaf assembled,
                assembled.target leaf.1 = N.data ∧
                assembled.trace leaf.1 = trace ∧
                leaf.2.Legal (initialState (d := d) N.data) ∧
                originalCell input assembled leaf =
                  stageMap trace input.full ⁻¹' Branch.cells leaf.2 ∧
                ∃ native : program.Branch,
                  native.Legal initial ∧
                  Branch.cells leaf.2 = readAll ⁻¹' Branch.cells native ∧
                  (goodnessContext input assembled leaf).restriction =
                    (goodnessContext input frame old).restriction ∩
                      (q1217ActualOutputState N.data N.wellFormed Y true d) ⁻¹'
                        Branch.cells native ∧
                  (q1217ActualOutputState N.data N.wellFormed Y true d) ''
                    (goodnessContext input assembled leaf).restriction =
                      (native.run initial).restriction ∧
                  ∃ refined : tree.Branch,
                    native.run initial = refined.run ⟨q1217TallyComponents actualT, support⟩ ∧
                    let e := outputAtomEmbedding N.data N.wellFormed Y true
                    let nativePiece := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
                      (CutComponent.remainderOf F.incidence sa.1).piece sa.2
                    let parentPiece := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
                      (CutComponent.remainderOf N.data.incidence
                        (Finset.univ \ (Y \ sa.1.map e))).piece (sa.2.map e)
                    ∃ steps : List (Finset F.incidence.Atom × Finset F.incidence.Atom),
                      (∀ sa ∈ steps, sa.2 ⊆ sa.1 ∧ sa.2 ≠ ∅) ∧
                      (refined.run ⟨q1217TallyComponents actualT, support⟩).molecule =
                        steps.map nativePiece ∧
                      outputMolecule assembled leaf =
                        List.append (steps.map parentPiece) (CutMolecule.optional
                          (CutComponent.remainderOf N.data.incidence (Finset.univ \ Y))) ∧
                      (∀ i : ℕ, i ≤ steps.length →
                        (refined.run ⟨q1217TallyComponents actualT, support⟩).molecule.take i =
                          (steps.take i).map nativePiece ∧
                        (outputMolecule assembled leaf).take i =
                          (steps.take i).map parentPiece) ∧
                      (∀ (i : ℕ) (sa : Finset F.incidence.Atom × Finset F.incidence.Atom),
                        List.get?Internal steps i = some sa →
                        List.get?Internal
                          (refined.run ⟨q1217TallyComponents actualT, support⟩).molecule i =
                          some (nativePiece sa) ∧
                        List.get?Internal (outputMolecule assembled leaf) i =
                          some (parentPiece sa)) := by
  intro R bot top X Nz r
  have selected := q97_actual_recLarge_selected_marked_original_run_source
    source N trace sourceNoTwo one d L K cEight constants lowest highest clauseB
    forests gammaPositive eightTwo fiveThin sixGrowth sevenGrowth scale tenPower
    twelvePower rootPayment gainSmall rootSmall oneLower tail indices actual
  rcases selected with small | selected
  · exact Or.inl small
  · obtain ⟨thin, plus, thinIndex, botThin, thinPlus, plusIndex, plusTop,
      plusForest, interval, countLower, selected⟩ := selected
    refine Or.inr ⟨thin, plus, thinIndex, botThin, thinPlus, plusIndex, plusTop,
      plusForest, interval, countLower, ?_⟩
    intro A toy
    obtain ⟨markedRun, T, terminal, start, recorded, noB, no44, four, decay,
      countA, payment, goodRead, tallyOperation, selected⟩ := selected
    refine ⟨markedRun, T, terminal, start, recorded, noB, no44, four, decay,
      countA, payment, goodRead, tallyOperation, ?_⟩
    intro Y G decode actualT
    obtain ⟨P, pStart, pRemaining, pSteps, pFour, pA, pShapes, pNoB, pNo44,
      pInside, pOperation⟩ := selected
    refine ⟨P, pStart, pRemaining, pSteps, pFour, pA, pShapes, pNoB, pNo44,
      pInside, pOperation, ?_⟩
    intro originalD epsilonRead frame old F currentD nativeD originalBase support gain ctx
    obtain ⟨_full, _regular, _forests, constant, monotone⟩ :=
      actual_leaf_free_refinement_inputs_of_source_forests forests input frame old Y
    obtain ⟨tree, cost, certified, outputs, programPacket⟩ :=
      c12_recLarge_actual_marked_same_tally_owner_program source.molecule N trace
        one indices plus input.full sourceNoTwo forests L lowest highest
        actual.ordered T start d currentD support gain constant monotone
    have sameEpsilon : nativeD.eps = epsilon := by
      change originalD.eps = epsilon
      exact epsilonRead
    refine ⟨sameEpsilon, tree, cost, certified, outputs, ?_⟩
    intro tallyTree program initial readAll
    obtain ⟨programCases, programCertified, programDecode, cuttingPhase, phaseCases,
      phaseBound, phaseCertified, phaseBranches⟩ := programPacket
    refine ⟨programCases, programCertified, programDecode, cuttingPhase, phaseCases,
      phaseBound, phaseCertified, phaseBranches, ?_⟩
    intro phases assembled
    have wordCases : Fintype.card (Leaf assembled) = program.subCases := by
      calc
        Fintype.card (Leaf assembled) =
            ∑ previous : Leaf frame, (CutStaged.normalize (phases previous)).subCases :=
          leaf_phase_word_card input frame phases
        _ = (CutStaged.normalize cuttingPhase).subCases := by
          have frameCard : Fintype.card (Leaf frame) = 1 :=
            c12_recLarge_frame_card source d N trace
          simp only [phases, Finset.sum_const, Finset.card_univ, frameCard, one_smul]
        _ = program.subCases := phaseCases
    have atomBound : N.data.incidence.atomCount ≤ source.molecule.data.incidence.atomCount := by
      simpa only [Identity.card] using
        Fintype.card_le_of_injective trace.retainedAtomEmbedding trace.retainedAtomEmbedding.injective
    have wordBound : Fintype.card (Leaf assembled) ≤
        8 ^ source.molecule.data.incidence.atomCount := by
      have sameCases : program.subCases = tree.subCases := programCases
      exact wordCases.le.trans (sameCases.le.trans
        (cost.trans (Nat.pow_le_pow_right (by norm_num) atomBound)))
    refine ⟨wordCases, wordBound, ?_⟩
    intro leaf
    let previous := leafPhaseWordBranchEquiv input frame phases leaf.1
    have previousSame : previous = old := frameLeaf_eq source d N trace previous
    obtain ⟨legal, native, nativeLegal, cells, cuts, refined, same, history⟩ :=
      phaseBranches leaf.2
    have originalCellRead : originalCell input assembled leaf =
        stageMap trace input.full ⁻¹' Branch.cells leaf.2 := by
      have cellRead := leaf_phase_word_original_cell input frame phases leaf
      change originalCell input assembled leaf =
        originalCell input frame previous ∩ stageMap trace input.full ⁻¹' Branch.cells leaf.2
        at cellRead
      rw [frame_originalCell input N trace previous, Set.univ_inter] at cellRead
      exact cellRead
    let reader := q1217ActualOutputState N.data N.wellFormed Y true d
    have sourceRestriction : (goodnessContext input assembled leaf).restriction =
        (goodnessContext input frame old).restriction ∩ reader ⁻¹' Branch.cells native := by
      let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
        (d := d) (trace.target_isFull input.full)
      have mappedCells := congrArg
        (fun cell : Set (Definition73RealAssociatedVariables d N.data.incidence) =>
          chart.symm ⁻¹' cell) cells
      have cellRead : chart.symm ⁻¹' Branch.cells leaf.2 = reader ⁻¹' Branch.cells native := by
        calc
          chart.symm ⁻¹' Branch.cells leaf.2 =
              chart.symm ⁻¹' ((reader ∘ chart) ⁻¹' Branch.cells native) := mappedCells
          _ = reader ⁻¹' Branch.cells native := by
            ext state
            change reader (chart (chart.symm state)) ∈ Branch.cells native ↔
              reader state ∈ Branch.cells native
            rw [chart.apply_symm_apply state]
      have restriction := leaf_phase_word_source_restriction input frame phases leaf
      change (goodnessContext input assembled leaf).restriction =
        (goodnessContext input frame previous).restriction ∩ chart.symm ⁻¹' Branch.cells leaf.2
        at restriction
      rw [previousSame] at restriction
      exact restriction.trans (congrArg
        (fun cell : Set (Definition73AllEdgeRealAssociatedVariables d N.data.incidence) =>
          (goodnessContext input frame old).restriction ∩ cell) cellRead)
    have supportRead : support = reader '' (goodnessContext input frame old).restriction := by
      simp only [support, originalBase, reader, goodnessContext, stageMap, Set.image_image,
        Function.comp_def, MeasurableEquiv.apply_symm_apply]
      change (fun a => reader (trace.stateTransport
          ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full) a))) ''
          (input.support ∩ originalCell input frame old) =
        reader '' ((fun a => trace.stateTransport
          ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full) a)) ''
          (input.support ∩ originalCell input frame old))
      exact (Set.image_image reader _ _).symm
    have imageRead : reader '' (goodnessContext input assembled leaf).restriction =
        (native.run initial).restriction := by
      let baseRestriction : Set (Definition73AllEdgeRealAssociatedVariables d N.data.incidence) :=
        (goodnessContext input frame old).restriction
      calc
        reader '' (goodnessContext input assembled leaf).restriction =
            reader '' (baseRestriction ∩ reader ⁻¹' Branch.cells native) :=
          congrArg (fun cell : Set (Definition73AllEdgeRealAssociatedVariables d N.data.incidence) =>
            reader '' cell) sourceRestriction
        _ = (reader '' baseRestriction) ∩ Branch.cells native := Set.image_inter_preimage _ _ _
        _ = support ∩ Branch.cells native := congrArg
          (fun cell : Set (Definition73AllEdgeRealAssociatedVariables d F.incidence) =>
            cell ∩ Branch.cells native) supportRead.symm
        _ = (native.run initial).restriction := (Branch.run_restriction native initial).symm
    refine ⟨rfl, rfl, legal, originalCellRead, native, nativeLegal, cells,
      sourceRestriction, imageRead, refined, same, ?_⟩
    exact history


/-- Retain the original selected disjunction and the same complete T/P packet.
For each later original splitting datum, one owner Program produces an actual
original Word and its exact qualified-cell, native-output and complement readback. -/
theorem c12_recLarge_same_selected_owner_word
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
    let top : ThinLayer N.data.layers.bounds := ⟨N.data.layers.bounds.top, parameters.recollisionCap + 1⟩
    let X := q97ActualRecLargeCyclicSeedFamily source.molecule N trace one
    let Nz := fun thin => N.data.incidence.p1211ComponentNumber (R.atomsThinIcc bot thin) X
    let r : ℝ := layerSelectionLayerRecollisions source.molecule.data.layers
      source.molecule.wellFormed.bondOrientation one
    (Nz bot : ℝ) < K.cFive⁻¹ * r ∨
      ∃ thin plus : ThinLayer N.data.layers.bounds,
        thin.index < parameters.recollisionCap + 2 ∧ bot.Le thin ∧ thin.Lt plus ∧
        plus.index < parameters.recollisionCap + 2 ∧ plus.Le top ∧
        N.data.incidence.IsForestIn N.wellFormed.bondOrientation (R.atomsAtThin plus) ∧
        R.atomsThinIcc bot plus = R.atomsAtThin plus ∪ R.atomsThinIcc bot thin ∧
        K.cFive⁻¹ ^ p1211ThinDepth N.data.layers.bounds parameters.recollisionCap bot thin * r ≤
          (Nz thin : ℝ) ∧
        let A := R.atomsThinIcc bot plus
        let F := (N.data.p1211MarkedFreeOutput N.wellFormed A X).incidence
        ∃ (markedRun : F.p1210Run) (T : F.proposition1217Tally),
          markedRun.finalState.remaining = ∅ ∧ T.start = Finset.univ ∧
          T.steps = F.proposition1218UpCutSteps
            (q97ActualP1210RecordedEntries markedRun 0 markedRun.length) ∧
          T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
          (T.fourCount : ℝ) ≤ (Nz plus : ℝ) ∧
          (Nz plus : ℝ) < K.cFive⁻¹ * (Nz thin : ℝ) ∧
          (Nz thin : ℝ) / 4 ≤ (T.toproposition1217Run.thirtyThreeACount : ℝ) ∧
          (upsilon d / 8 - (d : ℝ) * K.cFive⁻¹) * (Nz thin : ℝ) ≤
            proposition1217Gain d T.toproposition1217Run.thirtyThreeACount T.fourCount ∧
          (∀ (physicalDimension : ℕ) (D : F.SplittingData physicalDimension),
            T.goodCount D = F.toyUpCount (fun S C => F.IsGoodPiece S C D)
              (q97ActualP1210RecordedEntries markedRun 0 markedRun.length)) ∧
          (∀ (W : Type) (restriction : Set W),
            let tree := OperationTree.ofCuts F W (T.steps.map Prod.snd) 0
            let branch := OperationTree.branchOfCuts F W (T.steps.map Prod.snd) 0
            let state : OperationTree.State F W :=
              ⟨CutMolecule.optional (CutComponent.remainderOf F Finset.univ), restriction⟩
            tree.IsCuttingSequence ∧ tree.subCases = 1 ∧ branch.Legal state ∧
              branch.run state = ⟨q1217TallyComponents T, restriction⟩) ∧
          let Y := N.data.incidence.p1211MarkedUnion A X
          let G := MoleculeData.GeneralCutComponents.generalCutOutputData N.data N.wellFormed Y true
          let decode := fun a : G.incidence.Atom =>
            (MoleculeData.GeneralCutComponents.generalCutOutputAtomEquiv N.data N.wellFormed Y true a).val
          let actualT := q97ActualMarkedGeneralFreeTally N.data N.wellFormed R actual.empty
            actual.ordered bot plus X T
          ∃ P : N.data.incidence.proposition1217Run,
            P.start = Finset.univ ∧ P.remaining = Finset.univ \ Y ∧
            P.steps = actualT.steps.map (fun sa =>
              (Finset.univ \ (Y \ sa.1.image decode), sa.2.image decode)) ∧
            P.fourCount = T.fourCount ∧
            T.toproposition1217Run.thirtyThreeACount ≤ P.thirtyThreeACount ∧
            (∀ sa ∈ P.steps, N.data.incidence.PieceIsTwo sa.1 sa.2 ∨
              N.data.incidence.PieceIsThree sa.1 sa.2 ∨ N.data.incidence.PieceIsFour sa.1 sa.2 ∨
              N.data.incidence.PieceIsThirtyThree sa.1 sa.2) ∧
            (∀ sa ∈ P.steps, ¬ N.data.incidence.PieceIsThirtyThreeB sa.1 sa.2) ∧
            (∀ sa ∈ P.steps, ¬ N.data.incidence.PieceIsFortyFour sa.1 sa.2) ∧
            (∀ sa ∈ P.steps, sa.2 ⊆ Y) ∧
            (∀ (W : Type) (restriction : Set W),
              let tree := OperationTree.ofCuts N.data.incidence W (P.steps.map Prod.snd) 0
              let branch := OperationTree.branchOfCuts N.data.incidence W (P.steps.map Prod.snd) 0
              let state : OperationTree.State N.data.incidence W :=
                ⟨CutMolecule.optional (CutComponent.remainderOf N.data.incidence Finset.univ), restriction⟩
              tree.IsCuttingSequence ∧ tree.subCases = 1 ∧ branch.Legal state ∧
                branch.run state = ⟨P.steps.map
                  (fun sa => (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2) ++
                    CutMolecule.optional (CutComponent.remainderOf N.data.incidence (Finset.univ \ Y)),
                  restriction⟩) ∧
          ∀ (originalD : source.molecule.data.incidence.SplittingData d),
            originalD.eps = epsilon →
          let frame := c12RecLargeFrameWord source d N trace
          let old : Leaf frame := ⟨OperationTree.Branch.leaf, OperationTree.Branch.leaf⟩
          let F := G
          let currentD := q1218_actual_prefix_splittingData trace originalD
          let nativeD := p1218_actual_output_splittingData N.data N.wellFormed Y true currentD
          let originalBase := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
            input.full '' (input.support ∩ originalCell input frame old)
          let support : Set (Definition94Variables d F.incidence) :=
            (q1217ActualOutputState N.data N.wellFormed Y true d ∘ trace.stateTransport) ''
              originalBase
          let gain := q1217ActualOutputGain N.data N.wellFormed Y (inheritedGain frame old) true
          let ctx : GoodnessContext d F.incidence :=
            ⟨nativeD.eps, support, F.links, F.layers⟩
          nativeD.eps = epsilon ∧
          ∃ tree : OperationTree F.incidence (Definition94Variables d F.incidence),
            tree.subCases ≤ 8 ^ N.data.incidence.atomCount ∧
            OperationTree.P818.SplitCertified tree ∧
            (∀ branch : tree.Branch,
              let output := branch.run ⟨q1217TallyComponents actualT, support⟩
              let outputCtx : GoodnessContext d F.incidence :=
                { ctx with restriction := output.restriction }
              let good := (q1217ActualRefinementGoodPositions gain ctx output).card
              let bad := q1217FinalBadIndices F gain outputCtx output.molecule
              let decode := fun a : F.incidence.Atom =>
                (generalCutOutputAtomEquiv N.data N.wellFormed Y true a).val
              let originalCell := (q1217ActualOutputState N.data N.wellFormed Y true d) ⁻¹'
                output.restriction
              branch.Legal ⟨q1217TallyComponents actualT, support⟩ ∧
              output.molecule.Sound ∧ output.restriction ⊆ support ∧
              (∀ Z ∈ output.molecule, Z.IsElementary) ∧
              GoodnessContext.fourCount output.molecule = T.fourCount ∧
              T.toproposition1217Run.thirtyThreeACount ≤ good + bad.card ∧
              q97ActualProfileOwnerFamily N.data N.wellFormed Y currentD nativeD.eps gain output ∧
              (∀ Z ∈ output.molecule, 2 ≤ Z.atoms.card → Z ∈ q1217TallyComponents actualT) ∧
              (∃ index : ℕ → ℕ, StrictMono index ∧ ∀ j Z,
                List.get?Internal (α := F.incidence.CutComponent)
                  (q1217TallyComponents actualT) j = some Z →
                InitialGainGoodness.Component.IsGood gain ctx
                  ((q1217TallyComponents actualT).take j) Z →
                ∃ Z', output.molecule[index j]? = some Z' ∧
                  InitialGainGoodness.Component.IsGood gain outputCtx
                    (output.molecule.take (index j)) Z') ∧
              (q1217ActualRefinementChargedPositions gain ctx
                ⟨q1217TallyComponents actualT, ∅⟩).card ≤
                (q1217ActualRefinementChargedPositions gain ctx
                  ⟨output.molecule, ∅⟩).card ∧
              proposition1217Gain d T.toproposition1217Run.thirtyThreeACount T.fourCount ≤
                proposition1217Gain d (good + bad.card) (GoodnessContext.fourCount output.molecule) ∧
              ∃ J : Finset (N.data.incidence.Atom × N.data.incidence.Atom),
                J.card = bad.card ∧
                J.image pairAtoms = bad.image
                  (fun i => (output.molecule[i.val]'i.isLt).atoms.image decode) ∧
                (∀ pr ∈ J, pr.1 ∈ Y ∧ pr.2 ∈ Y ∧
                  N.data.layers.atomLayer pr.1 = N.data.layers.atomLayer pr.2 ∧
                  N.data.incidence.PrimitivePair N.data.layers pr.1 pr.2 ∧
                  N.data.incidence.ActualUniformStrongPairPorts currentD originalCell pr.1 pr.2) ∧
                (∀ pr ∈ J, ∀ pr' ∈ J, pr ≠ pr' → Disjoint (pairAtoms pr) (pairAtoms pr')) ∧
                (∀ pr ∈ J,
                  one.val ≤ (N.data.layers.atomLayer pr.1).val ∧
                  one.val ≤ (N.data.layers.atomLayer pr.2).val) ∧
                let J1 := J.filter (fun pr => (N.data.layers.atomLayer pr.1).val = one.val)
                let Jup := J.filter (fun pr => one.val < (N.data.layers.atomLayer pr.1).val)
                J = J1 ∪ Jup ∧ Disjoint J1 Jup ∧
                J.card = J1.card + Jup.card ∧
                (J.card ≤ 2 * J1.card ∨ J.card ≤ 2 * Jup.card) ∧
                (∀ pr ∈ J1,
                  (N.data.layers.atomLayer pr.1).val = one.val ∧
                  (N.data.layers.atomLayer pr.2).val = one.val) ∧
                (∀ pr ∈ Jup,
                  one.val < (N.data.layers.atomLayer pr.1).val ∧
                  one.val < (N.data.layers.atomLayer pr.2).val)) ∧
            let tallyTree := OperationTree.ofCuts F.incidence
              (Definition94Variables d F.incidence) (actualT.steps.map Prod.snd) 0
            let program := q1217RefinementTreeCompose tallyTree (fun _ => tree)
            let initial : OperationTree.State F.incidence (Definition94Variables d F.incidence) :=
              ⟨CutMolecule.optional (CutComponent.remainderOf F.incidence Finset.univ), support⟩
            let readAll := q1217ActualOutputState N.data N.wellFormed Y true d ∘
              definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
                (trace.target_isFull input.full)
            program.subCases = tree.subCases ∧ SplitCertified program ∧
            (∀ native : program.Branch, native.Legal initial ∧
              ∃ refined : tree.Branch,
                native.run initial = refined.run ⟨q1217TallyComponents actualT, support⟩) ∧
            ∃ cuttingPhase : CutStaged d (.leaf N.data N.wellFormed),
              (CutStaged.normalize cuttingPhase).subCases = program.subCases ∧
              (CutStaged.normalize cuttingPhase).subCases ≤ 8 ^ N.data.incidence.atomCount ∧
              SplitCertified (CutStaged.normalize cuttingPhase) ∧
              (∀ original : (CutStaged.normalize cuttingPhase).Branch,
                original.Legal (initialState (d := d) N.data) ∧
                ∃ native : program.Branch,
                  native.Legal initial ∧
                  OperationTree.P818.Branch.cells original =
                    readAll ⁻¹' OperationTree.P818.Branch.cells native ∧
                  OperationTree.P818.Branch.cutList original =
                    List.append (α := ℕ × Finset N.data.incidence.Atom)
                      (if (Finset.univ : Finset N.data.incidence.Atom) ≠ ∅ then [((0 : ℕ), Y)] else [])
                      ((OperationTree.P818.Branch.cutList native).map
                        (fun cut => (cut.1, cut.2.map
                          (outputAtomEmbedding N.data N.wellFormed Y true)))) ∧
                  ∃ refined : tree.Branch,
                    native.run initial = refined.run ⟨q1217TallyComponents actualT, support⟩ ∧
                    let e := outputAtomEmbedding N.data N.wellFormed Y true
                    let nativePiece := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
                      (CutComponent.remainderOf F.incidence sa.1).piece sa.2
                    let parentPiece := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
                      (CutComponent.remainderOf N.data.incidence
                        (Finset.univ \ (Y \ sa.1.map e))).piece (sa.2.map e)
                    ∃ steps : List (Finset F.incidence.Atom × Finset F.incidence.Atom),
                      (∀ sa ∈ steps, sa.2 ⊆ sa.1 ∧ sa.2 ≠ ∅) ∧
                      (refined.run ⟨q1217TallyComponents actualT, support⟩).molecule =
                        steps.map nativePiece ∧
                      (original.run (initialState (d := d) N.data)).molecule =
                        steps.map parentPiece ++ CutMolecule.optional
                          (CutComponent.remainderOf N.data.incidence (Finset.univ \ Y)) ∧
                      (∀ i : ℕ, i ≤ steps.length →
                        (refined.run ⟨q1217TallyComponents actualT, support⟩).molecule.take i =
                          (steps.take i).map nativePiece ∧
                        (original.run (initialState (d := d) N.data)).molecule.take i =
                          (steps.take i).map parentPiece) ∧
                      (∀ (i : ℕ) (sa : Finset F.incidence.Atom × Finset F.incidence.Atom),
                        List.get?Internal steps i = some sa →
                        List.get?Internal
                          (refined.run ⟨q1217TallyComponents actualT, support⟩).molecule i =
                          some (nativePiece sa) ∧
                        List.get?Internal
                          (original.run (initialState (d := d) N.data)).molecule i =
                          some (parentPiece sa))) ∧
              let phases : ∀ _ : Leaf frame, CutStaged d (.leaf N.data N.wellFormed) :=
                fun _ => cuttingPhase
              let assembled := leafPhaseWord input frame phases
              Fintype.card (Leaf assembled) = program.subCases ∧
              Fintype.card (Leaf assembled) ≤ 8 ^ source.molecule.data.incidence.atomCount ∧
              ∀ leaf : Leaf assembled,
                assembled.target leaf.1 = N.data ∧
                assembled.trace leaf.1 = trace ∧
                leaf.2.Legal (initialState (d := d) N.data) ∧
                originalCell input assembled leaf =
                  stageMap trace input.full ⁻¹' Branch.cells leaf.2 ∧
                ∃ native : program.Branch,
                  native.Legal initial ∧
                  Branch.cells leaf.2 = readAll ⁻¹' Branch.cells native ∧
                  (goodnessContext input assembled leaf).restriction =
                    (goodnessContext input frame old).restriction ∩
                      (q1217ActualOutputState N.data N.wellFormed Y true d) ⁻¹'
                        Branch.cells native ∧
                  (q1217ActualOutputState N.data N.wellFormed Y true d) ''
                    (goodnessContext input assembled leaf).restriction =
                      (native.run initial).restriction ∧
                  ∃ refined : tree.Branch,
                    native.run initial = refined.run ⟨q1217TallyComponents actualT, support⟩ ∧
                    let e := outputAtomEmbedding N.data N.wellFormed Y true
                    let nativePiece := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
                      (CutComponent.remainderOf F.incidence sa.1).piece sa.2
                    let parentPiece := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
                      (CutComponent.remainderOf N.data.incidence
                        (Finset.univ \ (Y \ sa.1.map e))).piece (sa.2.map e)
                    ∃ steps : List (Finset F.incidence.Atom × Finset F.incidence.Atom),
                      (∀ sa ∈ steps, sa.2 ⊆ sa.1 ∧ sa.2 ≠ ∅) ∧
                      (refined.run ⟨q1217TallyComponents actualT, support⟩).molecule =
                        steps.map nativePiece ∧
                      outputMolecule assembled leaf =
                        List.append (steps.map parentPiece) (CutMolecule.optional
                          (CutComponent.remainderOf N.data.incidence (Finset.univ \ Y))) ∧
                      (∀ i : ℕ, i ≤ steps.length →
                        (refined.run ⟨q1217TallyComponents actualT, support⟩).molecule.take i =
                          (steps.take i).map nativePiece ∧
                        (outputMolecule assembled leaf).take i =
                          (steps.take i).map parentPiece) ∧
                      (∀ (i : ℕ) (sa : Finset F.incidence.Atom × Finset F.incidence.Atom),
                        List.get?Internal steps i = some sa →
                        List.get?Internal
                          (refined.run ⟨q1217TallyComponents actualT, support⟩).molecule i =
                          some (nativePiece sa) ∧
                        List.get?Internal (outputMolecule assembled leaf) i =
                          some (parentPiece sa)) := by
  -- The family membership is not read: the source facts above suffice.
  have _membership := member
  exact c12_recLarge_same_selected_owner_word_of_forests source N trace sourceNoTwo
    one d L K cEight constants input lowest highest clauseB forests gammaPositive
    eightTwo fiveThin sixGrowth sevenGrowth scale tenPower twelvePower rootPayment
    gainSmall rootSmall oneLower tail indices actual

end

end Boltzmann.HardSphere.Proposition97Qualified
