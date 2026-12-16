module

public import Boltzmann.Estimates.Prop97ActualRecLargeMarkedFreeCutProfiles
public import Boltzmann.Estimates.Prop97ActualRecLargeSelectedMarkedTally
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Molecule.Cutting.Prop1218ActualFreePairClassification

/-!
# Replay the same marked tally on its original physical carrier

The actual general free tally is built from the supplied marked tally's
recorded cuts once. Its literal replay keeps the original complement,
Four count and raw 33A credit, and excludes 33B. Fullness supplies genuine
regularity; no raw count is identified with physical goodness.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

noncomputable section
attribute [local instance] Classical.propDecidable

private theorem normal_shapes_no44 (M : RawIncidence)
    {S A : Finset M.Atom}
    (shape : M.PieceIsTwo S A ∨ M.PieceIsThree S A ∨
      M.PieceIsFour S A ∨ M.PieceIsThirtyThree S A) :
    ¬ M.PieceIsFortyFour S A := by
  intro bad
  have pair := M.pieceIsPairOfDegree_of_pieceIsFortyFour bad
  rcases shape with two | three | four | thirty
  · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsTwo two) pair
  · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsThree three) pair
  · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsFour four) pair
  · exact M.false_of_pieceIsPairOfDegree
      (M.pieceIsPairOfDegree_of_pieceIsThirtyThree thirty) pair (by decide)

private theorem free_replay_raw_credit
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (Y : Finset data.incidence.Atom) :
    let F := generalCutOutputData data wf Y true
    let atoms := generalCutOutputAtomEquiv data wf Y true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    ∀ (T : F.incidence.proposition1217Tally) (P : data.incidence.proposition1217Run),
      T.thirtyThreeBCount = 0 → T.fortyFourCount = 0 →
      P.steps = T.steps.map (fun sa =>
        (Finset.univ \ (Y \ sa.1.image decode), sa.2.image decode)) →
      T.toproposition1217Run.thirtyThreeACount ≤ P.thirtyThreeACount ∧
      ∀ sa ∈ P.steps, ¬ data.incidence.PieceIsThirtyThreeB sa.1 sa.2 := by
  intro F atoms decode T P noB no44 steps
  have nativeState (V : Finset F.incidence.Atom) :
      (Finset.univ.filter (fun a => decode a ∉ Y \ V.image decode)) = V := by
    ext a
    have selected : decode a ∈ Y := of_decide_eq_true (atoms a).property
    have injective : Function.Injective decode :=
      fun _ _ same => atoms.injective (Subtype.ext same)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      selected, true_and, not_not, Finset.mem_image, injective.eq_iff, exists_eq_right]
  have nativeNo44 (sa) (member : sa ∈ T.steps) :
      ¬ F.incidence.PieceIsFortyFour sa.1 sa.2 := by
    intro bad
    exact (List.countP_eq_zero.mp no44 sa member) (decide_eq_true bad)
  constructor
  · unfold proposition1217Run.thirtyThreeACount
    rw [steps, List.countP_map]
    apply List.countP_mono_left
    intro sa member counted
    have original := p1218_actual_free_thirtyThreeA data wf regular Y
      (Y \ sa.1.image decode) Finset.sdiff_subset sa.2
    rw [nativeState] at original
    exact decide_eq_true (original (T.piece_subset sa member) (of_decide_eq_true counted))
  · intro sa member bad
    rw [steps] at member
    obtain ⟨native, nativeMember, rfl⟩ := List.mem_map.mp member
    have reflected := p1218_actual_free_thirtyThreeB_reflect data wf regular Y
      (Y \ native.1.image decode) Finset.sdiff_subset native.2
    rw [nativeState] at reflected
    have nativeBad := reflected (T.piece_subset native nativeMember)
      (T.elementary native nativeMember) (nativeNo44 native nativeMember) bad
    exact (List.countP_eq_zero.mp noB native nativeMember) (decide_eq_true nativeBad)

/-- Construct the original run from the SAME supplied marked tally. All
maps and exceptional counters belong to its recorded list; the remaining
complement is retained rather than declared exhausted. -/
theorem q97_actual_marked_free_tally_original_run
    (data : MoleculeData) (wf : data.WellFormed) (full : data.IsFull)
    (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b : data.incidence.Atom, data.incidence.Parent a b →
      (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer data.layers.bounds) {J : Type*}
    (X : J → Finset data.incidence.Atom) :
    let Y := data.incidence.p1211MarkedUnion (R.atomsThinIcc lower upper) X
    let F := (data.toyCutOutput wf Y true).incidence
    let G := generalCutOutputData data wf Y true
    let atoms := generalCutOutputAtomEquiv data wf Y true
    let decode := fun a : G.incidence.Atom => (atoms a).val
    ∀ T : F.proposition1217Tally,
      T.start = Finset.univ → T.thirtyThreeBCount = 0 → T.fortyFourCount = 0 →
      let actualT := q97ActualMarkedGeneralFreeTally data wf R empty ordered lower upper X T
      ∃ P : data.incidence.proposition1217Run,
        P.start = Finset.univ ∧ P.remaining = Finset.univ \ Y ∧
        P.steps = actualT.steps.map (fun sa =>
          (Finset.univ \ (Y \ sa.1.image decode), sa.2.image decode)) ∧
        P.fourCount = T.fourCount ∧
        T.toproposition1217Run.thirtyThreeACount ≤ P.thirtyThreeACount ∧
        (∀ sa ∈ P.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨
          data.incidence.PieceIsThree sa.1 sa.2 ∨ data.incidence.PieceIsFour sa.1 sa.2 ∨
          data.incidence.PieceIsThirtyThree sa.1 sa.2) ∧
        (∀ sa ∈ P.steps, ¬ data.incidence.PieceIsThirtyThreeB sa.1 sa.2) ∧
        (∀ sa ∈ P.steps, ¬ data.incidence.PieceIsFortyFour sa.1 sa.2) ∧
        (∀ sa ∈ P.steps, sa.2 ⊆ Y) := by
  intro Y F G atoms decode T start noB no44 actualT
  have regular := data.incidence.isRegular_of_isFull full
  obtain ⟨mappedStart, _mappedSteps, mappedFour, mappedB, mapped44, mappedA⟩ :=
    q97_actual_marked_general_free_tally_readback data wf R empty ordered lower upper X T
  have actualStart : actualT.start = Finset.univ := by
    rw [mappedStart, start, Finset.map_univ_equiv]
  have actualNoB : actualT.thirtyThreeBCount = 0 := mappedB.trans noB
  have actualNo44 : actualT.fortyFourCount = 0 := mapped44.trans no44
  have normal (sa) (member : sa ∈ actualT.steps) :
      G.incidence.PieceIsTwo sa.1 sa.2 ∨ G.incidence.PieceIsThree sa.1 sa.2 ∨
        G.incidence.PieceIsFour sa.1 sa.2 ∨ G.incidence.PieceIsThirtyThree sa.1 sa.2 := by
    rcases actualT.elementary sa member with two | three | four | pair | bad
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inl four))
    · exact Or.inr (Or.inr (Or.inr pair))
    · exact False.elim ((List.countP_eq_zero.mp actualNo44 sa member) (decide_eq_true bad))
  obtain ⟨P, pStart, remaining, steps, four, shapes, inside⟩ :=
    p1218_actual_free_tally_original_run data wf regular Y actualT actualStart normal
  obtain ⟨credit, originalNoB⟩ :=
    free_replay_raw_credit data wf regular Y actualT P actualNoB actualNo44 steps
  refine ⟨P, pStart, remaining, steps, four.trans mappedFour, ?_, shapes,
    originalNoB, ?_, inside⟩
  · rw [← mappedA]
    exact credit
  · intro sa member
    exact normal_shapes_no44 data.incidence (shapes sa member)

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.HardSphere.Proposition97Qualified

noncomputable section

/-- Select the existing recLarge marked program once, retaining its entire
source packet and its literal original run on the SAME N. The small-bottom
alternative remains available for the separate cyclic-cluster consumer. -/
theorem q97_actual_recLarge_selected_marked_original_run_source
    {parameters : MoleculeData.Definition320Parameters}
    (source : InitialGainMolecule) (N : LabeledMolecule)
    (trace : ODeletionPrefix source.molecule.data N.data)
    (sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (one : AtomLayer source.molecule.data.layers.bounds)
    (d L : ℕ) (K : LayerSelectionConstants) (cEight : ℝ) (constants : CombinationConstants)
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
                  restriction⟩) := by
  intro R bot top X Nz r
  have selected := q97_actual_recLarge_selected_marked_tally_source
    (parameters := parameters) source N trace sourceNoTwo one d L K cEight constants
    lowest highest clauseB forests gammaPositive eightTwo fiveThin sixGrowth sevenGrowth scale
    tenPower twelvePower rootPayment gainSmall rootSmall oneLower tail indices actual
  rcases selected with small | selected
  · exact Or.inl small
  · obtain ⟨thin, plus, valid, lower, strict, plusValid, topBound, forest, split,
      count, markedRun, T, terminal, start, cuts, noB, no44, four, shrink, credit, rawGain,
      physicalCount, operation⟩ := selected
    obtain ⟨P, pStart, remaining, steps, pFour, rawCredit, shapes, pNoB, pNo44, inside⟩ :=
      q97_actual_marked_free_tally_original_run N.data N.wellFormed actual.full R actual.empty
        actual.ordered bot plus X T start noB no44
    refine Or.inr ⟨thin, plus, valid, lower, strict, plusValid, topBound, forest, split,
      count, markedRun, T, terminal, start, cuts, noB, no44, four, shrink, credit, rawGain,
      physicalCount, operation, P, pStart, remaining, steps, pFour, rawCredit, shapes,
      pNoB, pNo44, inside, ?_⟩
    intro W restriction
    have originalOperation := q1217_actual_run_operation W P restriction
    simpa only [pStart, remaining] using originalOperation

end
end Boltzmann.HardSphere
