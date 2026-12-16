module

public import Boltzmann.Estimates.Prop97C12RecLargeMarkedProfileOwners
public import Boltzmann.Estimates.Prop1217ActualTallyOperation
public import Boltzmann.Estimates.Prop1217RefinementTreeComposition
public import Boltzmann.Estimates.Prop97ActualFreeRefinementHistory

/-!
# The same actual Case B owner tree, installed on the original carrier

UNCOMPILED TMP CANDIDATE. Not a registered or installed production module.
Proposed path: Boltzmann/Estimates/Prop97C12RecLargeMarkedProfileProgram.lean.

Call Owners once; retain its complete per-branch owner/charge/partition packet.
Prepend only the cuts recorded by that same transported tally to that same
returned tree. The existing supplied-program transport supplies one original
phase, literal native/refined run equality, cells, cuts, and the original
complement. No old physical Word or UP program is appended and run again.
No OriginalPhase, OriginalGood or TwoGood existential selector is called.
This does not yet assemble a whole Word or prove the final TwoGood payment.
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

/-- Supply the actual original phase for the SAME tree returned by Owners,
without changing its original support, gain, charges or full owner partition. -/
theorem c12_recLarge_actual_marked_same_tally_owner_program
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (one : AtomLayer M.data.layers.bounds)
    (indices : ∀ layer : AtomLayer N.data.layers.bounds,
      (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ)
    (plus : ThinLayer N.data.layers.bounds)
    (sourceFull : M.data.IsFull)
    (sourceNoTwo : M.data.incidence.NoTwoOvSegments)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (L : ℕ) (lowest : M.data.layers.bounds.ellLo = 1)
    (highest : M.data.layers.bounds.ellHi ≤ L) :
    let R := actualGlobalThinRefinement N.data N.wellFormed indices
    let empty : R.deleted = ∅ := rfl
    let bot : ThinLayer N.data.layers.bounds := ⟨AtomLayer.cast trace.bounds_eq one, 0⟩
    let X := fun cluster : {cluster : M.data.ExactLayerCluster one //
      0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed one cluster} =>
        q97ActualRecLargeCyclicSeed M N trace one cluster.val
    ∀ ordered : ∀ a b : N.data.incidence.Atom, N.data.incidence.Parent a b →
      (R.thinLayer b).Le (R.thinLayer a),
    let Y := N.data.incidence.p1211MarkedUnion (R.atomsThinIcc bot plus) X
    let toy := (N.data.toyCutOutput N.wellFormed Y true).incidence
    let F := generalCutOutputData N.data N.wellFormed Y true
    ∀ T : toy.proposition1217Tally, T.start = Finset.univ →
      let actualT := q97ActualMarkedGeneralFreeTally N.data N.wellFormed R empty
        ordered bot plus X T
      ∀ (d : ℕ) (D : N.data.incidence.SplittingData d),
      let nativeD := p1218_actual_output_splittingData N.data N.wellFormed Y true D
      ∀ (support : Set (Definition94Variables d F.incidence))
        (gain : InitialGainSet F)
        (_phase : ∀ z ∈ support, ∀ e f,
          F.incidence.SameMaximalOvSegment e f → z.1 e = z.1 f)
        (_monotone : TimeMonotone F.incidence support),
      let ctx : GoodnessContext d F.incidence :=
        ⟨nativeD.eps, support, F.links, F.layers⟩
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
          q97ActualProfileOwnerFamily N.data N.wellFormed Y D nativeD.eps gain output ∧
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
              N.data.incidence.ActualUniformStrongPairPorts D originalCell pr.1 pr.2) ∧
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
            (trace.target_isFull sourceFull)
        program.subCases = tree.subCases ∧ SplitCertified program ∧
        (∀ native : program.Branch, native.Legal initial ∧
          ∃ refined : tree.Branch,
            native.run initial = refined.run ⟨q1217TallyComponents actualT, support⟩) ∧
        ∃ cuttingPhase : CutStaged d (.leaf N.data N.wellFormed),
          (CutStaged.normalize cuttingPhase).subCases = program.subCases ∧
          (CutStaged.normalize cuttingPhase).subCases ≤ 8 ^ N.data.incidence.atomCount ∧
          SplitCertified (CutStaged.normalize cuttingPhase) ∧
          ∀ original : (CutStaged.normalize cuttingPhase).Branch,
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
                      some (parentPiece sa)) := by
  intro R empty bot X ordered Y toy F T start actualT d D nativeD support gain phase monotone ctx
  obtain ⟨tree, cost, certified, outputs⟩ :=
    c12_recLarge_actual_marked_same_tally_full_owner_partition M N trace one indices plus
      sourceFull sourceNoTwo sourceForests L lowest highest ordered T start d D
      support gain phase monotone
  refine ⟨tree, cost, certified, outputs, ?_⟩
  intro tallyTree program initial readAll
  obtain ⟨mappedStart, _mappedSteps, _mappedFour, _mappedB, _mapped44, _mappedA⟩ :=
    q97_actual_marked_general_free_tally_readback N.data N.wellFormed R empty ordered
      bot plus X T
  have actualStart : actualT.start = Finset.univ := by
    rw [mappedStart, start, Finset.map_univ_equiv]
  obtain ⟨cutting, _tallyCases, tallyLegal, tallyRun⟩ :=
    q1217_actual_tally_operation (Definition94Variables d F.incidence) actualT support
  rw [actualStart] at tallyLegal tallyRun
  have designated (branch : tallyTree.Branch) :
      branch = OperationTree.branchOfCuts F.incidence (Definition94Variables d F.incidence)
        (actualT.steps.map Prod.snd) 0 :=
    (ActualProfileCutTree.P818.eq_cuttingBranch tallyTree cutting branch).trans
      (ActualProfileCutTree.P818.eq_cuttingBranch tallyTree cutting
        (OperationTree.branchOfCuts F.incidence (Definition94Variables d F.incidence)
          (actualT.steps.map Prod.snd) 0)).symm
  have decode (native : program.Branch) :
      ∃ refined : tree.Branch,
        native.run initial = refined.run ⟨q1217TallyComponents actualT, support⟩ ∧
        native.Legal initial := by
    obtain ⟨before, refined, same, legal⟩ :=
      q1217_refinement_tree_compose_decode tallyTree (fun _ => tree) native initial
    rw [designated before] at same legal
    have refinedLegal : refined.Legal ⟨q1217TallyComponents actualT, support⟩ :=
      (outputs refined).1
    refine ⟨refined, ?_, legal.mpr ⟨tallyLegal, ?_⟩⟩
    · rw [tallyRun] at same
      exact same
    · rw [tallyRun]
      exact refinedLegal
  have prefixFacts (cuts : List (Finset F.incidence.Atom)) (index : ℕ) :
      SplitCertified (q1217RefinementTreeCompose
        (OperationTree.ofCuts F.incidence (Definition94Variables d F.incidence) cuts index)
        (fun _ => tree)) ∧
      (q1217RefinementTreeCompose
        (OperationTree.ofCuts F.incidence (Definition94Variables d F.incidence) cuts index)
        (fun _ => tree)).subCases = tree.subCases := by
    induction cuts generalizing index with
    | nil => exact ⟨certified, rfl⟩
    | cons _ _ ih => exact ih (index + 1)
  have programCertified : SplitCertified program := (prefixFacts _ 0).1
  have programCases : program.subCases = tree.subCases := (prefixFacts _ 0).2
  have programLegal : ∀ native : program.Branch, native.Legal initial :=
    fun native => (decode native).choose_spec.2
  refine ⟨programCases, programCertified, ?_, ?_⟩
  · intro native
    obtain ⟨refined, same, legal⟩ := decode native
    exact ⟨legal, refined, same⟩
  · obtain ⟨cuttingPhase, casesEq, phaseCertified, branches⟩ :=
      actual_free_program_staged_transport N.data N.wellFormed
        (trace.target_isFull sourceFull) Y d support program programCertified programLegal
    refine ⟨cuttingPhase, casesEq, (casesEq.trans programCases).le.trans cost,
      phaseCertified, ?_⟩
    intro original
    obtain ⟨legal, native, nativeLegal, cells, cuts⟩ := branches original
    obtain ⟨refined, same, _sameLegal⟩ := decode native
    refine ⟨legal, native, nativeLegal, cells, cuts, refined, same, ?_⟩
    intro e nativePiece parentPiece
    obtain ⟨steps, valid, nativePieces, parentPieces, prefixRead, indexRead⟩ :=
      actual_free_refinement_history N.data N.wellFormed Y native support nativeLegal
    have refinedPieces :
        (refined.run ⟨q1217TallyComponents actualT, support⟩).molecule =
          steps.map nativePiece := by
      rw [← same]
      exact nativePieces
    have originalPieces : (original.run (initialState (d := d) N.data)).molecule =
        steps.map parentPiece ++ CutMolecule.optional
          (CutComponent.remainderOf N.data.incidence (Finset.univ \ Y)) := by
      rw [OperationTree.P818.Branch.run_molecule, cuts]
      exact parentPieces
    refine ⟨steps, valid, refinedPieces, originalPieces, ?_, ?_⟩
    · intro i bound
      constructor
      · rw [← same]
        exact (prefixRead i bound).1
      · rw [OperationTree.P818.Branch.run_molecule, cuts]
        exact (prefixRead i bound).2
    · intro i sa atStep
      constructor
      · rw [← same]
        exact (indexRead i sa atStep).1
      · rw [OperationTree.P818.Branch.run_molecule, cuts]
        exact (indexRead i sa atStep).2

end

end Boltzmann.HardSphere.Proposition97Qualified
