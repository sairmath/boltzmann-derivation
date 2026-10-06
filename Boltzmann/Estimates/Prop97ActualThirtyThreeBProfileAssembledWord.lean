module

public import Boltzmann.Estimates.Prop97ActualThirtyThreeBProfileWord
public import Boltzmann.Estimates.Prop97WordRealization
public import Boltzmann.Estimates.Prop97QualifiedGainLedger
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
public import Boltzmann.Estimates.Prop97ActualThirtyThreeBLowerNoWeakSourceClauses

/-!
All actual classifier codes are first branches of one word. Each produced
code retains its selected phase and execution packet; a code with empty
qualified cell keeps a literal leaf and an explicit emptiness certificate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open Proposition97Qualified
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- The complete produced source certificate at this exact already chosen phase. -/
def q97ActualNonweakProfileProducedAtPhase
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (gain : InitialGainSet M.data) (trace : ODeletionPrefix M.data N.data)
    (R : N.data.layers.Refinement) {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel) (full : N.data.IsFull)
    (lowerLayer : ThinLayer N.data.layers.bounds) {d : ℕ}
    (originalD : M.data.incidence.SplittingData d)
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) .error d originalD.eps)
    (cTwo cThree cFour : ℝ)
    (code : Fin (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace
      (R.atomsThinIcc lowerLayer sel.zetaU) originalD).numCases)
    (phase : CutStaged d (.leaf N.data N.wellFormed)) : Prop :=
    let presentations := input.presentations
    let D := q1218_actual_prefix_splittingData trace originalD
    let Y := proposition1213Y R N.wellFormed.bondOrientation (q1213BoundaryLines N sel.boundary)
      sel.lineSet (some lowerLayer) sel.zetaU
    let originalV := N.data.incidence.definition1214LayerV N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    let G := N.data.incidence.definition1214LayerG N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    let A := R.atomsThinIcc lowerLayer sel.zetaU
    let band := generalCutOutputData N.data N.wellFormed A true
    let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
    let ports := generalCutOutputPortEquiv N.data N.wellFormed A true
    let bandD := p1218_actual_output_splittingData N.data N.wellFormed A true D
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
        ∃ reference : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
          reference ∈ qualified ∧ splitting.Part code reference ∧
          ∃ (prefixRun : band.incidence.proposition1217Run)
              (tail complete : band.incidence.proposition1217Tally),
            prefixRun.start = Finset.univ ∧ tail.start = prefixRun.remaining ∧
            complete.start = Finset.univ ∧ complete.steps = prefixRun.steps ++ tail.steps ∧
            complete.fourCount = prefixRun.fourCount + tail.fourCount ∧
            (prefixRun.fourCount : ℝ) ≤ 20 * K.cFive⁻¹ * (lower.rhoThird : ℝ) ∧
            (∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom,
              sa ∈ prefixRun.steps →
              band.incidence.PieceIsTwo sa.1 sa.2 ∨ band.incidence.PieceIsThree sa.1 sa.2 ∨
              band.incidence.PieceIsFour sa.1 sa.2 ∨ band.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
            complete.fortyFourCount = 0 ∧
            let referenceD := q1217PhysicalStateData originalD reference
            let referencePrefixD := q1218_actual_prefix_splittingData trace referenceD
            let referenceBandD := p1218_actual_output_splittingData N.data N.wellFormed A true
              referencePrefixD
            let referenceActual := q1217_actual_tally_splittingData referenceBandD complete
            (((∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom,
              sa ∈ complete.steps → band.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
                band.incidence.IsGoodPiece sa.1 sa.2 referenceActual) ∧
            ((cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)) * (lower.rhoThird : ℝ) ≤
                proposition1217Gain d complete.toproposition1217Run.thirtyThreeACount
                  complete.fourCount ∨
              (complete.fourCount : ℝ) ≤
                (3 * cTwo⁻¹ + 3 * cThree⁻¹ + 40 * K.cFive⁻¹ +
                  upsilon d ^ (2 : ℕ) / 1000000) * (lower.rhoThird : ℝ)) ∧
            referenceActual.eps = originalD.eps ∧
            (∀ atom : band.incidence.Atom,
              referenceActual.t atom =
                reference.2 (trace.retainedAtomEmbedding (atoms atom).val)) ∧
            (∀ atom : band.incidence.Atom,
              referenceActual.layer atom =
                originalD.layer (trace.retainedAtomEmbedding (atoms atom).val)) ∧
            (∀ edge : band.incidence.Edge, (referenceActual.x edge, referenceActual.v edge) =
              p1218_actual_output_phase_reader N.data N.wellFormed A true d
                (fun edge => (referencePrefixD.x edge, referencePrefixD.v edge)) edge) ∧
            (∀ port : band.incidence.Port,
              (referenceActual.x (band.incidence.portEdge port),
                referenceActual.v (band.incidence.portEdge port)) =
                reference.1 (M.data.incidence.portEdge
                  (q1218_actual_prefix_portEmbedding trace (ports port).val))) ∧
            referenceActual.initialLink = referenceBandD.initialLink ∧
            (∀ B C : Finset band.incidence.Atom, referenceActual.precedesCut B C ↔
              band.incidence.CutPrecedes (q1217StepsCutTree band.incidence complete.steps) B C) ∧
            (∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom,
              sa ∈ complete.steps → ∀ port : band.incidence.Port,
                referenceActual.freeEndOrBondIn sa.2 port ↔
                  band.incidence.portAtom port ∈ sa.2 ∧
                  (band.incidence.piecePortForm sa.1 sa.2 port = .bond ∨
                    band.incidence.piecePortForm sa.1 sa.2 port = .nonemptyEnd .free)) ∧
            (∀ (W : Type) (restriction : Set W),
              let tree := OperationTree.ofCuts band.incidence W (complete.steps.map Prod.snd) 0
              let branch := OperationTree.branchOfCuts band.incidence W (complete.steps.map Prod.snd) 0
              let state : OperationTree.State band.incidence W :=
                ⟨CutMolecule.optional (CutComponent.remainderOf band.incidence Finset.univ), restriction⟩
              tree.IsCuttingSequence ∧ tree.subCases = 1 ∧ branch.Legal state ∧
                branch.run state = ⟨q1217TallyComponents complete, restriction⟩) ∧
            (let physical := q1217_actual_tally_splittingData bandD complete;
              physical.eps = bandD.eps ∧ physical.x = bandD.x ∧ physical.v = bandD.v ∧
                physical.t = bandD.t ∧ physical.initialLink = bandD.initialLink ∧
                  physical.layer = bandD.layer) ∧
            (∀ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
              splitting.Part code state →
              ∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom,
                sa ∈ complete.steps → band.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
                  (∀ a : band.incidence.Atom, a ∈ sa.2 →
                    ¬ band.incidence.definition1216WeaklyDegenerateAtom
                      (q1217_actual_tally_splittingData
                        (q1217PhysicalStateData bandD (bandReader state)) complete) a) ∧
                  (∀ a : band.incidence.Atom, a ∈ sa.2 →
                    ∀ b : band.incidence.Atom, b ∈ sa.2 →
                      ¬ band.incidence.definition1216WeaklyDegeneratePair
                        (q1217_actual_tally_splittingData
                          (q1217PhysicalStateData bandD (bandReader state)) complete) a b))) ∧
            (∀ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
              splitting.Part code state →
              ∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom,
                sa ∈ complete.steps → band.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
                  ∃ L : Finset band.incidence.Atom, sa.2 ⊆ L ∧
                    ∃ pointD : band.incidence.SplittingData d,
                      pointD = q1217_actual_tally_splittingData
                        (q1217PhysicalStateData bandD (bandReader state)) complete ∧
                      pointD.eps = originalD.eps ∧
                      (∀ edge : band.incidence.Edge,
                        pointD.v edge = ((bandReader state).1 edge).2) ∧
                      pointD.t = (bandReader state).2 ∧
                      band.incidence.definition1216WeakDegeneracyCount pointD L = 0)) ∧
            (let profileCell : Set (Definition73RealAssociatedVariables d M.data.incidence) :=
               (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full) ⁻¹'
                 {state | splitting.Part code state}
             ∃ cellMeasurable : MeasurableSet profileCell,
               (CutStaged.normalize phase).subCases ≤ 8 ^ Fintype.card band.incidence.Atom ∧
               Nonempty (q97ActualNonweakProfileExecutionPacket N full R sel.zetaU A D input.tau code
                 (q1217ActualOutputGain N.data N.wellFormed A
                   (q1218ActualInitialGain trace gain) true) complete phase parameters.L) ∧
               let word := actualNonweakProfileCellWord gain d trace profileCell cellMeasurable phase
               (∀ leaf : Leaf word, leaf.2.Legal (initialState (word.target leaf.1))) ∧
               ∀ leaf : Leaf word, ∀ X ∈ outputMolecule word leaf,
                 X.IsThirtyThreeB →
                 ∀ point ∈ (goodnessContext input word leaf).restriction,
                   ∃ L : Finset (word.target leaf.1).incidence.Atom, X.atoms ⊆ L ∧
                     ∃ pointD : (word.target leaf.1).incidence.SplittingData d,
                       pointD.eps = originalD.eps ∧
                       (∀ edge, pointD.v edge = (point.1 edge).2) ∧ pointD.t = point.2 ∧
                       (word.target leaf.1).incidence.definition1216WeakDegeneracyCount pointD L = 0)

/-- The same produced phase retains its unconditional reference union gain
and exact complete owner family, for a genuine independent factor family. -/
def q97ActualNonweakProfileProducedAtPhaseWithOwners
    {parameters : MoleculeData.Definition320Parameters} {factorFamily : Family}
    (M N : LabeledMolecule)
    (gain : InitialGainSet M.data) (trace : ODeletionPrefix M.data N.data)
    (R : N.data.layers.Refinement) {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel) (full : N.data.IsFull)
    (lowerLayer : ThinLayer N.data.layers.bounds) {d : ℕ}
    (originalD : M.data.incidence.SplittingData d)
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) factorFamily d originalD.eps)
    (cTwo cThree cFour : ℝ)
    (code : Fin (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace
      (R.atomsThinIcc lowerLayer sel.zetaU) originalD).numCases)
    (phase : CutStaged d (.leaf N.data N.wellFormed)) : Prop :=
    let presentations := input.presentations
    let D := q1218_actual_prefix_splittingData trace originalD
    let Y := proposition1213Y R N.wellFormed.bondOrientation (q1213BoundaryLines N sel.boundary)
      sel.lineSet (some lowerLayer) sel.zetaU
    let originalV := N.data.incidence.definition1214LayerV N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    let G := N.data.incidence.definition1214LayerG N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    let A := R.atomsThinIcc lowerLayer sel.zetaU
    let band := generalCutOutputData N.data N.wellFormed A true
    let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
    let ports := generalCutOutputPortEquiv N.data N.wellFormed A true
    let bandD := p1218_actual_output_splittingData N.data N.wellFormed A true D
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
        ∃ reference : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
          reference ∈ qualified ∧ splitting.Part code reference ∧
          ∃ (prefixRun : band.incidence.proposition1217Run)
              (tail complete : band.incidence.proposition1217Tally),
            prefixRun.start = Finset.univ ∧ tail.start = prefixRun.remaining ∧
            complete.start = Finset.univ ∧ complete.steps = prefixRun.steps ++ tail.steps ∧
            complete.fourCount = prefixRun.fourCount + tail.fourCount ∧
            (prefixRun.fourCount : ℝ) ≤ 20 * K.cFive⁻¹ * (lower.rhoThird : ℝ) ∧
            (∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom,
              sa ∈ prefixRun.steps →
              band.incidence.PieceIsTwo sa.1 sa.2 ∨ band.incidence.PieceIsThree sa.1 sa.2 ∨
              band.incidence.PieceIsFour sa.1 sa.2 ∨ band.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
            complete.fortyFourCount = 0 ∧
            let referenceD := q1217PhysicalStateData originalD reference
            let referencePrefixD := q1218_actual_prefix_splittingData trace referenceD
            let referenceBandD := p1218_actual_output_splittingData N.data N.wellFormed A true
              referencePrefixD
            let referenceActual := q1217_actual_tally_splittingData referenceBandD complete
            (((∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom,
              sa ∈ complete.steps → band.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
                band.incidence.IsGoodPiece sa.1 sa.2 referenceActual) ∧
            ((cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)) * (lower.rhoThird : ℝ) ≤
              proposition1217Gain d
                (complete.steps.countP (fun sa => decide
                  (band.incidence.IsGoodPiece sa.1 sa.2 referenceActual ∨
                    band.incidence.PieceIsThirtyThreeA sa.1 sa.2))) complete.fourCount) ∧
            ((cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)) * (lower.rhoThird : ℝ) ≤
                proposition1217Gain d complete.toproposition1217Run.thirtyThreeACount
                  complete.fourCount ∨
              (complete.fourCount : ℝ) ≤
                (3 * cTwo⁻¹ + 3 * cThree⁻¹ + 40 * K.cFive⁻¹ +
                  upsilon d ^ (2 : ℕ) / 1000000) * (lower.rhoThird : ℝ)) ∧
            referenceActual.eps = originalD.eps ∧
            (∀ atom : band.incidence.Atom,
              referenceActual.t atom =
                reference.2 (trace.retainedAtomEmbedding (atoms atom).val)) ∧
            (∀ atom : band.incidence.Atom,
              referenceActual.layer atom =
                originalD.layer (trace.retainedAtomEmbedding (atoms atom).val)) ∧
            (∀ edge : band.incidence.Edge, (referenceActual.x edge, referenceActual.v edge) =
              p1218_actual_output_phase_reader N.data N.wellFormed A true d
                (fun edge => (referencePrefixD.x edge, referencePrefixD.v edge)) edge) ∧
            (∀ port : band.incidence.Port,
              (referenceActual.x (band.incidence.portEdge port),
                referenceActual.v (band.incidence.portEdge port)) =
                reference.1 (M.data.incidence.portEdge
                  (q1218_actual_prefix_portEmbedding trace (ports port).val))) ∧
            referenceActual.initialLink = referenceBandD.initialLink ∧
            (∀ B C : Finset band.incidence.Atom, referenceActual.precedesCut B C ↔
              band.incidence.CutPrecedes (q1217StepsCutTree band.incidence complete.steps) B C) ∧
            (∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom,
              sa ∈ complete.steps → ∀ port : band.incidence.Port,
                referenceActual.freeEndOrBondIn sa.2 port ↔
                  band.incidence.portAtom port ∈ sa.2 ∧
                  (band.incidence.piecePortForm sa.1 sa.2 port = .bond ∨
                    band.incidence.piecePortForm sa.1 sa.2 port = .nonemptyEnd .free)) ∧
            (∀ (W : Type) (restriction : Set W),
              let tree := OperationTree.ofCuts band.incidence W (complete.steps.map Prod.snd) 0
              let branch := OperationTree.branchOfCuts band.incidence W (complete.steps.map Prod.snd) 0
              let state : OperationTree.State band.incidence W :=
                ⟨CutMolecule.optional (CutComponent.remainderOf band.incidence Finset.univ), restriction⟩
              tree.IsCuttingSequence ∧ tree.subCases = 1 ∧ branch.Legal state ∧
                branch.run state = ⟨q1217TallyComponents complete, restriction⟩) ∧
            (let physical := q1217_actual_tally_splittingData bandD complete;
              physical.eps = bandD.eps ∧ physical.x = bandD.x ∧ physical.v = bandD.v ∧
                physical.t = bandD.t ∧ physical.initialLink = bandD.initialLink ∧
                  physical.layer = bandD.layer) ∧
            (∀ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
              splitting.Part code state →
              ∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom,
                sa ∈ complete.steps → band.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
                  (∀ a : band.incidence.Atom, a ∈ sa.2 →
                    ¬ band.incidence.definition1216WeaklyDegenerateAtom
                      (q1217_actual_tally_splittingData
                        (q1217PhysicalStateData bandD (bandReader state)) complete) a) ∧
                  (∀ a : band.incidence.Atom, a ∈ sa.2 →
                    ∀ b : band.incidence.Atom, b ∈ sa.2 →
                      ¬ band.incidence.definition1216WeaklyDegeneratePair
                        (q1217_actual_tally_splittingData
                          (q1217PhysicalStateData bandD (bandReader state)) complete) a b))) ∧
            (∀ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
              splitting.Part code state →
              ∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom,
                sa ∈ complete.steps → band.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
                  ∃ L : Finset band.incidence.Atom, sa.2 ⊆ L ∧
                    ∃ pointD : band.incidence.SplittingData d,
                      pointD = q1217_actual_tally_splittingData
                        (q1217PhysicalStateData bandD (bandReader state)) complete ∧
                      pointD.eps = originalD.eps ∧
                      (∀ edge : band.incidence.Edge,
                        pointD.v edge = ((bandReader state).1 edge).2) ∧
                      pointD.t = (bandReader state).2 ∧
                      band.incidence.definition1216WeakDegeneracyCount pointD L = 0)) ∧
            (let profileCell : Set (Definition73RealAssociatedVariables d M.data.incidence) :=
               (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full) ⁻¹'
                 {state | splitting.Part code state}
             ∃ cellMeasurable : MeasurableSet profileCell,
               (CutStaged.normalize phase).subCases ≤ 8 ^ Fintype.card band.incidence.Atom ∧
               Nonempty (q97ActualNonweakProfileExecutionPacketWithOwners N full R sel.zetaU A D input.tau code
                 (q1217ActualOutputGain N.data N.wellFormed A
                   (q1218ActualInitialGain trace gain) true) complete phase parameters.L) ∧
               let word := actualNonweakProfileCellWord gain d trace profileCell cellMeasurable phase
               (∀ leaf : Leaf word, leaf.2.Legal (initialState (word.target leaf.1))) ∧
               ∀ leaf : Leaf word, ∀ X ∈ outputMolecule word leaf,
                 X.IsThirtyThreeB →
                 ∀ point ∈ (goodnessContext input word leaf).restriction,
                   ∃ L : Finset (word.target leaf.1).incidence.Atom, X.atoms ⊆ L ∧
                     ∃ pointD : (word.target leaf.1).incidence.SplittingData d,
                       pointD.eps = originalD.eps ∧
                       (∀ edge, pointD.v edge = (point.1 edge).2) ∧ pointD.t = point.2 ∧
                       (word.target leaf.1).incidence.definition1216WeakDegeneracyCount pointD L = 0)


private theorem produced_with_owners_legacy_projection
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (gain : InitialGainSet M.data) (trace : ODeletionPrefix M.data N.data)
    (R : N.data.layers.Refinement) {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel) (full : N.data.IsFull)
    (lowerLayer : ThinLayer N.data.layers.bounds) {d : ℕ}
    (originalD : M.data.incidence.SplittingData d)
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) .error d originalD.eps)
    (cTwo cThree cFour : ℝ)
    (code : Fin (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace
      (R.atomsThinIcc lowerLayer sel.zetaU) originalD).numCases)
    (phase : CutStaged d (.leaf N.data N.wellFormed))
    (produced : q97ActualNonweakProfileProducedAtPhaseWithOwners M N gain trace R sel lower full
      lowerLayer originalD input cTwo cThree cFour code phase) :
    q97ActualNonweakProfileProducedAtPhase M N gain trace R sel lower full lowerLayer
      originalD input cTwo cThree cFour code phase := by
  dsimp only [q97ActualNonweakProfileProducedAtPhaseWithOwners] at produced
  dsimp only [q97ActualNonweakProfileProducedAtPhase]
  obtain ⟨reference, qualifiedReference, referencePart, prefixRun, tail, complete,
    prefixStart, tailStart, completeStart, steps, four, prefixFour, prefixShapes, no44,
    originalPacket⟩ := produced
  refine ⟨reference, qualifiedReference, referencePart, prefixRun, tail, complete,
    prefixStart, tailStart, completeStart, steps, four, prefixFour, prefixShapes, no44, ?_⟩

  rcases originalPacket with ⟨⟨⟨goodB, _unionGain, rest⟩, noWeak⟩, phasePacket⟩
  refine ⟨⟨⟨goodB, rest⟩, noWeak⟩, ?_⟩

  obtain ⟨measurableCell, bound, rich, wordPacket⟩ := phasePacket
  obtain ⟨rich⟩ := rich
  exact ⟨measurableCell, bound, ⟨rich.execution⟩, wordPacket⟩

private def profileRegistrySplit {M : MoleculeData} {d : ℕ}
    (full : M.IsFull)
    (splitting : Splitting (Definition73AllEdgeRealAssociatedVariables d M.incidence)) :
    OperationTree M.incidence (Definition73RealAssociatedVariables d M.incidence) :=
  .split splitting.numCases (fun code =>
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full) ⁻¹'
      {state | splitting.Part code state}) (fun _ => .leaf)

private theorem profileRegistrySplit_certified {M : MoleculeData} {d : ℕ}
    (full : M.IsFull)
    (splitting : Splitting (Definition73AllEdgeRealAssociatedVariables d M.incidence))
    (measurable : ∀ code, MeasurableSet {state | splitting.Part code state}) :
    SplitCertified (profileRegistrySplit full splitting) := by
  refine ⟨?_, ?_, fun _ => True.intro⟩
  · intro state
    refine ⟨splitting.subCase
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full state), rfl, ?_⟩
    intro code member
    exact member.symm
  · intro code
    exact (measurable code).preimage
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).measurable

/-- One actual first split contains every profile code; each code executes
its own retained phase on the same target and actual O-prefix. -/
def actualNonweakProfileAssembledWord {M N : LabeledMolecule}
    (gain : InitialGainSet M.data) {d : ℕ} (full : M.data.IsFull)
    (trace : ODeletionPrefix M.data N.data)
    (splitting : Splitting (Definition73AllEdgeRealAssociatedVariables d M.data.incidence))
    (measurable : ∀ code, MeasurableSet {state | splitting.Part code state})
    (phases : Fin splitting.numCases → CutStaged d (.leaf N.data N.wellFormed)) :
    Word (⟨M, gain⟩ : InitialGainMolecule) d where
  preSplit := profileRegistrySplit full splitting
  preSplit_noCut := fun _ => True.intro
  preSplit_certified := profileRegistrySplit_certified full splitting measurable
  target _ := N.data
  trace _ := trace
  tree first := match first with | .split code .leaf => CutStaged.normalize (phases code)
  tree_certified first := by
    cases first with
    | split code rest => cases rest; exact CutStaged.splitCertified_normalize (phases code)

/-- The branch at an actual code is the actual branch of its retained phase. -/
def actualNonweakProfileAssembledLeaf {M N : LabeledMolecule}
    (gain : InitialGainSet M.data) {d : ℕ} (full : M.data.IsFull)
    (trace : ODeletionPrefix M.data N.data)
    (splitting : Splitting (Definition73AllEdgeRealAssociatedVariables d M.data.incidence))
    (measurable : ∀ code, MeasurableSet {state | splitting.Part code state})
    (phases : Fin splitting.numCases → CutStaged d (.leaf N.data N.wellFormed))
    (code : Fin splitting.numCases) (branch : (CutStaged.normalize (phases code)).Branch) :
    Leaf (actualNonweakProfileAssembledWord gain full trace splitting measurable phases) :=
  ⟨.split code .leaf, branch⟩

private theorem assembledWord_legal {M N : LabeledMolecule}
    (gain : InitialGainSet M.data) {d : ℕ} (full : M.data.IsFull)
    (trace : ODeletionPrefix M.data N.data)
    (splitting : Splitting (Definition73AllEdgeRealAssociatedVariables d M.data.incidence))
    (measurable : ∀ code, MeasurableSet {state | splitting.Part code state})
    (phases : Fin splitting.numCases → CutStaged d (.leaf N.data N.wellFormed))
    (legal : ∀ code, ∀ branch : (CutStaged.normalize (phases code)).Branch,
      branch.Legal (initialState (d := d) N.data)) :
    ∀ leaf : Leaf (actualNonweakProfileAssembledWord gain full trace splitting measurable phases),
      leaf.2.Legal (initialState
        ((actualNonweakProfileAssembledWord gain full trace splitting measurable phases).target leaf.1)) := by
  rintro ⟨first, second⟩
  cases first with
  | split code rest => cases rest; exact legal code second

private theorem assembledWord_card_le {M N : LabeledMolecule}
    (gain : InitialGainSet M.data) {d : ℕ} (full : M.data.IsFull)
    (trace : ODeletionPrefix M.data N.data)
    (splitting : Splitting (Definition73AllEdgeRealAssociatedVariables d M.data.incidence))
    (measurable : ∀ code, MeasurableSet {state | splitting.Part code state})
    (phases : Fin splitting.numCases → CutStaged d (.leaf N.data N.wellFormed))
    (bound : ℕ) (phaseBound : ∀ code, (CutStaged.normalize (phases code)).subCases ≤ bound) :
    Fintype.card (Leaf (actualNonweakProfileAssembledWord gain full trace splitting measurable phases)) ≤
      splitting.numCases * bound := by
  rw [Proposition97Blueprint.card_leaf_eq_sum]
  calc
    _ ≤ ∑ _first : (actualNonweakProfileAssembledWord gain full trace splitting measurable phases).preSplit.Branch,
        bound := by
      apply Finset.sum_le_sum
      intro first _member
      cases first with
      | split code rest => cases rest; rw [card_branch]; exact phaseBound code
    _ = splitting.numCases * bound := by
      have splitCases : (profileRegistrySplit full splitting).subCases = splitting.numCases := by
        simp only [profileRegistrySplit, OperationTree.subCases, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      simp only [Finset.sum_const, Finset.card_univ, card_branch, smul_eq_mul]
      exact congrArg (fun n : ℕ => n * bound) splitCases

private theorem assembledLeaf_cell_inside {M N : LabeledMolecule} {factorFamily : Family}
    (gain : InitialGainSet M.data) {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) factorFamily d epsilon)
    (trace : ODeletionPrefix M.data N.data)
    (splitting : Splitting (Definition73AllEdgeRealAssociatedVariables d M.data.incidence))
    (measurable : ∀ code, MeasurableSet {state | splitting.Part code state})
    (phases : Fin splitting.numCases → CutStaged d (.leaf N.data N.wellFormed))
    (code : Fin splitting.numCases) (branch : (CutStaged.normalize (phases code)).Branch) :
    originalCell input
      (actualNonweakProfileAssembledWord gain input.full trace splitting measurable phases)
      (actualNonweakProfileAssembledLeaf gain input.full trace splitting measurable phases code branch) ⊆
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full) ⁻¹'
        {state | splitting.Part code state} := by
  intro state inside
  exact inside.1.1

private theorem actual_band_atom_count_le (M N : LabeledMolecule)
    (trace : ODeletionPrefix M.data N.data) (A : Finset N.data.incidence.Atom) :
    (generalCutOutputData N.data N.wellFormed A true).incidence.atomCount ≤
      M.data.incidence.atomCount := by
  let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
  let embedding : (generalCutOutputData N.data N.wellFormed A true).incidence.Atom →
      M.data.incidence.Atom := fun atom => trace.retainedAtomEmbedding (atoms atom).val
  have injective : Function.Injective embedding := by
    intro first second same
    apply atoms.injective
    apply Subtype.ext
    exact trace.retainedAtomEmbedding.injective same
  simpa only [Identity.card] using Fintype.card_le_of_injective embedding injective

/-- Assemble all actual profile codes after one enriched producer call.
Empty qualified codes retain a literal leaf with an explicit cell certificate.
The true total word fee is paid without a binary complement per code. -/
theorem q97_actual_thirtyThreeB_profile_assembled_word_with_owners_of_source_clauses
    {parameters : MoleculeData.Definition320Parameters} {factorFamily : Family}
    (M N : LabeledMolecule)
    (gain : InitialGainSet M.data)
    (sourceLowest : M.data.layers.bounds.ellLo = 1)
    (sourceClauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (sourceLayerCap : M.data.layers.bounds.ellHi ≤ parameters.L)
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
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) factorFamily d originalD.eps)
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
          q97ActualNonweakProfileProducedAtPhaseWithOwners M N gain trace R sel lower full lowerLayer
            originalD input cTwo cThree cFour code (phases code)) ∧
        let word := actualNonweakProfileAssembledWord gain input.full trace splitting
          partMeasurable phases
        Fintype.card (Leaf word) ≤ 256 ^ M.data.incidence.atomCount ∧
        (∀ leaf : Leaf word, leaf.2.Legal (initialState (word.target leaf.1))) ∧
        (∀ leaf : Leaf word, GainPaidOnce (epsilon := originalD.eps) word leaf) ∧
        ∀ code : Fin splitting.numCases,
          qualified ∩ {state | splitting.Part code state} = ∅ →
          ∀ branch : (CutStaged.normalize (phases code)).Branch,
            (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full) ⁻¹' qualified ∩
              originalCell input word
                (actualNonweakProfileAssembledLeaf gain input.full trace splitting
                  partMeasurable phases code branch) = ∅ := by
  intro _presentations _Y _originalV _G A band _bandWf _bandReader splitting qualified
  obtain ⟨splittingMeasurable, splittingCost, totalCost, originalParts, coverage, bandContact,
      profileSources⟩ :=
    q97_actual_thirtyThreeB_profile_word_lower_no_weak_with_owners_of_source_clauses M N gain
      sourceLowest sourceClauseB sourceForests sourceLayerCap one trace
      budget R empty cap ordered forests zero positive sel lower sameCutoff regular noTwo
      full reduction seven numericConstants thinConstants lowerLayer selected d originalD
      input cTwo cThree cFour threePower fourPower fivePower large
  have choosePhase : ∀ code : Fin splitting.numCases,
      ∃ phase : CutStaged d (.leaf N.data N.wellFormed),
        (qualified ∩ {state | splitting.Part code state} = ∅ ∧ phase = .leaf) ∨
        q97ActualNonweakProfileProducedAtPhaseWithOwners M N gain trace R sel lower full lowerLayer
          originalD input cTwo cThree cFour code phase := by
    intro code
    rcases profileSources code with emptyCell | produced
    · exact ⟨.leaf, Or.inl ⟨emptyCell, rfl⟩⟩
    · obtain ⟨reference, qualifiedReference, referencePart, prefixRun, tail, complete,
          prefixStart, tailStart, completeStart, steps, four, prefixFour, prefixShapes, no44,
          originalPacket⟩ := produced
      rcases originalPacket with ⟨originalCertificate, phasePacket⟩
      obtain ⟨cellMeasurable, phase, bound, execution, wordPacket⟩ := phasePacket
      refine ⟨phase, Or.inr ?_⟩
      unfold q97ActualNonweakProfileProducedAtPhaseWithOwners
      refine ⟨reference, qualifiedReference, referencePart, prefixRun, tail, complete,
        prefixStart, tailStart, completeStart, steps, four, prefixFour, prefixShapes, no44, ?_⟩
      intro _referenceD _referencePrefixD _referenceBandD _referenceActual
      refine ⟨originalCertificate, ?_⟩
      intro _profileCell
      exact ⟨cellMeasurable, bound, execution, wordPacket⟩
  choose phases chosen using choosePhase
  have phaseFacts : ∀ code : Fin splitting.numCases,
      (CutStaged.normalize (phases code)).subCases ≤ 8 ^ M.data.incidence.atomCount ∧
      ∀ branch : (CutStaged.normalize (phases code)).Branch,
        branch.Legal (initialState (d := d) N.data) := by
    intro code
    rcases chosen code with emptySlot | produced
    · obtain ⟨_emptyCell, phaseLeaf⟩ := emptySlot
      rw [phaseLeaf]
      refine ⟨?_, ?_⟩
      · exact Nat.one_le_pow _ _ (by norm_num)
      · intro branch
        cases branch
        exact True.intro
    · dsimp only [q97ActualNonweakProfileProducedAtPhaseWithOwners] at produced
      obtain ⟨_reference, _qualifiedReference, _referencePart, _prefixRun, _tail, _complete,
        _prefixStart, _tailStart, _completeStart, _steps, _four, _prefixFour, _prefixShapes, _no44,
        originalPacket⟩ := produced
      rcases originalPacket with ⟨_originalCertificate, phasePacket⟩
      obtain ⟨_cellMeasurable, nativeBound, execution, _wordPacket⟩ := phasePacket
      obtain ⟨packet⟩ := execution
      have count := actual_band_atom_count_le M N trace A
      have bound : (CutStaged.normalize (phases code)).subCases ≤ 8 ^ band.incidence.atomCount := by
        simpa only [Identity.card] using nativeBound
      exact ⟨bound.trans (Nat.pow_le_pow_right (by norm_num) count),
        fun branch => (packet.execution.phaseRead branch).1⟩
  refine ⟨splittingMeasurable, splittingCost, totalCost, originalParts, coverage, bandContact,
    originalParts, phases, chosen, ?_⟩
  intro word
  have legal : ∀ leaf : Leaf word, leaf.2.Legal (initialState (word.target leaf.1)) :=
    assembledWord_legal gain input.full trace splitting originalParts phases
      (fun code => (phaseFacts code).2)
  refine ⟨?_, legal, fun leaf => gainPaidOnce_of_legal input word leaf (legal leaf), ?_⟩
  · have cases := assembledWord_card_le gain input.full trace splitting originalParts phases
      (8 ^ M.data.incidence.atomCount) (fun code => (phaseFacts code).1)
    calc
      Fintype.card (Leaf word) ≤ splitting.numCases * 8 ^ M.data.incidence.atomCount := cases
      _ ≤ 32 ^ M.data.incidence.atomCount * 8 ^ M.data.incidence.atomCount :=
        Nat.mul_le_mul_right _ totalCost
      _ = 256 ^ M.data.incidence.atomCount := by rw [← mul_pow]; norm_num
  · intro code emptyCell branch
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro state ⟨insideQualified, insideLeaf⟩
    have insidePart := assembledLeaf_cell_inside gain input trace splitting originalParts phases
      code branch insideLeaf
    have impossible : definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full state ∈
        qualified ∩ {state | splitting.Part code state} := ⟨insideQualified, insidePart⟩
    rw [emptyCell] at impossible
    exact impossible
/-- Exact old assembled-word head, projected once from the same natural execution. -/
theorem q97_actual_thirtyThreeB_profile_assembled_word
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
        ∀ code : Fin splitting.numCases,
          qualified ∩ {state | splitting.Part code state} = ∅ →
          ∀ branch : (CutStaged.normalize (phases code)).Branch,
            (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full) ⁻¹' qualified ∩
              originalCell input word
                (actualNonweakProfileAssembledLeaf gain input.full trace splitting
                  partMeasurable phases code branch) = ∅ := by
  intro _presentations _Y _originalV _G _A _band _bandWf _bandReader _splitting _qualified
  obtain ⟨measurable, cases, cost, parts, coverage, contacts,
    partMeasurable, phases, chosen, wordPacket⟩ :=
    q97_actual_thirtyThreeB_profile_assembled_word_with_owners_of_source_clauses M N gain
      member.1.1 (fun layer => member.1.2.2.2.2.2.1 layer)
      (fun layer => member.1.2.2.2.2.2.2.1.1 layer)
      (by rw [member.1.2.1]; exact parameters.ell_le_L) one trace
      budget R empty cap ordered forests zero positive sel lower sameCutoff regular noTwo
      full reduction seven numericConstants thinConstants lowerLayer selected d originalD
      input cTwo cThree cFour threePower fourPower fivePower large
  refine ⟨measurable, cases, cost, parts, coverage, contacts, partMeasurable, phases, ?_, wordPacket⟩
  intro code
  rcases chosen code with emptySlot | produced
  · exact Or.inl emptySlot
  · exact Or.inr (produced_with_owners_legacy_projection M N gain trace R sel lower full
      lowerLayer originalD input cTwo cThree cFour code (phases code) produced)

end
end Boltzmann.HardSphere
