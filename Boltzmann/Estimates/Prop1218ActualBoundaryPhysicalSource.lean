module

public import Boltzmann.Estimates.Prop1218ActualSelectedPhysicalSource
public import Boltzmann.Estimates.Prop1218ActualBoundaryWholeEquation

/-!
# The same physically selected source runs the genuine boundary algorithm

Retain the already constructed original cutoff, actual refined N and its
same canonical thin view and selector. Derive the selected forests and
numeric source laws on that N, then construct the actual boundary prefix,
strong cleanup and whole-current-N equation without Opt1Geometry. The
handler uses only the supplied original D and its literal actual physical
transport, preserving every phase, clock, layer, link and history reader.
The some-lower branch, transported Reduction 1 and remaining alternative
remain explicit; positive-density whole (12.11) is not declared closed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open scoped NNReal

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.Molecule.ActualLayerThinFiberTransport MoleculeData.GeneralCutComponents
open GeneralCutOutputRegular
open scoped BigOperators

/-- One generated N, actual trace and canonical indices support their
own numerical upper bound and original-selection Reduction 2 cleanup. -/
theorem q1218_exists_actual_boundary_selected_physical_source
    {parameters : MoleculeData.Definition320Parameters} (original : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters original)
    (full : original.data.IsFull)
    {dimension particles : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory dimension particles} {tau : ℝ≥0}
    (realization : AssociatedTopologicalReduction original.data epsilon gamma tau)
    (originalPresentations : original.data.incidence.Definition73AtomBranchPresentationFamily)
    (nongrazing : ∀ atom : original.data.incidence.Atom, original.data.incidence.atomKind atom = .O →
      contactNormalVelocityScalar (gamma (realization.events.eventTime atom))
        (realization.segmentPieceEquiv (original.data.incidence.maximalOvSegmentOf
          (original.data.incidence.portEdge (originalPresentations atom).bottomFirst))).1.particle
        (realization.segmentPieceEquiv (original.data.incidence.maximalOvSegmentOf
          (original.data.incidence.portEdge (originalPresentations atom).bottomSecond))).1.particle ≠ 0)
    (K : LayerSelectionConstants)
    (reduction : LayerSelectionReduction original.data.layers original.wellFormed.bondOrientation K)
    (positive : 0 < layerSelectionRho original.data.layers original.wellFormed.bondOrientation)
    (seven : 3 ≤ K.cSeven) (ten : 2 ≤ K.cTen)
    (top : K.cTwelve⁻¹ < K.cSeven⁻¹ ^ original.data.layers.bounds.ellHi)
    (thin : ∀ layer : AtomLayer original.data.layers.bounds,
      K.cSeven⁻¹ + K.cTen⁻¹ * K.cSeven ^ layer.val ≤ K.cSix⁻¹ ^ (parameters.recollisionCap + 2)) :
    ∃ below one : AtomLayer original.data.layers.bounds,
      below.val + 1 = one.val ∧
      K.cSeven⁻¹ ^ below.val * (layerSelectionRho original.data.layers original.wellFormed.bondOrientation : ℝ) ≤
        (layerSelectionCrossingCount original.data.layers below : ℝ) ∧
      (∀ layer : AtomLayer original.data.layers.bounds, one.val ≤ layer.val →
        (layerSelectionCrossingCount original.data.layers layer : ℝ) <
          K.cSeven⁻¹ ^ layer.val * (layerSelectionRho original.data.layers original.wellFormed.bondOrientation : ℝ)) ∧
    let chosen := Finset.univ.filter (fun layer : AtomLayer original.data.layers.bounds => layer.val ≤ one.val)
    ∃ N : LabeledMolecule, ∃ trace : ODeletionPrefix original.data N.data,
      trace.IsCompletedOriginalLayerRefinement rfl chosen.toList ∧ N.data.IsFull ∧ N.data.incidence.IsRegular ∧ N.data.incidence.NoTwoOvSegments ∧
      (trace.stepCount : ℤ) ≤
        (∑ layer ∈ chosen, original.data.incidence.recollisionNumber
          original.wellFormed.bondOrientation (original.data.layers.atomsAt layer)) ∧
      (∀ line : original.data.incidence.Line, N.labels (trace.lineEquiv line) = original.labels line) ∧
      (let state : Definition73AllEdgeRealAssociatedVariables dimension original.data.incidence :=
        (realization.absoluteClockEdgePhase, realization.absoluteClockAtomTimes)
       (∀ edge, (trace.stateTransport state).1 (trace.edgeMap edge) = realization.absoluteClockEdgePhase edge) ∧
       (∀ atom, (trace.stateTransport state).2 atom = realization.absoluteClockAtomTimes (trace.retainedAtomEmbedding atom)) ∧
       (∀ targetPresentations : N.data.incidence.Definition73AtomBranchPresentationFamily,
         ∀ atom, trace.stateTransport state ∈
           (targetPresentations atom).definition73RegularContactStateSet epsilon)) ∧
      ∃ indices : ∀ layer : AtomLayer N.data.layers.bounds,
        (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ,
        let view := actualGlobalThinRefinement N.data N.wellFormed indices
        view.deleted = ∅ ∧
        (∀ atom, view.index atom ≤ parameters.recollisionCap + 1) ∧
        (∀ layer : AtomLayer N.data.layers.bounds,
          (Finset.range (parameters.recollisionCap + 2)).biUnion
            (fun k => view.atomsAtThin ⟨layer, k⟩) = N.data.layers.atomsAt layer) ∧
        (∀ zeta xi : ThinLayer N.data.layers.bounds, zeta ≠ xi →
          Disjoint (view.atomsAtThin zeta) (view.atomsAtThin xi)) ∧
        (∀ first second : N.data.incidence.Atom, N.data.incidence.Parent first second →
          (view.thinLayer second).Le (view.thinLayer first)) ∧
        (∀ layer : AtomLayer original.data.layers.bounds, layer ∉ chosen →
          (∀ atom : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.Atom,
            indices (AtomLayer.cast trace.bounds_eq layer) atom = 0) ∧
          view.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩ =
            N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer) ∧
          ∀ k : ℕ, 1 ≤ k →
            view.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩ = ∅) ∧
        (∀ layer ∈ chosen, ∀ k : ℕ,
          N.data.incidence.IsForestIn N.wellFormed.bondOrientation
            (view.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩)) ∧
        (∀ layer ∈ chosen, ∀ k : ℕ, 1 ≤ k →
          (N.data.incidence.bondComponentNumber
            (view.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩) : ℤ) ≤
              original.data.incidence.recollisionNumber original.wellFormed.bondOrientation
                (original.data.layers.atomsAt layer)) ∧
        (∀ layer ∈ chosen,
          ∀ atom : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.Atom,
            indices (AtomLayer.cast trace.bounds_eq layer) atom = 0 ↔
              ¬ ∃ cluster ∈ N.data.exactLayerClustersInComponent
                  (AtomLayer.cast trace.bounds_eq layer)
                  ((layerCutDefinition57ComponentEquiv N
                    (AtomLayer.cast trace.bounds_eq layer)).symm
                    ((N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.moleculeComponentOfAtom
                      (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).wellFormed.atomsHaveTwoBottomPorts
                      atom)),
                0 < N.data.exactLayerClusterRecollisionNumber N.wellFormed
                  (AtomLayer.cast trace.bounds_eq layer) cluster) ∧
        (∀ lower upper : ThinLayer N.data.layers.bounds, lower.Le upper →
          view.survivors = Finset.univ ∧
          (view.atomsThinIcc lower upper)ᶜ = view.atomsThinIoi upper ∪ view.atomsThinIio lower ∧
          view.atomsThinIoi upper ⊆ (view.atomsThinIcc lower upper)ᶜ ∧
          (view.atomsThinIcc lower upper)ᶜ \ view.atomsThinIoi upper = view.atomsThinIio lower ∧
          N.data.incidence.NoCTopFixedEndIn (view.atomsThinIcc lower upper)ᶜ
            (view.atomsThinIoi upper) ∧
          N.data.incidence.NoCBottomFixedEndIn
            ((view.atomsThinIcc lower upper)ᶜ \ view.atomsThinIoi upper)
            ((view.atomsThinIcc lower upper)ᶜ \ view.atomsThinIoi upper)) ∧
        (∀ lower upper : ThinLayer N.data.layers.bounds,
          ∀ a ∈ view.atomsThinIcc lower upper, ∀ b ∈ view.atomsThinIcc lower upper, ∀ c,
            Relation.TransGen N.data.incidence.Parent a c →
            Relation.TransGen N.data.incidence.Parent c b →
            c ∈ view.atomsThinIcc lower upper) ∧
        (∀ layer : AtomLayer original.data.layers.bounds,
          N.data.incidence.tr129BondClosedIn (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))
            (view.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ∧
          N.data.incidence.bondComponentNumber (view.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
            N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))) ∧
        (∀ layer ∈ chosen, ∀ k : ℕ, 1 ≤ k →
          (N.data.incidence.bondComponentNumber
            (view.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩) : ℤ) ≤
              N.data.incidence.recollisionNumber N.wellFormed.bondOrientation
                (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))) ∧
        (∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
          N.data.incidence.bondComponentNumber (view.atomsAtThin ⟨layer, k⟩) ≤
            RawIncidence.layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer) ∧
        (∀ (K : RawIncidence.LayerSelectionConstants),
          RawIncidence.LayerSelectionReduction original.data.layers original.wellFormed.bondOrientation K →
          ∀ sel : RawIncidence.Definition1212 N.data.layers N.wellFormed.bondOrientation view parameters.recollisionCap K,
          RawIncidence.b1213ConstantRelations K sel.upper.layerBelow.1 sel.upper.thinIndex
            (RawIncidence.b1213Exponent sel) parameters.recollisionCap →
          (N.data.incidence.bondComponentNumber (view.atomsAtThin sel.upper.zetaU) : ℝ) ≤
            10 * K.cFive⁻¹ * (sel.rhoThird : ℝ)) ∧
        (∀ K : LayerSelectionConstants,
          LayerSelectionReduction original.data.layers original.wellFormed.bondOrientation K →
          0 < layerSelectionRho original.data.layers original.wellFormed.bondOrientation →
          3 ≤ K.cSeven → 2 ≤ K.cTen →
          K.cTwelve⁻¹ < K.cSeven⁻¹ ^ N.data.layers.bounds.ellHi →
          (∀ layer : AtomLayer N.data.layers.bounds,
            K.cSeven⁻¹ + K.cTen⁻¹ * K.cSeven ^ layer.val ≤ K.cSix⁻¹ ^ (parameters.recollisionCap + 2)) →
          Nonempty (Definition1212 N.data.layers N.wellFormed.bondOrientation view parameters.recollisionCap K)) ∧
        ∃ sel : Definition1212 N.data.layers N.wellFormed.bondOrientation view parameters.recollisionCap K,
          sel.upper.layerOne = AtomLayer.cast trace.bounds_eq one ∧
          AtomLayer.cast trace.bounds_eq.symm sel.upper.layerOne ∈ chosen ∧
          (∀ lower, sel.zetaD = some lower → AtomLayer.cast trace.bounds_eq.symm lower.layer ∈ chosen) ∧
        (RawIncidence.b1213ConstantRelations K sel.upper.layerBelow.1 sel.upper.thinIndex
            (RawIncidence.b1213Exponent sel) parameters.recollisionCap →
          RawIncidence.C1215Constants N.data.layers.bounds parameters.recollisionCap K →
          ∀ lower : ThinLayer N.data.layers.bounds,
          sel.zetaD = some lower →
          let Y := RawIncidence.proposition1213Y view N.wellFormed.bondOrientation
            (N.data.layers.linesCrossingAt sel.upper.layerBelow) sel.upper.lineSet (some lower) sel.upper.zetaU
    let source := q1215_source_thin_setup N.data N.wellFormed view lower sel.upper.zetaU Y
    let A := view.atomsThinIcc lower sel.upper.zetaU
    let free := generalCutOutputData N.data N.wellFormed A true
    let C := q1215_actual_free_band_setup N.data N.wellFormed view lower sel.upper.zetaU Y
    let M := free.incidence
    ∃ (cuts closingCuts : List M.Atom) (S T : Finset M.Atom) (P cleanup Q : M.proposition1217Run),
      M.Section15MaintrDegreeTwoRun
        (C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsAtThin C.zetaD) (Finset.univ \ C.outside) cuts S ∧
      M.Section15MaintrDegreeTwoRun
        (C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsAtThin C.zetaD) (S \ C.isolated) closingCuts T ∧
      P.start = Finset.univ ∧ P.remaining = T ∧ cleanup.start = T ∧
      ∃ inside : cleanup.remaining ⊆ T,
        C.upSet T ⊆ cleanup.remaining ∧ cleanup.fourCount = 0 ∧
        (∀ p : M.Port, M.portAtom p ∈ cleanup.remaining → M.portForm cleanup.remaining p = M.portForm T p) ∧
        (∀ n ∈ cleanup.remaining, M.degreeIn cleanup.remaining n = M.degreeIn T n) ∧
        Q.start = Finset.univ ∧ Q.remaining = cleanup.remaining ∧ Q.steps = P.steps ++ cleanup.steps ∧
        Q.fourCount = P.fourCount ∧
        Q.fourCount ≤ N.data.incidence.bondComponentNumber source.outside +
          N.data.incidence.layerSelectionIsolatedComponentNumber (view.atomsAtThin lower)
            (view.atomsAtThin sel.upper.zetaU ∪ view.atomsThinIoo lower sel.upper.zetaU) ∧
        (Q.fourCount : ℝ) ≤ 20 * K.cFive⁻¹ * (sel.rhoThird : ℝ) ∧
        (∀ sa ∈ Q.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
          M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
        C.Ycomp ⊆ Q.remaining ∧ M.yfeNoFixedEndIn Q.remaining (Q.remaining ∩ C.Ycomp) ∧
        let U := q1215_option1_terminal_partition C T
        let V := U.retain cleanup.remaining inside
        M.proposition1217IsCanonicalUD C.hbond U ∧
          M.proposition1217FullComponentNumber U ≤ N.data.incidence.bondComponentNumber (view.atomsAtThin sel.upper.zetaU) ∧
          M.proposition1217IsCanonicalUD C.hbond V ∧
          M.proposition1217FullComponentNumber V ≤ N.data.incidence.bondComponentNumber (view.atomsAtThin sel.upper.zetaU) ∧
          (∀ K ∈ M.proposition1218StageTwoLowerComponents V.state V.lower,
            2 ≤ (M.udIntactBondsBetween C.hbond V.state K V.upper).card ∨
              (M.udIntactBondsBetween C.hbond V.state K V.upper).card = 1 ∧
                ∃ n ∈ K, M.degreeIn V.state n = 3) ∧
          M.proposition1217LowerComponentsCondition V ∧
          N.data.incidence.definition1214LayerG N.wellFormed.linePathWellFormed.bondOrientation view lower sel.upper.zetaU Y ≤ M.bondComponentNumber V.lower ∧
          M.proposition1217ReductionTwo C.hbond V (sel.rhoThird : ℝ) K.cFive ∧
          let wfFree := generalCutOutputData_wellFormed N.data N.wellFormed A true
          let fixed := generalCutOutputData free wfFree V.stateᶜ false
          let native := (generalCutOutputData_wellFormed free wfFree V.stateᶜ false).linePathWellFormed.bondOrientation
          let W := p1218_actual_fixed_partition free wfFree V
          fixed.incidence.proposition1217ReductionTwo native W (sel.rhoThird : ℝ) K.cFive ∧
          N.data.incidence.definition1214LayerG N.wellFormed.bondOrientation view lower sel.upper.zetaU Y ≤
            fixed.incidence.bondComponentNumber W.lower ∧
          ∃ E : Finset M.Edge, E.card = (c1215S3 sel.upper lower).card ∧
            (8 / 10 : ℝ) * (sel.rhoThird : ℝ) ≤ (E.card : ℝ) ∧
            (∀ e ∈ E, M.proposition1217IsGoodUDConnection V e) ∧
          ∀ originalD : original.data.incidence.SplittingData dimension,
            originalD.eps = epsilon →
            (∀ edge, (originalD.x edge, originalD.v edge) = realization.absoluteClockEdgePhase edge) →
            (∀ atom, originalD.t atom = realization.absoluteClockAtomTimes atom) →
            (∀ atom, originalD.layer atom = (original.data.layers.atomLayer atom).val) →
            (∀ e f : original.data.incidence.BottomEnd,
              originalD.initialLink e.val f.val ↔ Sym2.mk e f ∈ original.data.links.linkPairFinset) →
            let D := q1218_actual_prefix_splittingData trace originalD
            ((fun e => (D.x e, D.v e)), D.t) =
              trace.stateTransport (realization.absoluteClockEdgePhase, realization.absoluteClockAtomTimes) ∧
            (∀ atom, D.layer atom = (N.data.layers.atomLayer atom).val) ∧
            D.eps = originalD.eps ∧
              (∀ atom, D.t atom = originalD.t (trace.retainedAtomEmbedding atom)) ∧
              (∀ atom, D.layer atom = originalD.layer (trace.retainedAtomEmbedding atom)) ∧
              (∀ S T, D.precedesCut S T ↔ originalD.precedesCut
                (S.image trace.retainedAtomEmbedding) (T.image trace.retainedAtomEmbedding)) ∧
              (∀ S p, D.freeEndOrBondIn S p ↔ originalD.freeEndOrBondIn
                (S.image trace.retainedAtomEmbedding) (q1218_actual_prefix_portEmbedding trace p)) ∧
              (∀ edge, (D.x (trace.edgeMap edge), D.v (trace.edgeMap edge)) =
                (originalD.x edge, originalD.v edge)) ∧
              (∀ port, (D.x (N.data.incidence.portEdge port), D.v (N.data.incidence.portEdge port)) =
                (originalD.x (original.data.incidence.portEdge (q1218_actual_prefix_portEmbedding trace port)),
                  originalD.v (original.data.incidence.portEdge (q1218_actual_prefix_portEmbedding trace port)))) ∧
              (∀ e f : N.data.incidence.BottomEnd,
                D.initialLink e.val f.val ↔ Sym2.mk e f ∈ N.data.links.linkPairFinset) ∧
              (∀ targetPresentations : N.data.incidence.Definition73AtomBranchPresentationFamily,
                ∀ atom, ((fun e => (D.x e, D.v e)), D.t) ∈
                  (targetPresentations atom).definition73RegularContactStateSet D.eps) ∧
            ∀ cTwo cThree cFour : ℝ,
            let bandD := p1218_actual_output_splittingData N.data N.wellFormed A true D
            cThree = cTwo ^ 100 → cFour = cThree ^ 100 → K.cFive = cFour ^ 100 →
            (∀ H : Finset N.data.incidence.Atom, H ⊆ Finset.univ →
              ∀ B : Finset N.data.incidence.Atom, B ⊆ H →
                N.data.incidence.PieceIsThirtyThreeA H B → N.data.incidence.IsGoodPiece H B D) →
            M.proposition1217RemainingAlternative bandD V.lower
              (N.data.incidence.definition1214LayerG N.wellFormed.bondOrientation
                view lower sel.upper.zetaU Y) cTwo cThree (sel.rhoThird : ℝ) →
            max (max 2 ((2 + 11 * (dimension : ℝ)) / (upsilon dimension ^ 3 / 512)))
              (max (2 * max 840 ((1 + 23 * (dimension : ℝ)) /
                (upsilon dimension / 2 * (upsilon dimension ^ 2 / 10000000))))
                (30 * proposition1218SelectLossCoefficient dimension)) ≤ cTwo →
            ∃ tail complete : M.proposition1217Tally,
              tail.start = V.state ∧ complete.start = Finset.univ ∧
              complete.steps = Q.steps ++ tail.steps ∧
              complete.fourCount = Q.fourCount + tail.fourCount ∧
              (complete.fourCount : ℝ) ≤ (tail.fourCount : ℝ) + 20 * K.cFive⁻¹ * (sel.rhoThird : ℝ) ∧
              tail.goodCount bandD ≤ complete.goodCount bandD ∧
              complete.fortyFourCount = 0 ∧
              (∀ sa ∈ complete.steps, M.PieceIsThirtyThreeB sa.1 sa.2 →
                M.IsGoodPiece sa.1 sa.2 bandD) ∧
              proposition1217Equation1226 dimension (tail.goodCount bandD) tail.fourCount cFour (sel.rhoThird : ℝ) ∧
              (cFour⁻¹ - (dimension : ℝ) * (20 * K.cFive⁻¹)) * (sel.rhoThird : ℝ) ≤
                proposition1217Gain dimension (complete.goodCount bandD) complete.fourCount ∧
              ∃ (nativeOuter : (generalCutOutputData N.data N.wellFormed A false).incidence.proposition1217Tally)
                  (replayed : N.data.incidence.proposition1217Run)
                  (outer whole : N.data.incidence.proposition1217Tally),
                nativeOuter.start = Finset.univ ∧ nativeOuter.thirtyThreeBCount = 0 ∧
                nativeOuter.fortyFourCount = 0 ∧
                replayed.start = Finset.univ ∧ replayed.remaining = Aᶜ ∧
                replayed.steps = complete.steps.map (fun sa =>
                  (Finset.univ \ (A \ sa.1.image (fun a => (generalCutOutputAtomEquiv N.data N.wellFormed A true a).val)),
                    sa.2.image (fun a => (generalCutOutputAtomEquiv N.data N.wellFormed A true a).val))) ∧
                outer.start = Aᶜ ∧ outer.steps = nativeOuter.steps.map (fun sa =>
                  (sa.1.image (fun a => (generalCutOutputAtomEquiv N.data N.wellFormed A false a).val),
                    sa.2.image (fun a => (generalCutOutputAtomEquiv N.data N.wellFormed A false a).val))) ∧
                outer.thirtyThreeBCount = 0 ∧ outer.fortyFourCount = 0 ∧
                whole.start = Finset.univ ∧ whole.steps = replayed.steps ++ outer.steps ∧
                whole.fortyFourCount = 0 ∧
                whole.fourCount = complete.fourCount + nativeOuter.fourCount ∧
                (nativeOuter.fourCount : ℝ) ≤ 20 * K.cFive⁻¹ * (sel.rhoThird : ℝ) ∧
                (whole.fourCount : ℝ) ≤ (tail.fourCount : ℝ) + 40 * K.cFive⁻¹ * (sel.rhoThird : ℝ) ∧
                (∀ sa ∈ whole.steps, N.data.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
                  sa.2 ⊆ A ∧ N.data.incidence.IsGoodPiece sa.1 sa.2 D) ∧
                (∀ sa ∈ whole.steps, N.data.incidence.PieceIsThirtyThree sa.1 sa.2 →
                  N.data.incidence.IsGoodPiece sa.1 sa.2 D) ∧
                complete.goodCount bandD ≤ whole.goodCount D ∧
                tail.goodCount bandD ≤ whole.goodCount D ∧
                (cFour⁻¹ - (dimension : ℝ) * (40 * K.cFive⁻¹)) * (sel.rhoThird : ℝ) ≤
                  proposition1217Gain dimension (whole.goodCount D) whole.fourCount ∧
                ∀ cEight : ℝ, K.cFive ≤ cEight →
                  b1213Scale K sel.upper.layerBelow.val sel.upper.thinIndex (b1213Exponent sel) ≤ cEight →
                  proposition1217Equation1211 dimension (whole.goodCount D) whole.fourCount
                    (((cEight ^ 100) ^ 100) ^ 100)
                    (layerSelectionRho original.data.layers original.wellFormed.bondOrientation : ℝ) ) := by
  obtain ⟨below, one, adjacent, crossing, later,
    N, trace, completed, targetFull, regular, noTwo, count, labels, physical,
    indices, empty, cap, partition, disjoint, parentOrder, unchosen, forests,
    components, criterion, bands, convex, zero, current, positiveFibers, numeric,
    selection, sel, sameCutoff, upperSelected, lowerSelected, _oldHandler⟩ :=
    q1218_exists_actual_selected_physical_equation_source original member full
      realization originalPresentations nongrazing K reduction positive seven ten top thin
  let chosen := Finset.univ.filter (fun layer : AtomLayer original.data.layers.bounds => layer.val ≤ one.val)
  refine ⟨below, one, adjacent, crossing, later,
    N, trace, completed, targetFull, regular, noTwo, count, labels, physical,
    indices, empty, cap, partition, disjoint, parentOrder, unchosen, forests,
    components, criterion, bands, convex, zero, current, positiveFibers, numeric,
    selection, sel, sameCutoff, upperSelected, lowerSelected, ?_⟩
  intro numericConstants constants lower lowerChosen Y source A free C ambient
  have upperSame : AtomLayer.cast trace.bounds_eq
      (AtomLayer.cast trace.bounds_eq.symm sel.upper.layerOne) = sel.upper.layerOne := by
    apply Subtype.ext
    simp only [AtomLayer.val_cast]
  have lowerSame : AtomLayer.cast trace.bounds_eq
      (AtomLayer.cast trace.bounds_eq.symm lower.layer) = lower.layer := by
    apply Subtype.ext
    simp only [AtomLayer.val_cast]
  have upperForest := forests (AtomLayer.cast trace.bounds_eq.symm sel.upper.layerOne) upperSelected sel.upper.thinIndex
  have lowerForest := forests (AtomLayer.cast trace.bounds_eq.symm lower.layer) (lowerSelected lower lowerChosen) lower.index
  rw [upperSame] at upperForest
  rw [lowerSame] at lowerForest
  have zeroClosed : ∀ layer : AtomLayer N.data.layers.bounds,
      N.data.incidence.tr129ZeroThinLayerClosed
        (actualGlobalThinRefinement N.data N.wellFormed indices) layer := by
    intro layer
    have same : AtomLayer.cast trace.bounds_eq (AtomLayer.cast trace.bounds_eq.symm layer) = layer := by
      apply Subtype.ext
      simp only [AtomLayer.val_cast]
    have actual := (zero (AtomLayer.cast trace.bounds_eq.symm layer)).1
    rw [same] at actual
    exact actual
  obtain ⟨cuts, closingCuts, S, T, P, cleanup, Q, first, last, pStart, pEnd, cleanupStart,
    inside, keep, zeroCount, forms, degrees, qStart, qEnd, steps, exactCost, budget, numericFour, shapes,
    keepY, freeY, canonical, fullCount, newCanonical, newFullCount, strong, lowerCondition,
    originalG, reductionTwo, E, exactCard, density, good, completion⟩ :=
    q1218_actual_boundary_whole_equation original N member trace chosen count
      regular noTwo targetFull (actualGlobalThinRefinement N.data N.wellFormed indices)
      positiveFibers (fun layer => (zero layer).2) empty parentOrder zeroClosed lower Y K reduction cap sel
      numericConstants constants lowerChosen upperForest lowerForest rfl
  let wfFree := generalCutOutputData_wellFormed N.data N.wellFormed A true
  have regularFree := generalCutOutputData_isRegular N.data N.wellFormed A regular true
  let V := (q1215_option1_terminal_partition C T).retain cleanup.remaining inside
  obtain ⟨nativeReduction, nativeCount⟩ := q1218_actual_current_native_entry
    free wfFree regularFree C.hbond V reductionTwo strong
  refine ⟨cuts, closingCuts, S, T, P, cleanup, Q, first, last, pStart, pEnd, cleanupStart,
    inside, keep, zeroCount, forms, degrees, qStart, qEnd, steps, exactCost, budget, numericFour, shapes,
    keepY, freeY, canonical, fullCount, newCanonical, newFullCount, strong, lowerCondition,
    originalG, reductionTwo, nativeReduction, originalG.trans nativeCount, E, exactCard, density, good, ?_⟩
  intro originalD diameter phases clocks layers links D
  obtain ⟨regularD, _epsilon, state, currentLayers, _currentLinks, _currentRegular⟩ :=
    q1218_actual_prefix_realized_splittingData realization originalPresentations
      nongrazing trace originalD diameter phases clocks layers links
  obtain ⟨epsilonReader, clocksReader, layersReader, history, decorations⟩ :=
    q1218_actual_prefix_splittingData_readers trace originalD
  refine ⟨state, currentLayers, epsilonReader, clocksReader, layersReader, history, decorations,
    q1218_actual_prefix_splittingData_phase trace originalD originalPresentations regularD,
    q1218_actual_prefix_splittingData_portPhase trace originalD originalPresentations regularD,
    q1218_actual_prefix_splittingData_originalLinks trace originalD links, ?_, completion dimension D⟩
  exact q1218_actual_prefix_regularContact trace originalPresentations originalD.eps
    (fun e => (originalD.x e, originalD.v e), originalD.t) regularD

end Boltzmann.HardSphere
