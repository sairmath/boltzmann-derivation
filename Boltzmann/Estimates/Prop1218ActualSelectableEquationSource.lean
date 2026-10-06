module

public import Boltzmann.Estimates.Prop1218ActualCurrentEquationSource
public import Boltzmann.Estimates.Prop1213ActualSelectorExistence

/-!
# The same actual whole-equation source constructs its own selector

Generate the complete source once and retain every prior source, run,
numerical, original-D and current (12.11) contract. Its same actual trace,
empty-deleted view and cap construct Definition 12.12 under the original
pure constant comparisons. No selector or terminal count oracle remains
in this existence field. Geometry and the some/none downstream branches
remain separate obligations; no original-M replay is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.Molecule.ActualLayerThinFiberTransport MoleculeData.GeneralCutComponents
open GeneralCutOutputRegular
open scoped BigOperators

/-- One generated N, actual trace and canonical indices support their
own numerical upper bound and original-selection Reduction 2 cleanup. -/
theorem q1218_exists_actual_selectable_equation_source
    {parameters : MoleculeData.Definition320Parameters} (original : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters original)
    (full : original.data.IsFull) (chosen : Finset (AtomLayer original.data.layers.bounds)) :
    ∃ N : LabeledMolecule, ∃ trace : ODeletionPrefix original.data N.data,
      trace.IsCompletedOriginalLayerRefinement rfl chosen.toList ∧ N.data.IsFull ∧
      (trace.stepCount : ℤ) ≤
        (∑ layer ∈ chosen, original.data.incidence.recollisionNumber
          original.wellFormed.bondOrientation (original.data.layers.atomsAt layer)) ∧
      (∀ line : original.data.incidence.Line, N.labels (trace.lineEquiv line) = original.labels line) ∧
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
        (∀ (_regular : N.data.incidence.IsRegular) (_noTwo : N.data.incidence.NoTwoOvSegments)
          (K : RawIncidence.LayerSelectionConstants),
          RawIncidence.LayerSelectionReduction original.data.layers original.wellFormed.bondOrientation K →
          ∀ sel : RawIncidence.Definition1212 N.data.layers N.wellFormed.bondOrientation view parameters.recollisionCap K,
          RawIncidence.b1213ConstantRelations K sel.upper.layerBelow.1 sel.upper.thinIndex
            (RawIncidence.b1213Exponent sel) parameters.recollisionCap →
          RawIncidence.C1215Constants N.data.layers.bounds parameters.recollisionCap K →
          ∀ (lower : ThinLayer N.data.layers.bounds) (Y : Finset N.data.incidence.Atom),
          sel.zetaD = some lower →
          AtomLayer.cast trace.bounds_eq.symm sel.upper.layerOne ∈ chosen →
          AtomLayer.cast trace.bounds_eq.symm lower.layer ∈ chosen →
          N.data.incidence.Opt1Geometry (RawIncidence.q1215_source_thin_setup N.data N.wellFormed view lower sel.upper.zetaU Y) →
          Y = RawIncidence.proposition1213Y view N.wellFormed.bondOrientation
            (N.data.layers.linesCrossingAt sel.upper.layerBelow) sel.upper.lineSet (some lower) sel.upper.zetaU →
    let source := q1215_source_thin_setup N.data N.wellFormed view lower sel.upper.zetaU Y
    let A := view.atomsThinIcc lower sel.upper.zetaU
    let free := generalCutOutputData N.data N.wellFormed A true
    let C := q1215_actual_free_band_setup N.data N.wellFormed view lower sel.upper.zetaU Y
    let M := free.incidence
    ∃ (cuts closingCuts : List M.Atom) (S T : Finset M.Atom) (P cleanup Q : M.proposition1217Run),
      M.Section15MaintrDegreeTwoRun (Finset.univ \ C.outside) (Finset.univ \ C.outside) cuts S ∧
      M.Section15MaintrDegreeTwoRun (S \ C.isolated) (S \ C.isolated) closingCuts T ∧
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
          ∀ (d : ℕ) (D : N.data.incidence.SplittingData d) (cTwo cThree cFour : ℝ),
            let bandD := p1218_actual_output_splittingData N.data N.wellFormed A true D
            cThree = cTwo ^ 100 → cFour = cThree ^ 100 → K.cFive = cFour ^ 100 →
            (∀ H : Finset N.data.incidence.Atom, H ⊆ Finset.univ →
              ∀ B : Finset N.data.incidence.Atom, B ⊆ H →
                N.data.incidence.PieceIsThirtyThreeA H B → N.data.incidence.IsGoodPiece H B D) →
            M.proposition1217RemainingAlternative bandD V.lower
              (N.data.incidence.definition1214LayerG N.wellFormed.bondOrientation
                view lower sel.upper.zetaU Y) cTwo cThree (sel.rhoThird : ℝ) →
            max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)))
              (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
                (upsilon d / 2 * (upsilon d ^ 2 / 10000000))))
                (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo →
            ∃ tail complete : M.proposition1217Tally,
              tail.start = V.state ∧ complete.start = Finset.univ ∧
              complete.steps = Q.steps ++ tail.steps ∧
              complete.fourCount = Q.fourCount + tail.fourCount ∧
              (complete.fourCount : ℝ) ≤ (tail.fourCount : ℝ) + 20 * K.cFive⁻¹ * (sel.rhoThird : ℝ) ∧
              tail.goodCount bandD ≤ complete.goodCount bandD ∧
              complete.fortyFourCount = 0 ∧
              (∀ sa ∈ complete.steps, M.PieceIsThirtyThreeB sa.1 sa.2 →
                M.IsGoodPiece sa.1 sa.2 bandD) ∧
              proposition1217Equation1226 d (tail.goodCount bandD) tail.fourCount cFour (sel.rhoThird : ℝ) ∧
              (cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)) * (sel.rhoThird : ℝ) ≤
                proposition1217Gain d (complete.goodCount bandD) complete.fourCount ∧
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
                (cFour⁻¹ - (d : ℝ) * (40 * K.cFive⁻¹)) * (sel.rhoThird : ℝ) ≤
                  proposition1217Gain d (whole.goodCount D) whole.fourCount ∧
                ∀ cEight : ℝ, K.cFive ≤ cEight →
                  b1213Scale K sel.upper.layerBelow.val sel.upper.thinIndex (b1213Exponent sel) ≤ cEight →
                  proposition1217Equation1211 d (whole.goodCount D) whole.fourCount
                    (((cEight ^ 100) ^ 100) ^ 100)
                    (layerSelectionRho original.data.layers original.wellFormed.bondOrientation : ℝ) ) := by
  obtain ⟨N, trace, completed, targetFull, count, labels, indices, empty, cap,
    partition, disjoint, parentOrder, unchosen, forests, components, criterion,
    bands, convex, zero, current, positive, numeric, complete⟩ :=
    q1218_exists_actual_current_equation_source original member full chosen
  refine ⟨N, trace, completed, targetFull, count, labels, indices, empty, cap,
    partition, disjoint, parentOrder, unchosen, forests, components, criterion,
    bands, convex, zero, current, positive, numeric, ?_, complete⟩
  intro K reduction rhoPositive seven ten top thin
  exact q1213_actual_selected_definition1212_exists original N member trace chosen count
    (actualGlobalThinRefinement N.data N.wellFormed indices) empty cap K reduction
    rhoPositive seven ten top thin

end Boltzmann.HardSphere
