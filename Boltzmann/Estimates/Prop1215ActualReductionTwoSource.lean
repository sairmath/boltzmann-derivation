module

public import Boltzmann.Estimates.Prop1215ActualReductionTwoCleanup

/-!
# One actual selected source constructs its own Reduction 2 cleanup

Construct the original selected source once and retain its full numerical
and structural contract. For a genuine selector whose upper and lower
physical layers belong to the requested refinement, derive both forests
from those SAME canonical indices and construct the SAME actual cleanup
and its complete Reduction 2. No fiber count, forest, successful cleanup,
final upper bound or Reduction 2 is an upstream input to this producer.
Original source Option 1 geometry, actual regularity/no-two-segment data,
selector and original constant/reduction inputs remain explicit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.Molecule.ActualLayerThinFiberTransport MoleculeData.GeneralCutComponents
open scoped BigOperators

/-- One generated N, actual trace and canonical indices support their
own numerical upper bound and original-selection Reduction 2 cleanup. -/
theorem q1215_exists_actual_original_reduction_two_source
    {parameters : MoleculeData.Definition320Parameters} (M : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (full : M.data.IsFull) (chosen : Finset (AtomLayer M.data.layers.bounds)) :
    ∃ N : LabeledMolecule, ∃ trace : ODeletionPrefix M.data N.data,
      trace.IsCompletedOriginalLayerRefinement rfl chosen.toList ∧ N.data.IsFull ∧
      (trace.stepCount : ℤ) ≤
        (∑ layer ∈ chosen, M.data.incidence.recollisionNumber
          M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)) ∧
      (∀ line : M.data.incidence.Line, N.labels (trace.lineEquiv line) = M.labels line) ∧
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
        (∀ layer : AtomLayer M.data.layers.bounds, layer ∉ chosen →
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
              M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
                (M.data.layers.atomsAt layer)) ∧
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
        (∀ layer : AtomLayer M.data.layers.bounds,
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
          RawIncidence.LayerSelectionReduction M.data.layers M.wellFormed.bondOrientation K →
          ∀ sel : RawIncidence.Definition1212 N.data.layers N.wellFormed.bondOrientation view parameters.recollisionCap K,
          RawIncidence.b1213ConstantRelations K sel.upper.layerBelow.1 sel.upper.thinIndex
            (RawIncidence.b1213Exponent sel) parameters.recollisionCap →
          (N.data.incidence.bondComponentNumber (view.atomsAtThin sel.upper.zetaU) : ℝ) ≤
            10 * K.cFive⁻¹ * (sel.rhoThird : ℝ)) ∧
        (∀ (_regular : N.data.incidence.IsRegular) (_noTwo : N.data.incidence.NoTwoOvSegments)
          (K : RawIncidence.LayerSelectionConstants),
          RawIncidence.LayerSelectionReduction M.data.layers M.wellFormed.bondOrientation K →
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
          ∃ E : Finset M.Edge, E.card = (c1215S3 sel.upper lower).card ∧
            (8 / 10 : ℝ) * (sel.rhoThird : ℝ) ≤ (E.card : ℝ) ∧
            ∀ e ∈ E, M.proposition1217IsGoodUDConnection V e ) := by
  obtain ⟨N, trace, completed, targetFull, count, labels, indices, empty, cap,
    partition, disjoint, parentOrder, unchosen, forests, components, criterion,
    bands, convex, zero, current, positive, numeric⟩ :=
    q1213_exists_actual_selected_numeric_source M member full chosen
  refine ⟨N, trace, completed, targetFull, count, labels, indices, empty, cap,
    partition, disjoint, parentOrder, unchosen, forests, components, criterion,
    bands, convex, zero, current, positive, numeric, ?_⟩
  intro regular noTwo K reduction sel numericConstants constants lower Y lowerChosen upperSelected lowerSelected geometry sourceY
  have upperSame : AtomLayer.cast trace.bounds_eq
      (AtomLayer.cast trace.bounds_eq.symm sel.upper.layerOne) = sel.upper.layerOne := by
    apply Subtype.ext
    simp only [AtomLayer.val_cast]
  have lowerSame : AtomLayer.cast trace.bounds_eq
      (AtomLayer.cast trace.bounds_eq.symm lower.layer) = lower.layer := by
    apply Subtype.ext
    simp only [AtomLayer.val_cast]
  have upperForest := forests (AtomLayer.cast trace.bounds_eq.symm sel.upper.layerOne) upperSelected sel.upper.thinIndex
  have lowerForest := forests (AtomLayer.cast trace.bounds_eq.symm lower.layer) lowerSelected lower.index
  rw [upperSame] at upperForest
  rw [lowerSame] at lowerForest
  exact q1215_actual_original_reduction_two_cleanup M N member trace chosen count
    regular noTwo targetFull (actualGlobalThinRefinement N.data N.wellFormed indices)
    positive (fun layer => (zero layer).2) empty lower Y K reduction cap sel
    numericConstants constants lowerChosen geometry upperForest lowerForest sourceY

end Boltzmann.HardSphere
