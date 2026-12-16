module

public import Boltzmann.Estimates.Prop1215ThinActualComponentBudgets
public import Boltzmann.Estimates.Prop1215ThinDenseCleanupCore
public import Boltzmann.Estimates.Prop1215ActualBoundaryNumericCleanup
public import Boltzmann.Estimates.Prop1215ActualWholeNumericComposition
public import Boltzmann.Estimates.Prop1218ActualBoundaryCompleteBand
public import Boltzmann.Estimates.Prop1218ActualBoundaryWholeGain

/-!
# Complete the actual Option 1 band and whole tally from thin inputs

The source component estimates pay the existing inner and outer constructions.
The same dense survivor gives Reduction 2 and feeds the accepted actual
12.18 tail. Literal append/replay yields a whole tally with no44, all33 good,
and total source Four loss forty times rhoThird/C5. The actual remaining
alternative and original physical Reduction 1 are retained explicitly here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

section Prop1215ActualBoundaryNumericCleanup
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents
open scoped BigOperators

theorem q1215Thin_q1215_actual_boundary_numeric_four_cleanup
    {parameters : MoleculeData.Definition320Parameters} (original N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters original)
    (trace : ODeletionPrefix original.data N.data)
    (selectedLayers : Finset (AtomLayer original.data.layers.bounds))
    (stepBudget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ selectedLayers,
      original.data.incidence.recollisionNumber original.wellFormed.bondOrientation (original.data.layers.atomsAt layer))
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments) (full : N.data.IsFull) (R : N.data.layers.Refinement)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (zeroFiber : ∀ layer : AtomLayer original.data.layers.bounds,
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))) (empty : R.deleted = ∅)
    (parent : ∀ first second, N.data.incidence.Parent first second → (R.thinLayer second).Le (R.thinLayer first))
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (lower : ThinLayer N.data.layers.bounds) (Y : Finset N.data.incidence.Atom)
    (K : LayerSelectionConstants)
    (cap : ∀ a, R.index a ≤ parameters.recollisionCap + 1)
    (sel : q1215ThinChoice N.data.layers N.wellFormed.linePathWellFormed.bondOrientation R parameters.recollisionCap K)
    (inputs : q1215ThinNumericInputs sel)
    (constants : C1215Constants N.data.layers.bounds parameters.recollisionCap K) (chosen : sel.zetaD = some lower)
    (uniqueSource : N.data.incidence.ForestUnionUniqueAttachment N.wellFormed.bondOrientation
      Y (R.atomsAtThin sel.upper.zetaU))
    (forestUpper : N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation (R.atomsAtThin sel.upper.zetaU))
    (forestLower : N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation (R.atomsAtThin lower))
    (sourceY : Y = proposition1213Y R N.wellFormed.linePathWellFormed.bondOrientation
      (N.data.layers.linesCrossingAt sel.upper.layerBelow) sel.upper.lineSet (some lower) sel.upper.zetaU) :
    let source := q1215_source_thin_setup N.data N.wellFormed R lower sel.upper.zetaU Y
    let A := R.atomsThinIcc lower sel.upper.zetaU
    let free := generalCutOutputData N.data N.wellFormed A true
    let C := q1215_actual_free_band_setup N.data N.wellFormed R lower sel.upper.zetaU Y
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
          N.data.incidence.layerSelectionIsolatedComponentNumber (R.atomsAtThin lower)
            (R.atomsAtThin sel.upper.zetaU ∪ R.atomsThinIoo lower sel.upper.zetaU) ∧
        (Q.fourCount : ℝ) ≤ 20 * K.cFive⁻¹ * (sel.rhoThird : ℝ) ∧
        (∀ sa ∈ Q.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
          M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
        C.Ycomp ⊆ Q.remaining ∧ M.yfeNoFixedEndIn Q.remaining (Q.remaining ∩ C.Ycomp) ∧
        let U := q1215_option1_terminal_partition C T
        let V := U.retain cleanup.remaining inside
        M.proposition1217IsCanonicalUD C.hbond U ∧
          M.proposition1217FullComponentNumber U ≤ N.data.incidence.bondComponentNumber (R.atomsAtThin sel.upper.zetaU) ∧
          M.proposition1217IsCanonicalUD C.hbond V ∧
          M.proposition1217FullComponentNumber V ≤ N.data.incidence.bondComponentNumber (R.atomsAtThin sel.upper.zetaU) ∧
          (∀ K ∈ M.proposition1218StageTwoLowerComponents V.state V.lower,
            2 ≤ (M.udIntactBondsBetween C.hbond V.state K V.upper).card ∨
              (M.udIntactBondsBetween C.hbond V.state K V.upper).card = 1 ∧
                ∃ n ∈ K, M.degreeIn V.state n = 3) ∧
          M.proposition1217LowerComponentsCondition V ∧
          N.data.incidence.definition1214LayerG N.wellFormed.linePathWellFormed.bondOrientation R lower sel.upper.zetaU Y ≤ M.bondComponentNumber V.lower ∧
          M.proposition1217ReductionTwo C.hbond V (sel.rhoThird : ℝ) K.cFive ∧
          ∃ E : Finset M.Edge, E.card = (q1215CoreS3 sel.upper lower).card ∧
            (8 / 10 : ℝ) * (sel.rhoThird : ℝ) ≤ (E.card : ℝ) ∧
            ∀ e ∈ E, M.proposition1217IsGoodUDConnection V e := by
  intro source A free C M
  obtain ⟨cuts, closingCuts, S, T, _outside, _sweep, _isolated, _closing, P,
    first, last, _outsideStart, _outsideEnd, _sweepStart, _sweepEnd, _sweepSteps,
    _sweepTwo, _sweepZero, _isolatedStart, _isolatedEnd, _closingStart, _closingEnd, _closingSteps,
    _closingTwo, _closingZero, pStart, pEnd, _prefixSteps, _prefixCost, _outsideBudget, _isolatedBudget,
    _prefixShapes, _finalInside, _terminal, _finalTop, _finalBottom, _prefixY, _prefixFreeY, _prefixFourY,
    canonical, _currentAttached, _upperCount, cleanup, Q, cleanupStart, inside, keep, zero,
    forms, degrees, qStart, qEnd, steps, exactCost, budget, shapes, keepY, freeY, _qFourY,
    fullCount, newCanonical, newFullCount, strong, lowerCondition, _currentG, originalG,
    E, exactCard, density, good⟩ :=
    q1215Thin_q1215_original_selection_dense_strong_cleanup N.data N.wellFormed regular noTwo full R empty
      lower sel.upper.zetaU Y parent sel cap constants chosen rfl sourceY uniqueSource forestUpper forestLower
  have upperCount := q1215Thin_q1213_actual_selected_upper_component_bound original N member trace selectedLayers
    stepBudget R positive zeroFiber K sel inputs
  have fullCast : (M.proposition1217FullComponentNumber
      ((q1215_option1_terminal_partition C T).retain cleanup.remaining inside) : ℝ) ≤
      (N.data.incidence.bondComponentNumber (R.atomsAtThin sel.upper.zetaU) : ℝ) := by
    exact_mod_cast newFullCount
  have sparse : (sel.rhoThird : ℝ) / 4 ≤ (E.card : ℝ) := by
    have nonnegative : (0 : ℝ) ≤ sel.rhoThird := Nat.cast_nonneg _
    linarith
  have sourceCost := q1215Thin_q1215_actual_selected_original_cost_bound original N member trace selectedLayers stepBudget
    R empty cap parent closed positive zeroFiber K sel inputs lower chosen Y sourceY
  have castBudget : (Q.fourCount : ℝ) ≤ (N.data.incidence.bondComponentNumber source.outside : ℝ) +
      (N.data.incidence.layerSelectionIsolatedComponentNumber (R.atomsAtThin lower)
        (R.atomsAtThin sel.upper.zetaU ∪ R.atomsThinIoo lower sel.upper.zetaU) : ℝ) := by
    exact_mod_cast budget
  exact ⟨cuts, closingCuts, S, T, P, cleanup, Q, first, last, pStart, pEnd, cleanupStart,
    inside, keep, zero, forms, degrees, qStart, qEnd, steps, exactCost, budget, castBudget.trans sourceCost, shapes,
    keepY, freeY, canonical, fullCount, newCanonical, newFullCount, strong, lowerCondition,
    originalG, ⟨newCanonical, fullCast.trans upperCount, lowerCondition, E, sparse, good⟩,
    E, exactCard, density, good⟩

end Prop1215ActualBoundaryNumericCleanup

section Prop1215ActualWholeNumericComposition
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents
open scoped BigOperators

theorem q1215Thin_q1215_actual_selected_whole_good_composition
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (parent : ∀ first second, N.data.incidence.Parent first second → (R.thinLayer second).Le (R.thinLayer first))
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (K : LayerSelectionConstants)
    (sel : q1215ThinChoice N.data.layers N.wellFormed.bondOrientation R parameters.recollisionCap K)
    (inputs : q1215ThinNumericInputs sel)
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments)
    (full : N.data.IsFull) (lower : ThinLayer N.data.layers.bounds) (selected : sel.zetaD = some lower)
    {d : ℕ} (D : N.data.incidence.SplittingData d)
    (reductionOne : ∀ V : Finset N.data.incidence.Atom, V ⊆ Finset.univ →
      ∀ B : Finset N.data.incidence.Atom, B ⊆ V →
        N.data.incidence.PieceIsThirtyThreeA V B → N.data.incidence.IsGoodPiece V B D) :
    let S := (R.atomsThinIcc lower sel.upper.zetaU)ᶜ
    let A := R.atomsThinIoi sel.upper.zetaU
    let band := generalCutOutputData N.data N.wellFormed Sᶜ true
    let fixed := generalCutOutputData N.data N.wellFormed Sᶜ false
    let bandAtoms := generalCutOutputAtomEquiv N.data N.wellFormed Sᶜ true
    let fixedAtoms := generalCutOutputAtomEquiv N.data N.wellFormed Sᶜ false
    let bandDecode := fun a : band.incidence.Atom => (bandAtoms a).val
    let fixedDecode := fun a : fixed.incidence.Atom => (fixedAtoms a).val
    let bandD := p1218_actual_output_splittingData N.data N.wellFormed Sᶜ true D
    ∀ bandT : band.incidence.proposition1217Tally,
      bandT.start = Finset.univ → bandT.fortyFourCount = 0 →
      (∀ sa ∈ bandT.steps, band.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
        band.incidence.IsGoodPiece sa.1 sa.2 bandD) →
      ∃ (nativeT : fixed.incidence.proposition1217Tally)
          (P : N.data.incidence.proposition1217Run) (Q T : N.data.incidence.proposition1217Tally),
        nativeT.start = Finset.univ ∧ nativeT.thirtyThreeBCount = 0 ∧ nativeT.fortyFourCount = 0 ∧
        P.start = Finset.univ ∧ P.remaining = S ∧
        P.steps = bandT.steps.map (fun sa => (Finset.univ \ (Sᶜ \ sa.1.image bandDecode), sa.2.image bandDecode)) ∧
        Q.start = S ∧ Q.steps = nativeT.steps.map (fun sa => (sa.1.image fixedDecode, sa.2.image fixedDecode)) ∧
        Q.thirtyThreeBCount = 0 ∧ Q.fortyFourCount = 0 ∧
        T.start = Finset.univ ∧ T.steps = P.steps ++ Q.steps ∧ T.fortyFourCount = 0 ∧
        T.fourCount = bandT.fourCount + nativeT.fourCount ∧
        nativeT.fourCount ≤ N.data.incidence.bondComponentNumber A +
          (Finset.univ.filter (fun c : N.data.incidence.BondComponent Finset.univ =>
            (∀ a ∈ N.data.incidence.toyBondComponentAtoms Finset.univ c,
              N.data.incidence.degreeIn Finset.univ a = 4) ∧
            N.data.incidence.toyBondComponentAtoms Finset.univ c ⊆ S)).card ∧
        (nativeT.fourCount : ℝ) ≤ 20 * K.cFive⁻¹ * (sel.rhoThird : ℝ) ∧
        (T.fourCount : ℝ) ≤ (bandT.fourCount : ℝ) + 20 * K.cFive⁻¹ * (sel.rhoThird : ℝ) ∧
        (∀ sa ∈ T.steps, N.data.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
          sa.2 ⊆ Sᶜ ∧ N.data.incidence.IsGoodPiece sa.1 sa.2 D) ∧
        (∀ sa ∈ T.steps, N.data.incidence.PieceIsThirtyThree sa.1 sa.2 →
          N.data.incidence.IsGoodPiece sa.1 sa.2 D) ∧
        bandT.steps.countP (fun sa => decide (band.incidence.PieceIsThirtyThree sa.1 sa.2)) ≤ T.goodCount D ∧
        bandT.goodCount bandD ≤ T.goodCount D := by
  intro S A band fixed bandAtoms fixedAtoms bandDecode fixedDecode bandD bandT bandStart bandNo44 bandGoodB
  have loHi := ThinLayer.le_of_lt (ThinLayer.lt_of_le_of_lt (sel.zetaD_le lower selected) sel.upper.zetaZero_lt)
  obtain ⟨_, _, inside, _⟩ := q1215_actual_thin_band_partition
    N.data.incidence R empty lower sel.upper.zetaU loHi
  obtain ⟨noTop, noBottom⟩ := q1215_actual_thin_band_no_fixed_sides
    N.data.incidence R N.wellFormed.linePathWellFormed full empty parent lower sel.upper.zetaU loHi
  have convex : ∀ a ∈ Sᶜ, ∀ b ∈ Sᶜ, ∀ c,
      Relation.TransGen N.data.incidence.Parent a c →
      Relation.TransGen N.data.incidence.Parent c b → c ∈ Sᶜ := by
    simpa only [S, compl_compl] using q1215_actual_thin_band_parent_convex
      N.data.incidence R empty parent lower sel.upper.zetaU
  obtain ⟨nativeT, P, Q, T, nativeStart, nativeNoB, nativeNo44, pStart, pEnd, pSteps,
    qStart, qSteps, qNoB, qNo44, tStart, tSteps, no44, exactCost, nativeBudget,
    goodB, allGoodPairs, rawGain, fullGain⟩ :=
    q1215_actual_band_full_good_composition N.data N.wellFormed regular noTwo S A inside
      noTop noBottom convex D reductionOne bandT bandStart bandNo44 bandGoodB
  have sourceCost := q1215Thin_q1215_actual_half_outer_cost_bound M N member trace chosen budget R empty cap
    parent closed positive K sel inputs S
  have castBudget : (nativeT.fourCount : ℝ) ≤ (N.data.incidence.bondComponentNumber A : ℝ) +
      ((Finset.univ.filter (fun component : N.data.incidence.BondComponent Finset.univ =>
        (∀ atom ∈ N.data.incidence.toyBondComponentAtoms Finset.univ component,
          N.data.incidence.degreeIn Finset.univ atom = 4) ∧
        N.data.incidence.toyBondComponentAtoms Finset.univ component ⊆ S)).card : ℝ) := by
    exact_mod_cast nativeBudget
  have numericCost := castBudget.trans sourceCost
  have wholeCost : (T.fourCount : ℝ) ≤ (bandT.fourCount : ℝ) + 20 * K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
    rw [exactCost, Nat.cast_add]
    linarith
  exact ⟨nativeT, P, Q, T, nativeStart, nativeNoB, nativeNo44, pStart, pEnd, pSteps,
    qStart, qSteps, qNoB, qNo44, tStart, tSteps, no44, exactCost, nativeBudget,
    numericCost, wholeCost, goodB, allGoodPairs, rawGain, fullGain⟩

end Prop1215ActualWholeNumericComposition

section Prop1218ActualBoundaryCompleteBand
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open scoped BigOperators

theorem q1215Thin_q1218_actual_boundary_complete_band
    {parameters : MoleculeData.Definition320Parameters} (original N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters original)
    (trace : ODeletionPrefix original.data N.data)
    (selectedLayers : Finset (AtomLayer original.data.layers.bounds))
    (stepBudget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ selectedLayers,
      original.data.incidence.recollisionNumber original.wellFormed.bondOrientation (original.data.layers.atomsAt layer))
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments) (full : N.data.IsFull) (R : N.data.layers.Refinement)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (zeroFiber : ∀ layer : AtomLayer original.data.layers.bounds,
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))) (empty : R.deleted = ∅)
    (parent : ∀ first second, N.data.incidence.Parent first second → (R.thinLayer second).Le (R.thinLayer first))
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (lower : ThinLayer N.data.layers.bounds) (Y : Finset N.data.incidence.Atom)
    (K : LayerSelectionConstants)
    (cap : ∀ a, R.index a ≤ parameters.recollisionCap + 1)
    (sel : q1215ThinChoice N.data.layers N.wellFormed.linePathWellFormed.bondOrientation R parameters.recollisionCap K)
    (inputs : q1215ThinNumericInputs sel)
    (constants : C1215Constants N.data.layers.bounds parameters.recollisionCap K) (chosen : sel.zetaD = some lower)
    (uniqueSource : N.data.incidence.ForestUnionUniqueAttachment N.wellFormed.bondOrientation
      Y (R.atomsAtThin sel.upper.zetaU))
    (forestUpper : N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation (R.atomsAtThin sel.upper.zetaU))
    (forestLower : N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation (R.atomsAtThin lower))
    (sourceY : Y = proposition1213Y R N.wellFormed.linePathWellFormed.bondOrientation
      (N.data.layers.linesCrossingAt sel.upper.layerBelow) sel.upper.lineSet (some lower) sel.upper.zetaU) :
    let source := q1215_source_thin_setup N.data N.wellFormed R lower sel.upper.zetaU Y
    let A := R.atomsThinIcc lower sel.upper.zetaU
    let free := generalCutOutputData N.data N.wellFormed A true
    let C := q1215_actual_free_band_setup N.data N.wellFormed R lower sel.upper.zetaU Y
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
          N.data.incidence.layerSelectionIsolatedComponentNumber (R.atomsAtThin lower)
            (R.atomsAtThin sel.upper.zetaU ∪ R.atomsThinIoo lower sel.upper.zetaU) ∧
        (Q.fourCount : ℝ) ≤ 20 * K.cFive⁻¹ * (sel.rhoThird : ℝ) ∧
        (∀ sa ∈ Q.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
          M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
        C.Ycomp ⊆ Q.remaining ∧ M.yfeNoFixedEndIn Q.remaining (Q.remaining ∩ C.Ycomp) ∧
        let U := q1215_option1_terminal_partition C T
        let V := U.retain cleanup.remaining inside
        M.proposition1217IsCanonicalUD C.hbond U ∧
          M.proposition1217FullComponentNumber U ≤ N.data.incidence.bondComponentNumber (R.atomsAtThin sel.upper.zetaU) ∧
          M.proposition1217IsCanonicalUD C.hbond V ∧
          M.proposition1217FullComponentNumber V ≤ N.data.incidence.bondComponentNumber (R.atomsAtThin sel.upper.zetaU) ∧
          (∀ K ∈ M.proposition1218StageTwoLowerComponents V.state V.lower,
            2 ≤ (M.udIntactBondsBetween C.hbond V.state K V.upper).card ∨
              (M.udIntactBondsBetween C.hbond V.state K V.upper).card = 1 ∧
                ∃ n ∈ K, M.degreeIn V.state n = 3) ∧
          M.proposition1217LowerComponentsCondition V ∧
          N.data.incidence.definition1214LayerG N.wellFormed.linePathWellFormed.bondOrientation R lower sel.upper.zetaU Y ≤ M.bondComponentNumber V.lower ∧
          M.proposition1217ReductionTwo C.hbond V (sel.rhoThird : ℝ) K.cFive ∧
          ∃ E : Finset M.Edge, E.card = (q1215CoreS3 sel.upper lower).card ∧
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
                R lower sel.upper.zetaU Y) cTwo cThree (sel.rhoThird : ℝ) →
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
                proposition1217Gain d (complete.goodCount bandD) complete.fourCount := by
  intro source A free C M
  obtain ⟨cuts, closingCuts, S, T, P, cleanup, Q, first, last, pStart, pEnd, cleanupStart,
    inside, keep, zeroCount, forms, degrees, qStart, qEnd, steps, exactCost, budget, numericFour, shapes,
    keepY, freeY, canonical, fullCount, newCanonical, newFullCount, strong, lowerCondition,
    originalG, reductionTwo, E, exactCard, density, good⟩ :=
    q1215Thin_q1215_actual_boundary_numeric_four_cleanup original N member trace selectedLayers stepBudget
      regular noTwo full R positive zeroFiber empty parent closed lower Y K cap sel
      inputs constants chosen uniqueSource forestUpper forestLower sourceY
  let wfFree := generalCutOutputData_wellFormed N.data N.wellFormed A true
  have regularFree := generalCutOutputData_isRegular N.data N.wellFormed A regular true
  have noTwoFree := p1218_actual_output_noTwoOvSegments N.data N.wellFormed noTwo A true
  let V := (q1215_option1_terminal_partition C T).retain cleanup.remaining inside
  obtain ⟨nativeReduction, nativeCount⟩ := q1218_actual_current_native_entry
    free wfFree regularFree C.hbond V reductionTwo strong
  have nativeG := originalG.trans nativeCount
  refine ⟨cuts, closingCuts, S, T, P, cleanup, Q, first, last, pStart, pEnd, cleanupStart,
    inside, keep, zeroCount, forms, degrees, qStart, qEnd, steps, exactCost, budget, numericFour, shapes,
    keepY, freeY, canonical, fullCount, newCanonical, newFullCount, strong, lowerCondition,
    originalG, reductionTwo, E, exactCard, density, good, ?_⟩
  intro d D cTwo cThree cFour bandD threePower fourPower fivePower reductionOne alternative large
  have bandConvex := q1215_actual_thin_band_parent_convex N.data.incidence R empty parent lower sel.upper.zetaU
  have freeReductionOne := q1218_actual_free_original_reductionOne
    N.data N.wellFormed regular A bandConvex D reductionOne
  obtain ⟨tail, tailStart, no44, goodB, gain⟩ :=
    q1218_actual_current_native_original_tail free wfFree regularFree noTwoFree C.hbond V
      (N.data.incidence.definition1214LayerG N.wellFormed.bondOrientation R lower sel.upper.zetaU Y)
      threePower fourPower fivePower reductionTwo bandD
      (fun H _ B contained shape => freeReductionOne H B contained shape)
      (Nat.cast_nonneg _) alternative large nativeReduction nativeG
  have middle : tail.start = Q.remaining := tailStart.trans qEnd.symm
  let complete := Q.appendTally tail middle
  obtain ⟨completeStart, completeSteps, completeFour, completeCost, fullGood, completeNo44,
    completeGoodB, completeGain⟩ :=
    q1218_actual_numeric_prefix_append Q shapes tail middle no44 bandD goodB numericFour gain
  exact ⟨tail, complete, tailStart, completeStart.trans qStart, completeSteps, completeFour,
    completeCost, fullGood, completeNo44, completeGoodB, gain, completeGain⟩

end Prop1218ActualBoundaryCompleteBand

section Prop1218ActualBoundaryWholeGain
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open scoped BigOperators

theorem q1215Thin_q1218_actual_boundary_whole_gain
    {parameters : MoleculeData.Definition320Parameters} (original N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters original)
    (trace : ODeletionPrefix original.data N.data)
    (selectedLayers : Finset (AtomLayer original.data.layers.bounds))
    (stepBudget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ selectedLayers,
      original.data.incidence.recollisionNumber original.wellFormed.bondOrientation (original.data.layers.atomsAt layer))
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments) (full : N.data.IsFull) (R : N.data.layers.Refinement)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (zeroFiber : ∀ layer : AtomLayer original.data.layers.bounds,
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))) (empty : R.deleted = ∅)
    (parent : ∀ first second, N.data.incidence.Parent first second → (R.thinLayer second).Le (R.thinLayer first))
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (lower : ThinLayer N.data.layers.bounds) (Y : Finset N.data.incidence.Atom)
    (K : LayerSelectionConstants)
    (cap : ∀ a, R.index a ≤ parameters.recollisionCap + 1)
    (sel : q1215ThinChoice N.data.layers N.wellFormed.linePathWellFormed.bondOrientation R parameters.recollisionCap K)
    (inputs : q1215ThinNumericInputs sel)
    (constants : C1215Constants N.data.layers.bounds parameters.recollisionCap K) (chosen : sel.zetaD = some lower)
    (uniqueSource : N.data.incidence.ForestUnionUniqueAttachment N.wellFormed.bondOrientation
      Y (R.atomsAtThin sel.upper.zetaU))
    (forestUpper : N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation (R.atomsAtThin sel.upper.zetaU))
    (forestLower : N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation (R.atomsAtThin lower))
    (sourceY : Y = proposition1213Y R N.wellFormed.linePathWellFormed.bondOrientation
      (N.data.layers.linesCrossingAt sel.upper.layerBelow) sel.upper.lineSet (some lower) sel.upper.zetaU) :
    let source := q1215_source_thin_setup N.data N.wellFormed R lower sel.upper.zetaU Y
    let A := R.atomsThinIcc lower sel.upper.zetaU
    let free := generalCutOutputData N.data N.wellFormed A true
    let C := q1215_actual_free_band_setup N.data N.wellFormed R lower sel.upper.zetaU Y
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
          N.data.incidence.layerSelectionIsolatedComponentNumber (R.atomsAtThin lower)
            (R.atomsAtThin sel.upper.zetaU ∪ R.atomsThinIoo lower sel.upper.zetaU) ∧
        (Q.fourCount : ℝ) ≤ 20 * K.cFive⁻¹ * (sel.rhoThird : ℝ) ∧
        (∀ sa ∈ Q.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
          M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
        C.Ycomp ⊆ Q.remaining ∧ M.yfeNoFixedEndIn Q.remaining (Q.remaining ∩ C.Ycomp) ∧
        let U := q1215_option1_terminal_partition C T
        let V := U.retain cleanup.remaining inside
        M.proposition1217IsCanonicalUD C.hbond U ∧
          M.proposition1217FullComponentNumber U ≤ N.data.incidence.bondComponentNumber (R.atomsAtThin sel.upper.zetaU) ∧
          M.proposition1217IsCanonicalUD C.hbond V ∧
          M.proposition1217FullComponentNumber V ≤ N.data.incidence.bondComponentNumber (R.atomsAtThin sel.upper.zetaU) ∧
          (∀ K ∈ M.proposition1218StageTwoLowerComponents V.state V.lower,
            2 ≤ (M.udIntactBondsBetween C.hbond V.state K V.upper).card ∨
              (M.udIntactBondsBetween C.hbond V.state K V.upper).card = 1 ∧
                ∃ n ∈ K, M.degreeIn V.state n = 3) ∧
          M.proposition1217LowerComponentsCondition V ∧
          N.data.incidence.definition1214LayerG N.wellFormed.linePathWellFormed.bondOrientation R lower sel.upper.zetaU Y ≤ M.bondComponentNumber V.lower ∧
          M.proposition1217ReductionTwo C.hbond V (sel.rhoThird : ℝ) K.cFive ∧
          ∃ E : Finset M.Edge, E.card = (q1215CoreS3 sel.upper lower).card ∧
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
                R lower sel.upper.zetaU Y) cTwo cThree (sel.rhoThird : ℝ) →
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
                  proposition1217Gain d (whole.goodCount D) whole.fourCount := by
  intro source A free C M
  obtain ⟨cuts, closingCuts, S, T, P, cleanup, Q, first, last, pStart, pEnd, cleanupStart,
    inside, keep, zeroCount, forms, degrees, qStart, qEnd, steps, exactCost, budget, numericFour, shapes,
    keepY, freeY, canonical, fullCount, newCanonical, newFullCount, strong, lowerCondition,
    originalG, reductionTwo, E, exactCard, density, good, completion⟩ :=
    q1215Thin_q1218_actual_boundary_complete_band original N member trace selectedLayers stepBudget
      regular noTwo full R positive zeroFiber empty parent closed lower Y K cap sel
      inputs constants chosen uniqueSource forestUpper forestLower sourceY
  let V := (q1215_option1_terminal_partition C T).retain cleanup.remaining inside
  refine ⟨cuts, closingCuts, S, T, P, cleanup, Q, first, last, pStart, pEnd, cleanupStart,
    inside, keep, zeroCount, forms, degrees, qStart, qEnd, steps, exactCost, budget, numericFour, shapes,
    keepY, freeY, canonical, fullCount, newCanonical, newFullCount, strong, lowerCondition,
    originalG, reductionTwo, E, exactCard, density, good, ?_⟩
  intro d D cTwo cThree cFour bandD threePower fourPower fivePower reductionOne alternative large
  obtain ⟨tail, complete, tailStart, completeStart, completeSteps, completeFour, completeCost,
    innerGood, completeNo44, completeGoodB, gain, innerGain⟩ :=
    completion d D cTwo cThree cFour threePower fourPower fivePower reductionOne alternative large
  have compose := q1215Thin_q1215_actual_selected_whole_good_composition original N member trace selectedLayers stepBudget
    R empty cap parent closed positive K sel inputs regular noTwo full
    lower chosen D reductionOne
  dsimp only at compose
  rw [compl_compl] at compose
  obtain ⟨nativeOuter, replayed, outer, whole, nativeStart, nativeNoB, nativeNo44,
    replayStart, replayEnd, replaySteps, outerStart, outerSteps, outerNoB, outerNo44,
    wholeStart, wholeSteps, wholeNo44, wholeFour, _nativeBudget, nativeCost, wholeCost,
    wholeGoodB, wholeAllPairs, _rawGood, fullGood⟩ :=
    compose complete completeStart completeNo44 completeGoodB
  have fullCost : (whole.fourCount : ℝ) ≤ (tail.fourCount : ℝ) +
      40 * K.cFive⁻¹ * (sel.rhoThird : ℝ) := by linarith only [wholeCost, completeCost]
  have fullTailGood : tail.goodCount bandD ≤ whole.goodCount D := innerGood.trans fullGood
  have wholeGain : (cFour⁻¹ - (d : ℝ) * (40 * K.cFive⁻¹)) * (sel.rhoThird : ℝ) ≤
      proposition1217Gain d (whole.goodCount D) whole.fourCount := by
    have positive := upsilon_pos d
    have weighted := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr fullTailGood)
      (show 0 ≤ upsilon d / 2 by positivity)
    have weightedCost := mul_le_mul_of_nonneg_left fullCost (Nat.cast_nonneg d)
    unfold proposition1217Equation1226 proposition1217Gain at gain
    unfold proposition1217Gain
    nlinarith only [gain, weighted, weightedCost]
  exact ⟨tail, complete, tailStart, completeStart, completeSteps, completeFour, completeCost,
    innerGood, completeNo44, completeGoodB, gain, innerGain,
    nativeOuter, replayed, outer, whole, nativeStart, nativeNoB, nativeNo44,
    replayStart, replayEnd, replaySteps, outerStart, outerSteps, outerNoB, outerNo44,
    wholeStart, wholeSteps, wholeNo44, wholeFour, nativeCost, fullCost,
    wholeGoodB, wholeAllPairs, fullGood, fullTailGood, wholeGain⟩

end Prop1218ActualBoundaryWholeGain

end Boltzmann.HardSphere
