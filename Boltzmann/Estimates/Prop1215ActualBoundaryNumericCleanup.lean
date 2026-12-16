module

public import Boltzmann.Estimates.Prop1213ActualNumericSource
public import Boltzmann.Estimates.Prop1215OriginalSelectionDenseCleanup
public import Boltzmann.Estimates.Prop1215ActualFourSourceBudget

/-!
# The same actual original cleanup has its numerical Four budget

Generate the actual boundary cleanup once from the original selection.
Derive Reduction 2 using its full-upper budget and original S3 good family.
Original physical source laws and the actual deletion cost also give
Q.fourCount <= 20 C5^-1 rhoThird on the SAME run and partition.
No Opt1Geometry or final numerical or Reduction 2 premise is required.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents
open scoped BigOperators

/-- Build one actual cleanup with all prior conclusions and the numerical
Four count, using the original source laws rather than an assumed bound. -/
theorem q1215_actual_boundary_numeric_four_cleanup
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
    (originalReduction : LayerSelectionReduction original.data.layers original.wellFormed.bondOrientation K) (cap : ∀ a, R.index a ≤ parameters.recollisionCap + 1)
    (sel : Definition1212 N.data.layers N.wellFormed.linePathWellFormed.bondOrientation R parameters.recollisionCap K)
    (numericConstants : b1213ConstantRelations K sel.upper.layerBelow.1 sel.upper.thinIndex
      (b1213Exponent sel) parameters.recollisionCap)
    (constants : C1215Constants N.data.layers.bounds parameters.recollisionCap K) (chosen : sel.zetaD = some lower)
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
          ∃ E : Finset M.Edge, E.card = (c1215S3 sel.upper lower).card ∧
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
    q1215_original_selection_dense_strong_cleanup N.data N.wellFormed regular noTwo full R empty
      lower sel.upper.zetaU Y parent sel cap constants chosen rfl sourceY forestUpper forestLower
  have upperCount := q1213_actual_selected_upper_component_bound original N member trace selectedLayers
    stepBudget R positive zeroFiber K originalReduction sel numericConstants
  have fullCast : (M.proposition1217FullComponentNumber
      ((q1215_option1_terminal_partition C T).retain cleanup.remaining inside) : ℝ) ≤
      (N.data.incidence.bondComponentNumber (R.atomsAtThin sel.upper.zetaU) : ℝ) := by
    exact_mod_cast newFullCount
  have sparse : (sel.rhoThird : ℝ) / 4 ≤ (E.card : ℝ) := by
    have nonnegative : (0 : ℝ) ≤ sel.rhoThird := Nat.cast_nonneg _
    linarith
  have sourceCost := q1215_actual_selected_original_cost_bound original N member trace selectedLayers stepBudget
    R empty cap parent closed positive zeroFiber K originalReduction sel numericConstants lower chosen Y sourceY
  have castBudget : (Q.fourCount : ℝ) ≤ (N.data.incidence.bondComponentNumber source.outside : ℝ) +
      (N.data.incidence.layerSelectionIsolatedComponentNumber (R.atomsAtThin lower)
        (R.atomsAtThin sel.upper.zetaU ∪ R.atomsThinIoo lower sel.upper.zetaU) : ℝ) := by
    exact_mod_cast budget
  exact ⟨cuts, closingCuts, S, T, P, cleanup, Q, first, last, pStart, pEnd, cleanupStart,
    inside, keep, zero, forms, degrees, qStart, qEnd, steps, exactCost, budget, castBudget.trans sourceCost, shapes,
    keepY, freeY, canonical, fullCount, newCanonical, newFullCount, strong, lowerCondition,
    originalG, ⟨newCanonical, fullCast.trans upperCount, lowerCondition, E, sparse, good⟩,
    E, exactCard, density, good⟩

end Boltzmann.HardSphere
