module

public import Boltzmann.Estimates.Prop1213ActualNumericSource
public import Boltzmann.Molecule.Cutting.Prop1215OriginalDenseCleanup

/-!
# The actual original-selection cleanup supplies Reduction 2

Generate the original-selected-Y dense cleanup once. Its literal full
upper component count is bounded by the same target's upper thin count,
now derived from the original physical source and actual deletion cost.
The same good edge family supplies the printed rho'''/4 density. Thus the
entire Reduction 2 record is constructed internally on the SAME retained
UD partition. Original Option 1 geometry and the stated structural fiber
source laws remain explicit; no final numerical or Reduction 2 oracle is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents
open scoped BigOperators

/-- The same actual cleanup and good family satisfy all of Reduction 2,
while every original cost and structural conclusion is retained. -/
theorem q1215_actual_original_reduction_two_cleanup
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
    (lower : ThinLayer N.data.layers.bounds) (Y : Finset N.data.incidence.Atom)
    (K : LayerSelectionConstants)
    (originalReduction : LayerSelectionReduction original.data.layers original.wellFormed.bondOrientation K) (cap : ∀ a, R.index a ≤ parameters.recollisionCap + 1)
    (sel : Definition1212 N.data.layers N.wellFormed.linePathWellFormed.bondOrientation R parameters.recollisionCap K)
    (numericConstants : b1213ConstantRelations K sel.upper.layerBelow.1 sel.upper.thinIndex
      (b1213Exponent sel) parameters.recollisionCap)
    (constants : C1215Constants N.data.layers.bounds parameters.recollisionCap K) (chosen : sel.zetaD = some lower)
    (geometry : N.data.incidence.Opt1Geometry (q1215_source_thin_setup N.data N.wellFormed R lower sel.upper.zetaU Y))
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
          N.data.incidence.layerSelectionIsolatedComponentNumber (R.atomsAtThin lower)
            (R.atomsAtThin sel.upper.zetaU ∪ R.atomsThinIoo lower sel.upper.zetaU) ∧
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
  obtain ⟨cuts, closingCuts, S, T, P, cleanup, Q, first, last, pStart, pEnd, cleanupStart,
    inside, keep, zero, forms, degrees, qStart, qEnd, steps, exactCost, budget, shapes,
    keepY, freeY, canonical, fullCount, newCanonical, newFullCount, strong, lowerCondition,
    originalG, E, exactCard, density, good⟩ :=
    q1215_original_selected_dense_cleanup N.data N.wellFormed regular noTwo full R empty lower Y
      parameters.recollisionCap K cap sel constants chosen geometry forestUpper forestLower sourceY
  have upperCount := q1213_actual_selected_upper_component_bound original N member trace selectedLayers
    stepBudget R positive zeroFiber K originalReduction sel numericConstants
  have fullCast : (M.proposition1217FullComponentNumber
      ((q1215_option1_terminal_partition C T).retain cleanup.remaining inside) : ℝ) ≤
      (N.data.incidence.bondComponentNumber (R.atomsAtThin sel.upper.zetaU) : ℝ) := by
    exact_mod_cast newFullCount
  have sparse : (sel.rhoThird : ℝ) / 4 ≤ (E.card : ℝ) := by
    have nonnegative : (0 : ℝ) ≤ sel.rhoThird := Nat.cast_nonneg _
    linarith
  exact ⟨cuts, closingCuts, S, T, P, cleanup, Q, first, last, pStart, pEnd, cleanupStart,
    inside, keep, zero, forms, degrees, qStart, qEnd, steps, exactCost, budget, shapes,
    keepY, freeY, canonical, fullCount, newCanonical, newFullCount, strong, lowerCondition,
    originalG, ⟨newCanonical, fullCast.trans upperCount, lowerCondition, E, sparse, good⟩,
    E, exactCard, density, good⟩

end Boltzmann.HardSphere
