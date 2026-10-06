module

public import Boltzmann.Estimates.Prop1217NoneSmallMiddleNumeric
public import Boltzmann.Estimates.Prop1217ActualNoneCompleteLinks

/-!
# Actual none-band complete cutting with the original numerical Four bound

The actual smallness stop pays the original outside count and the same
original source pays the upper count. Apply these to the complete actual
none-band execution, preserving its prefix, tail, original physical data,
Y invariants and actual linked good-piece conclusions. The Four bound is
constructed here, not supplied as a numerical output premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents
open scoped BigOperators

/-- The same original source, actual prefix and smallness stop construct
a complete none-band tally with Four at most 20 C5^-1 rhoThird. -/
theorem q1217_actual_none_small_complete_numeric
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
    (zero : ∀ layer : AtomLayer M.data.layers.bounds,
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)))
    (K : LayerSelectionConstants)
    (reduction : LayerSelectionReduction M.data.layers M.wellFormed.bondOrientation K)
    (sel : Definition1212 N.data.layers N.wellFormed.bondOrientation R parameters.recollisionCap K)
    (constants : b1213ConstantRelations K sel.upper.layerBelow.val sel.upper.thinIndex
      (b1213Exponent sel) parameters.recollisionCap)
    (selected : sel.zetaD = none)
    (small : (sel.upper.vStar (layerSelectionLowestThin N.data.layers.bounds) : ℝ) ≤
      K.cFive⁻¹ * (sel.upper.rhoSecond : ℝ))
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments)
    (full : N.data.IsFull)
    (forestUpper : N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation
      (R.atomsAtThin sel.upper.zetaU))
    {d : ℕ} (D : N.data.incidence.SplittingData d)
    (reductionOne : ∀ H : Finset N.data.incidence.Atom, H ⊆ Finset.univ →
      ∀ B : Finset N.data.incidence.Atom, B ⊆ H →
        N.data.incidence.PieceIsThirtyThreeA H B → N.data.incidence.IsGoodPiece H B D) :
    let Y := proposition1213Y R N.wellFormed.linePathWellFormed.bondOrientation
      (N.data.layers.linesCrossingAt sel.upper.layerBelow) sel.upper.lineSet none sel.upper.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin N.data.layers.bounds) sel.upper.zetaU
    let free := generalCutOutputData N.data N.wellFormed A true
    let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
    let nativeY := Finset.univ.filter (fun a : free.incidence.Atom => (atoms a).val ∈ Y)
    let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
    ∃ (P : free.incidence.proposition1217Run) (tail : free.incidence.proposition1217Tally)
        (middle : tail.start = P.remaining),
      P.start = Finset.univ ∧ nativeY ⊆ P.remaining ∧
      (∀ a ∈ nativeY, free.incidence.degreeIn P.remaining a = 4) ∧
      (∀ a ∈ P.remaining, free.incidence.degreeIn P.remaining a ≠ 2) ∧
      P.fourCount ≤ N.data.incidence.bondComponentNumber (R.atomsThinIio sel.upper.zetaU \ Y) ∧
      tail.thirtyThreeBCount = 0 ∧ tail.fortyFourCount = 0 ∧
      tail.fourCount ≤ N.data.incidence.bondComponentNumber (R.atomsAtThin sel.upper.zetaU) ∧
      let T := P.appendTally tail middle
      T.start = Finset.univ ∧ T.steps = P.steps ++ tail.steps ∧
      T.fourCount = P.fourCount + tail.fourCount ∧
      T.fourCount ≤ N.data.incidence.bondComponentNumber (R.atomsThinIio sel.upper.zetaU \ Y) +
        N.data.incidence.bondComponentNumber (R.atomsAtThin sel.upper.zetaU) ∧
      (T.fourCount : ℝ) ≤ 20 * K.cFive⁻¹ * (sel.rhoThird : ℝ) ∧
      ∀ first second : free.incidence.BottomEnd, first ≠ second →
        free.incidence.edgeForm first.val ≠ .emptyEnd →
        free.incidence.edgeForm second.val ≠ .emptyEnd →
        free.incidence.SegmentIntact P.remaining first.val →
        Sym2.mk first second ∈ free.links.linkPairFinset →
        ∃ sa ∈ T.steps,
          free.incidence.IsGoodPiece sa.1 sa.2
            (q1217_actual_tally_splittingData (q1217_inherited_link_splittingData nativeD free.links) T) ∧
          (sa.2 ∩ (free.incidence.segmentAtoms first.val ∪
            free.incidence.segmentAtoms second.val)).Nonempty := by
  intro Y A free atoms nativeY nativeD
  obtain ⟨P, tail, middle, start, keep, fourY, terminal, prefixBound, noB, no44, tailBound,
    fullStart, steps, cost, sourceBound, good⟩ :=
    q1217_actual_none_complete_linked_tally N.data N.wellFormed regular noTwo full R empty parent
      sel.upper forestUpper D reductionOne
  have outsideBound : (N.data.incidence.bondComponentNumber (R.atomsThinIio sel.upper.zetaU \ Y) : ℝ) ≤
      10 * K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
    simpa only [selected, b1213Middle_none] using
      q1217_actual_none_small_middle_bound M N member trace chosen budget R empty cap parent closed
        positive zero K reduction sel constants selected small
  have upperBound := q1213_actual_selected_upper_component_bound M N member trace chosen budget R
    positive zero K reduction sel constants
  have castCost : ((P.appendTally tail middle).fourCount : ℝ) ≤
      (N.data.incidence.bondComponentNumber (R.atomsThinIio sel.upper.zetaU \ Y) : ℝ) +
      (N.data.incidence.bondComponentNumber (R.atomsAtThin sel.upper.zetaU) : ℝ) := by
    exact_mod_cast sourceBound
  refine ⟨P, tail, middle, start, keep, fourY, terminal, prefixBound, noB, no44, tailBound,
    fullStart, steps, cost, sourceBound, ?_, good⟩
  linarith

end Boltzmann.HardSphere
