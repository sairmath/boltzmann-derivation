module

public import Boltzmann.Estimates.Prop1217ActualSomeLowerPhysicalEquation
public import Boltzmann.Estimates.Prop1217ActualPrefixTallyPhysical

/-!
# Both some-lower cases use the original pre-deletion physical source

Read the supplied original physical variables through the genuine
O-deletion prefix, then run the proved some-lower dichotomy. The chosen
whole-N tally generates its own true final history. All original phase,
clock, layer and initial-link readers are exposed alongside (12.11).
There is no weak-count case or RemainingAlternative premise. The original
physical Reduction 1 on the current N remains the standing reduction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

/-- The complete some-lower tally has exact original physical readers,
its own actual history, all 33 good, no 44 and original-density (12.11).
Neither a weak-case hypothesis nor a native remaining alternative is an input. -/
theorem q1217_actual_some_lower_original_physical_equation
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
      (N.data.layers.linesCrossingAt sel.upper.layerBelow) sel.upper.lineSet (some lower) sel.upper.zetaU)
    {d : ℕ} (originalD : original.data.incidence.SplittingData d) (cTwo cThree cFour cEight : ℝ)
    (threePower : cThree = cTwo ^ 100) (fourPower : cFour = cThree ^ 100)
    (fivePower : K.cFive = cFour ^ 100)
    (reductionOne : ∀ H : Finset N.data.incidence.Atom, H ⊆ Finset.univ →
      ∀ B : Finset N.data.incidence.Atom, B ⊆ H →
        N.data.incidence.PieceIsThirtyThreeA H B → N.data.incidence.IsGoodPiece H B (q1218_actual_prefix_splittingData trace originalD))
    (large : max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)))
      (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
        (upsilon d / 2 * (upsilon d ^ 2 / 10000000))))
        (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo)
    (eightOrder : K.cFive ≤ cEight)
    (scale : b1213Scale K sel.upper.layerBelow.val sel.upper.thinIndex (b1213Exponent sel) ≤ cEight)
    (presentations : original.data.incidence.Definition73AtomBranchPresentationFamily)
    (contact : ∀ atom, ((fun e => (originalD.x e, originalD.v e)), originalD.t) ∈
      (presentations atom).definition73RegularContactStateSet originalD.eps) :
    ∃ whole : N.data.incidence.proposition1217Tally,
      whole.start = Finset.univ ∧ whole.fortyFourCount = 0 ∧
      let actual := q1217_actual_prefix_tally_splittingData trace originalD whole
      actual.eps = originalD.eps ∧
        (∀ n, actual.t n = originalD.t (trace.retainedAtomEmbedding n)) ∧
        (∀ n, actual.layer n = originalD.layer (trace.retainedAtomEmbedding n)) ∧
        (∀ edge, (actual.x (trace.edgeMap edge), actual.v (trace.edgeMap edge)) =
          (originalD.x edge, originalD.v edge)) ∧
        (∀ port, (actual.x (N.data.incidence.portEdge port), actual.v (N.data.incidence.portEdge port)) =
          (originalD.x (original.data.incidence.portEdge (q1218_actual_prefix_portEmbedding trace port)),
            originalD.v (original.data.incidence.portEdge (q1218_actual_prefix_portEmbedding trace port)))) ∧
        (∀ e f : N.data.incidence.BottomEnd, actual.initialLink e.val f.val ↔
          originalD.initialLink ((q1218_actual_prefix_bottomEndEquiv trace).symm e).val
            ((q1218_actual_prefix_bottomEndEquiv trace).symm f).val) ∧
        (∀ A B, actual.precedesCut A B ↔ N.data.incidence.CutPrecedes
          (q1217StepsCutTree N.data.incidence whole.steps) A B) ∧
        (∀ sa ∈ whole.steps, ∀ p, actual.freeEndOrBondIn sa.2 p ↔
          N.data.incidence.portAtom p ∈ sa.2 ∧
            (N.data.incidence.piecePortForm sa.1 sa.2 p = .bond ∨
              N.data.incidence.piecePortForm sa.1 sa.2 p = .nonemptyEnd .free)) ∧
        (∀ sa ∈ whole.steps, N.data.incidence.PieceIsThirtyThree sa.1 sa.2 →
          N.data.incidence.IsGoodPiece sa.1 sa.2 actual) ∧
        proposition1217Equation1211 d (whole.goodCount actual) whole.fourCount
          (((cEight ^ 100) ^ 100) ^ 100)
          (layerSelectionRho original.data.layers original.wellFormed.bondOrientation : ℝ) := by
  obtain ⟨whole, start, no44, _eps, _x, _v, _t, _links, _layers, _order, _ports, good, equation⟩ :=
    q1217_actual_some_lower_physical_equation original N member trace selectedLayers stepBudget
      regular noTwo full R positive zeroFiber empty parent closed lower Y K originalReduction cap sel
      numericConstants constants chosen forestUpper forestLower sourceY
      (q1218_actual_prefix_splittingData trace originalD) cTwo cThree cFour cEight
      threePower fourPower fivePower reductionOne large eightOrder scale
  obtain ⟨eps, clocks, layers, links, order, ports⟩ := q1217_actual_prefix_tally_readers trace originalD whole
  obtain ⟨phase, portPhase⟩ := q1217_actual_prefix_tally_phase trace originalD whole presentations contact
  exact ⟨whole, start, no44, eps, clocks, layers, phase, portPhase, links, order, ports, good, equation⟩

end Boltzmann.HardSphere
