module

public import Boltzmann.Estimates.Prop1215OptionTwoActualSingletonNumeric
public import Boltzmann.Estimates.Prop1217ActualTallyPhysicalHistory

/-!
# Complete original Option 2 tally with unchanged physical weak gain

One actual source-produced tally has both the printed numerical Four
bound and all original V singleton shapes. Attach its actual tree and
recorded free/bond history to the original physical variables; the entire
original weak count, including every unordered pair, is at most twice
its good count. The history is constructed here, not an external premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

/-- One complete original tally jointly has the printed Four bound and
full weak count gain with its actual generated history and original
physical variables. T is chosen before the physical D is supplied. -/
theorem q1217_option2_actual_original_weak_count_gain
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
    (lower : ThinLayer N.data.layers.bounds) (selected : sel.zetaD = some lower)
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments) (full : N.data.IsFull)
    (Y : Finset N.data.incidence.Atom) (yMiddle : Y ⊆ R.atomsThinIoo lower sel.upper.zetaU)
    (forest : N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation (R.atomsAtThin lower)) :
    ∃ T : N.data.incidence.proposition1217Tally,
      T.start = Finset.univ ∧ T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      (T.fourCount : ℝ) ≤ 100 * K.cFive⁻¹ * (sel.rhoThird : ℝ) +
        (N.data.incidence.definition1214LayerG N.wellFormed.linePathWellFormed.bondOrientation
          R lower sel.upper.zetaU Y : ℝ) ∧
      q1215SingletonsOn N.data.incidence T.steps
        (N.data.incidence.definition1214LayerV N.wellFormed.linePathWellFormed.bondOrientation
          R lower sel.upper.zetaU Y) ∧
      (∀ (d : ℕ) (D : N.data.incidence.SplittingData d),
        let actual := q1217_actual_tally_splittingData D T
        actual.eps = D.eps ∧ actual.x = D.x ∧ actual.v = D.v ∧ actual.t = D.t ∧
          actual.initialLink = D.initialLink ∧ actual.layer = D.layer ∧
          (∀ A B, actual.precedesCut A B ↔
            N.data.incidence.CutPrecedes (q1217StepsCutTree N.data.incidence T.steps) A B) ∧
          (∀ sa ∈ T.steps, ∀ p,
            actual.freeEndOrBondIn sa.2 p ↔ N.data.incidence.portAtom p ∈ sa.2 ∧
              (N.data.incidence.piecePortForm sa.1 sa.2 p = .bond ∨
                N.data.incidence.piecePortForm sa.1 sa.2 p = .nonemptyEnd .free)) ∧
          N.data.incidence.definition1216WeakDegeneracyCount D
            (N.data.incidence.definition1214LayerV N.wellFormed.linePathWellFormed.bondOrientation
              R lower sel.upper.zetaU Y) ≤ 2 * T.goodCount actual) := by
  obtain ⟨T, start, noB, no44, _stronger, four, _shapes, region⟩ :=
    q1215_option2_actual_complete_singleton_tally_numeric M N member trace chosen budget R empty cap
      parent closed positive zero K reduction sel constants lower selected regular noTwo full Y yMiddle forest
  refine ⟨T, start, noB, no44, four, region, ?_⟩
  intro d D
  obtain ⟨eps, x, v, t, links, layers⟩ := q1217_actual_tally_physical_readers D T
  refine ⟨eps, x, v, t, links, layers, q1217_actual_tally_order_reader D T,
    q1217_actual_tally_port_history D T, ?_⟩
  exact q1217_actual_tally_original_weak_count N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic
    N.wellFormed.atomsHaveTwoTopPorts N.wellFormed.atomsHaveTwoBottomPorts D T _
    (by rw [start]; exact Finset.subset_univ _) region

end Boltzmann.HardSphere
