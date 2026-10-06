module

public import Boltzmann.Estimates.Prop1215OptionTwoActualCompleteSingletonTally
public import Boltzmann.Estimates.Prop1215OptionTwoNumericSourceCost

/-!
# Actual original Option 2: printed Four bound and original V singletons

The genuine original selected source constructs one complete original
Option 2 tally with the printed Four budget, no 33B/44, and all atoms of
original Definition 12.14 V in Three/Four singleton pieces. These fields
hold on the same constructed tally; no final tally or bound is supplied.
The physical weak-degeneracy gain is a separate further step.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents
open scoped BigOperators

/-- Original selected-source assumptions produce one complete original
Option 2 tally with no 33B/44 and the original printed Four budget. -/
theorem q1215_option2_actual_complete_singleton_tally_numeric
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
      (T.fourCount : ℝ) ≤
        (N.data.incidence.definition1214LayerG N.wellFormed.linePathWellFormed.bondOrientation
          R lower sel.upper.zetaU Y : ℝ) + 30 * K.cFive⁻¹ * (sel.rhoThird : ℝ) ∧
      (T.fourCount : ℝ) ≤
        100 * K.cFive⁻¹ * (sel.rhoThird : ℝ) +
          (N.data.incidence.definition1214LayerG N.wellFormed.linePathWellFormed.bondOrientation
            R lower sel.upper.zetaU Y : ℝ) ∧
      (∀ sa ∈ T.steps, N.data.incidence.PieceIsTwo sa.1 sa.2 ∨ N.data.incidence.PieceIsThree sa.1 sa.2 ∨
        N.data.incidence.PieceIsFour sa.1 sa.2 ∨ N.data.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      q1215SingletonsOn N.data.incidence T.steps
        (N.data.incidence.definition1214LayerV N.wellFormed.linePathWellFormed.bondOrientation
          R lower sel.upper.zetaU Y) := by
  have loHi : lower.Lt sel.upper.zetaU :=
    ThinLayer.lt_of_lt_of_le (b1213ZetaD_lt_layerOne sel constants.two_le_cSix lower selected)
      (by exact Or.inr ⟨rfl, Nat.zero_le _⟩)
  obtain ⟨_inner, _outer, _P, _Q, T, _innerStart, _outerStart, _pStart, _pEnd, _pSteps,
      _qStart, _qSteps, start, _steps, _four, noB, no44, sourceCost, shapes, region⟩ :=
    q1215_option2_actual_complete_singleton_tally_source_cost N.data N.wellFormed regular noTwo full
      R empty parent lower sel.upper.zetaU loHi Y yMiddle forest
  let first := N.data.incidence.definition1214Option2CutFirst
    N.wellFormed.linePathWellFormed.bondOrientation R lower sel.upper.zetaU Y
  let G := N.data.incidence.definition1214LayerG
    N.wellFormed.linePathWellFormed.bondOrientation R lower sel.upper.zetaU Y
  have numeric := q1215_option2_actual_selected_total_source_cost_bound M N member trace chosen budget
    R empty cap parent closed positive zero K reduction sel constants lower selected firstᶜ
  have castCost : (T.fourCount : ℝ) ≤ (G : ℝ) +
      (N.data.incidence.bondComponentNumber
        (R.atomsAtThin sel.upper.zetaU ∪ R.atomsThinIoo lower sel.upper.zetaU) : ℝ) +
      (N.data.incidence.bondComponentNumber (R.atomsThinIoi sel.upper.zetaU) : ℝ) +
      ((Finset.univ.filter (fun c : N.data.incidence.BondComponent Finset.univ =>
        (∀ a ∈ N.data.incidence.toyBondComponentAtoms Finset.univ c,
          N.data.incidence.degreeIn Finset.univ a = 4) ∧
        N.data.incidence.toyBondComponentAtoms Finset.univ c ⊆ firstᶜ)).card : ℝ) := by
    exact_mod_cast sourceCost
  have bound : (T.fourCount : ℝ) ≤ (G : ℝ) + 30 * K.cFive⁻¹ * (sel.rhoThird : ℝ) := by linarith
  have nonnegative : 0 ≤ K.cFive⁻¹ * (sel.rhoThird : ℝ) :=
    mul_nonneg (LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cFive) (Nat.cast_nonneg _)
  exact ⟨T, start, noB, no44, bound, by nlinarith, shapes, region⟩

end Boltzmann.HardSphere
