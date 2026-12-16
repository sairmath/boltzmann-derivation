module

public import Boltzmann.Estimates.Prop1213ActualHalfSomeHalfOpenBudget
public import Boltzmann.Estimates.Prop1213ActualHalfRootOuterBudget
public import Boltzmann.Estimates.Prop1215OptionTwoActualCompleteSingletonTally

/-!
# Actual Option 2 on the corrected half-selector source

Reuse the existing literal component DOWN/UP construction and complete
outer replay. Corrected half-selector bounds pay all of its actual source
component charges. The same whole tally keeps every original V atom in
a Three/Four singleton, with no 33B/44 and the original Four budget.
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
theorem q1215_option2_actual_half_singleton_tally_numeric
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
    {K : LayerSelectionConstants} (upper : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (choice : q1213OriginalHalfLower upper) (seven : 2 ≤ K.cSeven)
    (reduction : q1213OriginalReduction M K)
    (constants : b1213ConstantRelations K (q1213BoundaryIndex upper.boundary + 1)
      upper.thinIndex choice.exponent parameters.recollisionCap)
    (lower : ThinLayer N.data.layers.bounds) (selected : choice.zetaD = some lower)
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments) (full : N.data.IsFull)
    (Y : Finset N.data.incidence.Atom) (yMiddle : Y ⊆ R.atomsThinIoo lower upper.zetaU)
    (forest : N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation (R.atomsAtThin lower)) :
    ∃ T : N.data.incidence.proposition1217Tally,
      T.start = Finset.univ ∧ T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      (T.fourCount : ℝ) ≤
        (N.data.incidence.definition1214LayerG N.wellFormed.linePathWellFormed.bondOrientation
          R lower upper.zetaU Y : ℝ) + 30 * K.cFive⁻¹ * (choice.rhoThird : ℝ) ∧
      (T.fourCount : ℝ) ≤
        100 * K.cFive⁻¹ * (choice.rhoThird : ℝ) +
          (N.data.incidence.definition1214LayerG N.wellFormed.linePathWellFormed.bondOrientation
            R lower upper.zetaU Y : ℝ) ∧
      (∀ sa ∈ T.steps, N.data.incidence.PieceIsTwo sa.1 sa.2 ∨ N.data.incidence.PieceIsThree sa.1 sa.2 ∨
        N.data.incidence.PieceIsFour sa.1 sa.2 ∨ N.data.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      q1215SingletonsOn N.data.incidence T.steps
        (N.data.incidence.definition1214LayerV N.wellFormed.linePathWellFormed.bondOrientation
          R lower upper.zetaU Y) := by
  have loHi : lower.Lt upper.zetaU := choice.below lower selected
  obtain ⟨_inner, _outer, _P, _Q, T, _innerStart, _outerStart, _pStart, _pEnd, _pSteps,
      _qStart, _qSteps, start, _steps, _four, noB, no44, sourceCost, shapes, region⟩ :=
    q1215_option2_actual_complete_singleton_tally_source_cost N.data N.wellFormed regular noTwo full
      R empty parent lower upper.zetaU loHi Y yMiddle forest
  let first := N.data.incidence.definition1214Option2CutFirst
    N.wellFormed.linePathWellFormed.bondOrientation R lower upper.zetaU Y
  let G := N.data.incidence.definition1214LayerG
    N.wellFormed.linePathWellFormed.bondOrientation R lower upper.zetaU Y
  have halfOpen := q1213_actual_half_some_half_open_component_bound M N member trace chosen budget
    R empty cap parent closed positive zero upper choice seven reduction constants lower selected
  have outer := q1215_actual_half_outer_cost_bound M N member trace chosen budget
    R empty cap parent closed positive upper choice seven reduction constants firstᶜ
  have below (z : ThinLayer N.data.layers.bounds) (hz : choice.zetaD = some z) : z.Lt upper.zetaU :=
    choice.below z hz
  have regionEq : layerSelectionHalfOpenBelow R choice.zetaD upper.zetaU =
      R.atomsAtThin upper.zetaU ∪ R.atomsThinIoo lower upper.zetaU := by
    rw [b1213HalfOpenBelow_eq R choice.zetaD upper.zetaU below, selected, b1213Middle_some, Finset.union_comm]
  rw [regionEq] at halfOpen
  have castCost : (T.fourCount : ℝ) ≤ (G : ℝ) +
      (N.data.incidence.bondComponentNumber
        (R.atomsAtThin upper.zetaU ∪ R.atomsThinIoo lower upper.zetaU) : ℝ) +
      (N.data.incidence.bondComponentNumber (R.atomsThinIoi upper.zetaU) : ℝ) +
      ((Finset.univ.filter (fun c : N.data.incidence.BondComponent Finset.univ =>
        (∀ a ∈ N.data.incidence.toyBondComponentAtoms Finset.univ c,
          N.data.incidence.degreeIn Finset.univ a = 4) ∧
        N.data.incidence.toyBondComponentAtoms Finset.univ c ⊆ firstᶜ)).card : ℝ) := by
    exact_mod_cast sourceCost
  have bound : (T.fourCount : ℝ) ≤ (G : ℝ) + 30 * K.cFive⁻¹ * (choice.rhoThird : ℝ) := by linarith
  have nonnegative : 0 ≤ K.cFive⁻¹ * (choice.rhoThird : ℝ) :=
    mul_nonneg (LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cFive) (Nat.cast_nonneg _)
  exact ⟨T, start, noB, no44, bound, by nlinarith, shapes, region⟩

end Boltzmann.HardSphere
