module

public import Boltzmann.Estimates.Prop1215OptionTwoActualSourceBudget
public import Boltzmann.Estimates.Prop1213ActualHalfOpenNumeric

/-!
# Same actual inner chronology with the original numerical Four budget

Use the genuine original Definition 12.12 selector and the actual
half-open-band ascent bound on the same source N. Its same actual
component DOWN sequence has exactly original G Four pieces; its same
terminal UP adds at most 10 C5^-1 rhoThird. No native cost is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents
open scoped BigOperators

/-- The original selected source constructs the actual inner Option 2
sequence with original G and the original numerical UP budget. -/
theorem q1215_option2_actual_inner_chronology_numeric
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
    let hbond := N.wellFormed.linePathWellFormed.bondOrientation
    let V := N.data.incidence.definition1214LayerV hbond R lower sel.upper.zetaU Y
    let first := N.data.incidence.definition1214Option2CutFirst hbond R lower sel.upper.zetaU Y
    let core := generalCutOutputData N.data N.wellFormed first true
    let atoms := generalCutOutputAtomEquiv N.data N.wellFormed first true
    ∃ (U : core.incidence.proposition1217UD)
        (last : MoleculeData) (_wfLast : last.WellFormed) (W : last.incidence.proposition1217UD)
        (tallies : List (Σ output : MoleculeData, output.incidence.proposition1217Tally))
        (upSteps : List (UpState last.incidence × Finset last.incidence.Atom))
        (upFin : UpState last.incidence) (upT : last.incidence.proposition1217Tally),
      U.state = Finset.univ ∧
      U.lower = Finset.univ.filter (fun a => (atoms a).val ∈ V) ∧
      U.upper = Finset.univ.filter (fun a => (atoms a).val ∈ R.atomsAtThin sel.upper.zetaU ∪ R.atomsThinIoo lower sel.upper.zetaU) ∧
      q1215OptionTwoActualComponentTrace core U tallies last W
        (N.data.incidence.definition1214LayerG hbond R lower sel.upper.zetaU Y) ∧
      W.state = Finset.univ ∧ W.lower = ∅ ∧ W.upper = Finset.univ ∧
      last.incidence.IsRegular ∧ last.incidence.NoTwoOvSegments ∧
      (∀ entry ∈ tallies, entry.2.start = Finset.univ ∧
        (∀ sa ∈ entry.2.steps, entry.1.incidence.PieceIsThree sa.1 sa.2 ∨ entry.1.incidence.PieceIsFour sa.1 sa.2)) ∧
      (tallies.map (fun entry => entry.2.fourCount)).sum =
        N.data.incidence.definition1214LayerG hbond R lower sel.upper.zetaU Y ∧
      last.incidence.ToyUpRun ⟨Finset.univ, ∅, ∅⟩ upSteps upFin ∧ upFin.remaining = ∅ ∧
      upT.start = Finset.univ ∧ upT.steps = last.incidence.proposition1218UpCutSteps upSteps ∧
      upT.fourCount = last.incidence.toyUpCount last.incidence.PieceIsFour upSteps ∧
      upT.thirtyThreeBCount = 0 ∧ upT.fortyFourCount = 0 ∧
      upT.fourCount ≤ N.data.incidence.bondComponentNumber
        (R.atomsAtThin sel.upper.zetaU ∪ R.atomsThinIoo lower sel.upper.zetaU) ∧
      (tallies.map (fun entry => entry.2.fourCount)).sum + upT.fourCount ≤
        N.data.incidence.definition1214LayerG hbond R lower sel.upper.zetaU Y +
          N.data.incidence.bondComponentNumber (R.atomsAtThin sel.upper.zetaU ∪ R.atomsThinIoo lower sel.upper.zetaU) ∧
      (((tallies.map (fun entry => entry.2.fourCount)).sum : ℕ) : ℝ) + (upT.fourCount : ℝ) ≤
        (N.data.incidence.definition1214LayerG hbond R lower sel.upper.zetaU Y : ℝ) +
          10 * K.cFive⁻¹ * (sel.rhoThird : ℝ) ∧
      (∀ (d : ℕ) (D : last.incidence.SplittingData d),
        upT.goodCount D = last.incidence.toyUpCount (fun S A => last.incidence.IsGoodPiece S A D) upSteps) := by
  intro hbond V first core atoms
  have below (z : ThinLayer N.data.layers.bounds) (hz : sel.zetaD = some z) : z.Lt sel.upper.zetaU :=
    ThinLayer.lt_of_lt_of_le (b1213ZetaD_lt_layerOne sel constants.two_le_cSix z hz)
      (by exact Or.inr ⟨rfl, Nat.zero_le _⟩)
  obtain ⟨U, last, wfLast, W, tallies, upSteps, upFin, upT,
      uWhole, uLower, uUpper, execution, wWhole, lowerEmpty, upperWhole, regularLast, noTwoLast,
      valid, fourSum, upRun, upFinish, upStart, upRecorded, upFour, noB, no44, upBudget, cost, good⟩ :=
    q1215_option2_actual_inner_chronology_source_budget N.data N.wellFormed regular noTwo full R empty parent
      lower sel.upper.zetaU (below lower selected) Y yMiddle forest
  have halfOpen := q1213_actual_selected_half_open_component_bound M N member trace chosen budget R empty cap
    parent closed positive zero K reduction sel constants lower selected
  have region : layerSelectionHalfOpenBelow R sel.zetaD sel.upper.zetaU =
      R.atomsAtThin sel.upper.zetaU ∪ R.atomsThinIoo lower sel.upper.zetaU := by
    rw [b1213HalfOpenBelow_eq R sel.zetaD sel.upper.zetaU below, selected, b1213Middle_some, Finset.union_comm]
  rw [region] at halfOpen
  refine ⟨U, last, wfLast, W, tallies, upSteps, upFin, upT,
    uWhole, uLower, uUpper, execution, wWhole, lowerEmpty, upperWhole, regularLast, noTwoLast,
    valid, fourSum, upRun, upFinish, upStart, upRecorded, upFour, noB, no44, upBudget, cost, ?_, good⟩
  have castCost : (((tallies.map (fun entry => entry.2.fourCount)).sum : ℕ) : ℝ) + (upT.fourCount : ℝ) ≤
      (N.data.incidence.definition1214LayerG hbond R lower sel.upper.zetaU Y : ℝ) +
        (N.data.incidence.bondComponentNumber (R.atomsAtThin sel.upper.zetaU ∪ R.atomsThinIoo lower sel.upper.zetaU) : ℝ) := by
    exact_mod_cast cost
  linarith

end Boltzmann.HardSphere
