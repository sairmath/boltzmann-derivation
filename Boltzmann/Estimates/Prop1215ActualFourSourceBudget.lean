module

public import Boltzmann.Estimates.Prop1213ActualClosedNumeric
public import Boltzmann.Estimates.Prop1213ActualMiddleNumeric
public import Boltzmann.Molecule.Cutting.Prop1215ActualBandSetup

/-!
# Numerical Four source budget for the same original band

The actual Option 1 outside region is the original middle minus Y, not the
complement of the band. Its count is one Proposition 12.13 bound. Isolated
lower components inject into the closed band, giving the other. Both are
proved on the SAME actual target, view, lower/upper selector and original Y.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

/-- The two original source counts paying the inner cleanup's Four steps
together satisfy 20 C5^-1 rhoThird, derived without a cost or PL oracle. -/
theorem q1215_actual_selected_original_cost_bound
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
    (Y : Finset N.data.incidence.Atom)
    (sourceY : Y = proposition1213Y R N.wellFormed.bondOrientation (N.data.layers.linesCrossingAt sel.upper.layerBelow)
      sel.upper.lineSet (some lower) sel.upper.zetaU) :
    (N.data.incidence.bondComponentNumber
      (q1215_source_thin_setup N.data N.wellFormed R lower sel.upper.zetaU Y).outside : ℝ) +
      (N.data.incidence.layerSelectionIsolatedComponentNumber (R.atomsAtThin lower)
        (R.atomsAtThin sel.upper.zetaU ∪ R.atomsThinIoo lower sel.upper.zetaU) : ℝ) ≤
      20 * K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
  have middleBound := q1213_actual_selected_middle_without_Y_bound M N member trace chosen budget R empty cap
    parent closed positive zero K reduction sel constants lower selected
  have closedBound := q1213_actual_selected_closed_component_bound M N member trace chosen budget R empty cap
    parent closed positive zero K reduction sel constants lower selected
  have outsideBound : (N.data.incidence.bondComponentNumber
      (q1215_source_thin_setup N.data N.wellFormed R lower sel.upper.zetaU Y).outside : ℝ) ≤
      10 * K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
    change (N.data.incidence.bondComponentNumber (R.atomsThinIoo lower sel.upper.zetaU \ Y) : ℝ) ≤ _
    simpa only [sourceY, selected, b1213Middle_some] using middleBound
  have isolatedNat : N.data.incidence.layerSelectionIsolatedComponentNumber (R.atomsAtThin lower)
      (R.atomsAtThin sel.upper.zetaU ∪ R.atomsThinIoo lower sel.upper.zetaU) ≤
      N.data.incidence.bondComponentNumber (layerSelectionClosedBelow R sel.zetaD sel.upper.zetaU) := by
    simpa only [selected, b1213AtZetaD_some, b1213Middle_some] using b1213Isolated_le_closedBelow sel
  have isolated : (N.data.incidence.layerSelectionIsolatedComponentNumber (R.atomsAtThin lower)
      (R.atomsAtThin sel.upper.zetaU ∪ R.atomsThinIoo lower sel.upper.zetaU) : ℝ) ≤
      (N.data.incidence.bondComponentNumber (layerSelectionClosedBelow R sel.zetaD sel.upper.zetaU) : ℝ) := by
    exact_mod_cast isolatedNat
  linarith

end Boltzmann.HardSphere
