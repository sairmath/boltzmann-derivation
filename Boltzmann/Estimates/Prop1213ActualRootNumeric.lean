module

public import Boltzmann.Estimates.Prop1213ActualUpperRegions

/-!
# First three original Proposition 12.13 component bounds on actual N

Construct whole-molecule and upper-tail ascent regions from the actual
empty view and parent-thin order. The SAME original trace pays the proved
PL ascent; Reduction 1 transports on that trace and the genuine Definition
12.12 selector supplies the original printed scale. No PL or Remark 10.5
conclusion is an input, and no target Clause (1b) is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

/-- The first three printed estimates for the SAME actual target, view,
selector and original constants. All required PL and region laws are built. -/
theorem q1213_actual_selected_root_component_bounds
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
    (reduction : LayerSelectionReduction M.data.layers M.wellFormed.bondOrientation K)
    (sel : Definition1212 N.data.layers N.wellFormed.bondOrientation R parameters.recollisionCap K)
    (constants : b1213ConstantRelations K sel.upper.layerBelow.val sel.upper.thinIndex
      (b1213Exponent sel) parameters.recollisionCap) :
    (N.data.incidence.bondComponentNumber R.survivors : ℝ) ≤ 10 * K.cFive⁻¹ * (sel.rhoThird : ℝ) ∧
    (N.data.incidence.bondComponentNumber (R.atomsThinIoi sel.upper.zetaU) : ℝ) ≤
      10 * K.cFive⁻¹ * (sel.rhoThird : ℝ) ∧
    (N.data.incidence.bondComponentNumber (layerSelectionAboveZetaD R sel.zetaD) : ℝ) ≤
      10 * K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
  have targetReduction := q1213_actual_prefix_layer_selection_reduction M N member trace K reduction
  have numeric (ground : Finset N.data.incidence.Atom) (lo : AtomLayer N.data.layers.bounds) (cut : ℕ)
      (region : q1213AscentRegion N.data R parameters.recollisionCap ground lo N.data.layers.bounds.top cut) :
      (N.data.incidence.bondComponentNumber ground : ℝ) ≤ 10 * K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
    have ascent := q1213_actual_selected_PL_ascent M N member trace chosen budget R empty cap closed positive
      ground ∅ lo N.data.layers.bounds.top cut region
    exact b1213Components_rootAscent sel targetReduction constants ground region.unique
      (wirB1213PLAscentRootLines N.data.incidence ground ∅ _ ascent)
  have whole := numeric R.survivors N.data.layers.bounds.bottom 0
    (q1213_actual_survivors_ascent_region N.data N.wellFormed R parameters.recollisionCap empty parent)
  have upper (zeta : ThinLayer N.data.layers.bounds) :
      (N.data.incidence.bondComponentNumber (R.atomsThinIoi zeta) : ℝ) ≤ 10 * K.cFive⁻¹ * (sel.rhoThird : ℝ) :=
    numeric (R.atomsThinIoi zeta) zeta.layer (zeta.index + 1)
      (q1213_actual_upper_tail_ascent_region N.data N.wellFormed R parameters.recollisionCap empty parent zeta)
  refine ⟨whole, upper sel.upper.zetaU, ?_⟩
  cases lower : sel.zetaD with
  | none => simpa only [layerSelectionAboveZetaD, lower] using whole
  | some zeta => simpa only [layerSelectionAboveZetaD, lower] using upper zeta

end Boltzmann.HardSphere
