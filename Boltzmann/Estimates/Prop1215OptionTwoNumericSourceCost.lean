module

public import Boltzmann.Estimates.Prop1213ActualHalfOpenNumeric
public import Boltzmann.Estimates.Prop1215ActualOuterSourceBudget
public import Boltzmann.Molecule.Cutting.Prop1215ActualBandComposition

/-!
# Numerical original-region cost of Option 2

The actual inner UP is paid by the original half-open band. The outer
UP/DOWN is paid by the upper tail and original full components in the
complement. The same actual selector and original trace bound these three
source counts by 30 C5^-1 rhoThird, before the separate exact G term.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

/-- The unchanged original regions paying the actual inner and outer
Option 2 constructions satisfy one common numerical source bound. -/
theorem q1215_option2_actual_selected_total_source_cost_bound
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
    (S : Finset N.data.incidence.Atom) :
    (N.data.incidence.bondComponentNumber
      (R.atomsAtThin sel.upper.zetaU ∪ R.atomsThinIoo lower sel.upper.zetaU) : ℝ) +
    (N.data.incidence.bondComponentNumber (R.atomsThinIoi sel.upper.zetaU) : ℝ) +
      ((Finset.univ.filter (fun component : N.data.incidence.BondComponent Finset.univ =>
        (∀ atom ∈ N.data.incidence.toyBondComponentAtoms Finset.univ component,
          N.data.incidence.degreeIn Finset.univ atom = 4) ∧
        N.data.incidence.toyBondComponentAtoms Finset.univ component ⊆ S)).card : ℝ) ≤
      30 * K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
  have halfOpen := q1213_actual_selected_half_open_component_bound M N member trace chosen budget R empty cap
    parent closed positive zero K reduction sel constants lower selected
  have outer := q1215_actual_selected_outer_cost_bound M N member trace chosen budget R empty cap
    parent closed positive K reduction sel constants S
  have below (z : ThinLayer N.data.layers.bounds) (hz : sel.zetaD = some z) : z.Lt sel.upper.zetaU :=
    ThinLayer.lt_of_lt_of_le (b1213ZetaD_lt_layerOne sel constants.two_le_cSix z hz)
      (by exact Or.inr ⟨rfl, Nat.zero_le _⟩)
  have region : layerSelectionHalfOpenBelow R sel.zetaD sel.upper.zetaU =
      R.atomsAtThin sel.upper.zetaU ∪ R.atomsThinIoo lower sel.upper.zetaU := by
    rw [b1213HalfOpenBelow_eq R sel.zetaD sel.upper.zetaU below, selected, b1213Middle_some, Finset.union_comm]
  rw [region] at halfOpen
  linarith

end Boltzmann.HardSphere
