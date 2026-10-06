module

public import Boltzmann.Estimates.Prop1213ActualCrossingSelector
public import Boltzmann.Estimates.Prop1213ActualTerminalAvoidance
public import Boltzmann.Estimates.Prop1213LowerSelectorConstruction

/-!
# Construct Definition 12.12 on the actual original-source refinement

Original source Reduction 1 and actual rho transport supply the crossing
candidate. Choose its maximal layer, derive the adjacent physical layer,
and pay terminal thin avoidance using actual root defects. The original
constant hierarchy then constructs g by the printed threshold rule. Finally
execute the original optional lower stopping/maximal-threshold selection.
No selector, terminal count, or numerical component bound is an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

/-- Original source data and pure printed constant comparisons construct
a full selector on the SAME actual target/refinement, including none. -/
theorem q1213_actual_selected_definition1212_exists
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (K : LayerSelectionConstants)
    (reduction : LayerSelectionReduction M.data.layers M.wellFormed.bondOrientation K)
    (positive : 0 < layerSelectionRho M.data.layers M.wellFormed.bondOrientation)
    (seven : 3 ≤ K.cSeven) (ten : 2 ≤ K.cTen)
    (top : K.cTwelve⁻¹ < K.cSeven⁻¹ ^ N.data.layers.bounds.ellHi)
    (thin : ∀ layer : AtomLayer N.data.layers.bounds,
      K.cSeven⁻¹ + K.cTen⁻¹ * K.cSeven ^ layer.val ≤
        K.cSix⁻¹ ^ (parameters.recollisionCap + 2)) :
    Nonempty (Definition1212 N.data.layers N.wellFormed.bondOrientation R parameters.recollisionCap K) := by
  have currentReduction := q1213_actual_prefix_layer_selection_reduction M N member trace K reduction
  have currentPositive : 0 < layerSelectionRho N.data.layers N.wellFormed.bondOrientation := by
    rw [q1213_actual_prefix_rho_eq M N trace (fun layer => member.2.2.2.2.2.1.1 layer)]
    exact positive
  obtain ⟨below, crossing, later⟩ := definition1212_exists_layerBelow N.data.layers
    N.wellFormed.bondOrientation K (q1213_actual_crossing_threshold_nonempty M N member trace K reduction seven ten)
  have belowTop := definition1212_layerBelow_lt_top N.data.layers N.wellFormed.bondOrientation K
    currentReduction currentPositive top crossing
  obtain ⟨one, adjacent⟩ := definition1212_exists_layerOne below belowTop
  have sevenNonnegative : 0 ≤ K.cSeven⁻¹ := LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cSeven
  have tenNonnegative : 0 ≤ K.cTen⁻¹ := LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cTen
  have next : (layerSelectionCrossingCount N.data.layers one : ℝ) <
      K.cSeven⁻¹ * (layerSelectionCrossingCount N.data.layers below : ℝ) := by
    have threshold := later one (by omega)
    have chain : K.cSeven⁻¹ ^ one.val *
        (layerSelectionRho N.data.layers N.wellFormed.bondOrientation : ℝ) ≤
          K.cSeven⁻¹ * (layerSelectionCrossingCount N.data.layers below : ℝ) := by
      rw [← adjacent, pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left crossing sevenNonnegative
    exact threshold.trans_le chain
  have rhoBound : (layerSelectionRho N.data.layers N.wellFormed.bondOrientation : ℝ) ≤
      K.cSeven ^ below.val * (layerSelectionCrossingCount N.data.layers below : ℝ) := by
    have scaled := mul_le_mul_of_nonneg_left crossing
      (pow_nonneg (zero_le_one.trans K.one_le_cSeven) below.val)
    rw [b1213_pow_inv_cancel K.cSeven K.one_le_cSeven] at scaled
    exact scaled
  have recollisions := currentReduction.recollisions_le.trans
    (mul_le_mul_of_nonneg_left rhoBound tenNonnegative)
  have terminal := q1213_actual_selected_terminal_avoidance_bound M N member trace chosen budget
    R empty cap below one adjacent
  have castTerminal : (layerSelectionUShift N.data.layers R below one (parameters.recollisionCap + 2) : ℝ) ≤
      (layerSelectionCrossingCount N.data.layers one : ℝ) +
        (layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℝ) := by
    exact_mod_cast terminal
  have terminalSmall : (layerSelectionUShift N.data.layers R below one (parameters.recollisionCap + 2) : ℝ) <
      K.cSix⁻¹ ^ (parameters.recollisionCap + 2) * (layerSelectionCrossingCount N.data.layers below : ℝ) := by
    calc
      _ ≤ (layerSelectionCrossingCount N.data.layers one : ℝ) +
          (layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℝ) := castTerminal
      _ < K.cSeven⁻¹ * (layerSelectionCrossingCount N.data.layers below : ℝ) +
          K.cTen⁻¹ * (K.cSeven ^ below.val * (layerSelectionCrossingCount N.data.layers below : ℝ)) :=
        add_lt_add_of_lt_of_le next recollisions
      _ = (K.cSeven⁻¹ + K.cTen⁻¹ * K.cSeven ^ below.val) *
          (layerSelectionCrossingCount N.data.layers below : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (thin below) (Nat.cast_nonneg _)
  obtain ⟨index, bounded, before, after⟩ := definition1212_exists_thinIndex
    N.data.layers R below one parameters.recollisionCap K terminalSmall
  let upper : Definition1212Upper N.data.layers N.wellFormed.bondOrientation R parameters.recollisionCap K := {
    layerBelow := below
    layerOne := one
    layerBelow_succ := adjacent
    crossing_ge := crossing
    crossing_lt := fun layer bound => later layer (by omega)
    thinIndex := index
    thinIndex_le := bounded
    u_ge := before
    u_lt := after }
  obtain ⟨sel, _⟩ := q1213_definition1212_of_upper upper
  exact ⟨sel⟩

end Boltzmann.HardSphere
