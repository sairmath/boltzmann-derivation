module

public import Boltzmann.Estimates.Prop1213ActualSelectionBudgets
public import Boltzmann.Molecule.Cutting.Prop1213Bounds

/-!
# The actual selected rhoThird retains the original pre-deletion density

Use the original Definition 12.12 scale chain on the same actual target,
then the exact original/current Definition 7.1 rho equality. A dominating
original cEight yields its printed reciprocal density inequality. No
rhoThird lower bound or replacement rho is an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- The original constant hierarchy and actual selector imply density
relative to the SAME original pre-O-deletion molecule's rho. -/
theorem q1213_actual_selected_original_density
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data)
    (R : N.data.layers.Refinement) (K : LayerSelectionConstants)
    (sel : Definition1212 N.data.layers N.wellFormed.bondOrientation R parameters.recollisionCap K)
    (six : 2 ≤ K.cSix) (cEight : ℝ)
    (hierarchy : b1213Scale K sel.upper.layerBelow.val sel.upper.thinIndex (b1213Exponent sel) ≤ cEight) :
    cEight⁻¹ * (layerSelectionRho M.data.layers M.wellFormed.bondOrientation : ℝ) ≤
      (sel.rhoThird : ℝ) := by
  have fivePositive : 0 < K.cFive := zero_lt_one.trans_le K.one_le_cFive
  have sixPositive : 0 < K.cSix := zero_lt_one.trans_le K.one_le_cSix
  have sevenPositive : 0 < K.cSeven := zero_lt_one.trans_le K.one_le_cSeven
  have scalePositive : 0 < b1213Scale K sel.upper.layerBelow.val sel.upper.thinIndex (b1213Exponent sel) := by
    unfold b1213Scale b1213ScalePrime b1213ScaleSecond
    positivity
  have eightPositive : 0 < cEight := scalePositive.trans_le hierarchy
  have selected := b1213Rho_le_scale sel six
  rw [q1213_actual_prefix_rho_eq M N trace (fun layer => member.2.2.2.2.2.1.1 layer)] at selected
  have enlarged := selected.trans (mul_le_mul_of_nonneg_right hierarchy (Nat.cast_nonneg sel.rhoThird))
  calc
    _ ≤ cEight⁻¹ * (cEight * (sel.rhoThird : ℝ)) :=
      mul_le_mul_of_nonneg_left enlarged (inv_pos.mpr eightPositive).le
    _ = (sel.rhoThird : ℝ) := by rw [← mul_assoc, inv_mul_cancel₀ eightPositive.ne', one_mul]

end Boltzmann.HardSphere
