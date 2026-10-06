module

public import Boltzmann.Estimates.Prop1215HalfThinSelectionSource
public import Boltzmann.Estimates.Prop1213HalfOriginalNumericInputs

/-!
# Source-derived numerical inputs for the thin combinatorial core

The six elementary inputs below are proved from the actual half selector
and original full-rho Reduction 1. They concern original physical source
counts and location; none is a terminal tally or final gain premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

structure q1215ThinNumericInputs {M : RawIncidence} {data : LayerData M}
    {hbond : M.BondOrientationWellFormed} {R : data.Refinement} {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : q1215ThinChoice data hbond R gamma K) : Prop where
  roots : (data.rootLines.card : ℝ) ≤ K.cFive⁻¹ * (sel.rhoThird : ℝ)
  recollisions : (((2 * gamma + 4) * layerSelectionTotalRecollisions data hbond : ℕ) : ℝ) ≤
    K.cFive⁻¹ * (sel.rhoThird : ℝ)
  thin : (((gamma + 2) * layerSelectionTotalRecollisions data hbond : ℕ) : ℝ) ≤
    K.cFive⁻¹ * (sel.rhoThird : ℝ)
  crossing : (layerSelectionCrossingCount data sel.upper.layerOne : ℝ) ≤ K.cFive⁻¹ * (sel.rhoThird : ℝ)
  shift : (layerSelectionUShift data R sel.upper.layerBelow sel.upper.layerOne (sel.upper.thinIndex + 1) : ℝ) ≤
    K.cFive⁻¹ * (sel.rhoThird : ℝ)
  belowPhysical : ∀ z, sel.zetaD = some z → z.Lt (ThinLayer.mk sel.upper.layerOne 0)

/-- The actual source provides a thin choice with all its physical
numerical inputs and exact readers for the unchanged selected sets. -/
theorem q1215_actual_half_thin_numeric_choice
    {N : LabeledMolecule} {R : N.data.layers.Refinement} {gamma : ℕ} {K : LayerSelectionConstants}
    (upper : q1213OriginalHalfUpper N R gamma K) (choice : q1213OriginalHalfLower upper)
    (cap : ∀ atom, R.index atom ≤ gamma + 1) (reduction : q1213OriginalReduction N K)
    (seven : 2 ≤ K.cSeven)
    (constants : b1213ConstantRelations K (q1213BoundaryIndex upper.boundary + 1)
      upper.thinIndex choice.exponent gamma)
    (lower : ThinLayer N.data.layers.bounds) (selected : choice.zetaD = some lower) :
    ∃ sel : q1215ThinChoice N.data.layers N.wellFormed.bondOrientation R gamma K,
      sel.zetaD = some lower ∧ sel.upper.zetaU = upper.zetaU ∧
      sel.upper.lineSet = upper.lineSet ∧
      N.data.layers.linesCrossingAt sel.upper.layerBelow = q1213BoundaryLines N upper.boundary ∧
      sel.rhoThird = choice.rhoThird ∧ q1215ThinNumericInputs sel := by
  obtain ⟨sel, chosen, upperEq, lines, boundary, third⟩ :=
    q1215_actual_half_thin_choice upper choice constants.two_le_cSix cap lower selected
  have one : sel.upper.layerOne = upper.layerOne := congrArg ThinLayer.layer upperEq
  have index : sel.upper.thinIndex = upper.thinIndex := congrArg ThinLayer.index upperEq
  have shiftEq : layerSelectionUShift N.data.layers R sel.upper.layerBelow sel.upper.layerOne
      (sel.upper.thinIndex + 1) = q1213BoundaryUShift N R upper.boundary upper.layerOne (upper.thinIndex + 1) := by
    unfold layerSelectionUShift layerSelectionAvoiding q1213BoundaryUShift q1213BoundaryAvoiding
    rw [boundary, one, index]
  obtain ⟨roots, recollisions, thin, crossing, shift⟩ :=
    q1213_half_original_numeric_inputs upper choice reduction seven constants
  refine ⟨sel, chosen, upperEq, lines, boundary, third, ?_⟩
  refine ⟨by simpa only [third] using roots, by simpa only [third] using recollisions,
    by simpa only [third] using thin, by simpa only [third, one] using crossing,
    by simpa only [third, shiftEq] using shift, ?_⟩
  intro z hz
  have same : lower = z := Option.some.inj (chosen.symm.trans hz)
  rw [one, ← same]
  exact q1213_half_some_below_physical_upper upper choice constants.two_le_cSix lower selected

end Boltzmann.HardSphere
