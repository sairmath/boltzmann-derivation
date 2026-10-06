module

public import Boltzmann.Estimates.Prop1213HalfOriginalNumericInputs
public import Boltzmann.Estimates.Prop1213ActualRootNumeric
public import Boltzmann.Molecule.Cutting.Prop1215ActualBandComposition

/-!
# Whole and outer component budgets on the corrected half selection

Reuse literal actual root-ascent regions. Their root and recollision
charges now come from the same half selector and original full rho.
This pays the complementary construction for either lower-choice branch,
without creating an old positive-only selector or assuming a tally cost.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

/-- The first three printed estimates for the SAME actual target, view,
selector and original constants. All required PL and region laws are built. -/
theorem q1213_actual_half_root_component_bounds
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
    {K : LayerSelectionConstants} (upper : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (choice : q1213OriginalHalfLower upper) (seven : 2 ≤ K.cSeven)
    (reduction : q1213OriginalReduction M K)
    (constants : b1213ConstantRelations K (q1213BoundaryIndex upper.boundary + 1)
      upper.thinIndex choice.exponent parameters.recollisionCap)
 :
    (N.data.incidence.bondComponentNumber R.survivors : ℝ) ≤ 10 * K.cFive⁻¹ * (choice.rhoThird : ℝ) ∧
    (N.data.incidence.bondComponentNumber (R.atomsThinIoi upper.zetaU) : ℝ) ≤
      10 * K.cFive⁻¹ * (choice.rhoThird : ℝ) ∧
    (N.data.incidence.bondComponentNumber (layerSelectionAboveZetaD R choice.zetaD) : ℝ) ≤
      10 * K.cFive⁻¹ * (choice.rhoThird : ℝ) := by
  have targetReduction := q1213_actual_prefix_original_reduction M N member trace K reduction
  obtain ⟨roots, recollisions, _layer, _crossing, _shift⟩ :=
    q1213_half_original_numeric_inputs upper choice targetReduction seven constants
  have numeric (ground : Finset N.data.incidence.Atom) (lo : AtomLayer N.data.layers.bounds) (cut : ℕ)
      (region : q1213AscentRegion N.data R parameters.recollisionCap ground lo N.data.layers.bounds.top cut) :
      (N.data.incidence.bondComponentNumber ground : ℝ) ≤ 10 * K.cFive⁻¹ * (choice.rhoThird : ℝ) := by
    have ascent := q1213_actual_selected_PL_ascent M N member trace chosen budget R empty cap closed positive
      ground ∅ lo N.data.layers.bounds.top cut region
    have count := N.data.incidence.b1213ComponentNumber_le_lines_add ground N.data.layers.rootLines _ region.unique
      (wirB1213PLAscentRootLines N.data.incidence ground ∅ _ ascent)
    have castCount : (N.data.incidence.bondComponentNumber ground : ℝ) ≤ (N.data.layers.rootLines.card : ℝ) +
        (((2 * parameters.recollisionCap + 4) *
          layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℕ) : ℝ) := by
      exact_mod_cast count
    apply b1213Target K choice.rhoThird (m := 2) (by norm_num)
    linarith
  have whole := numeric R.survivors N.data.layers.bounds.bottom 0
    (q1213_actual_survivors_ascent_region N.data N.wellFormed R parameters.recollisionCap empty parent)
  have tailBound (zeta : ThinLayer N.data.layers.bounds) :
      (N.data.incidence.bondComponentNumber (R.atomsThinIoi zeta) : ℝ) ≤ 10 * K.cFive⁻¹ * (choice.rhoThird : ℝ) :=
    numeric (R.atomsThinIoi zeta) zeta.layer (zeta.index + 1)
      (q1213_actual_upper_tail_ascent_region N.data N.wellFormed R parameters.recollisionCap empty parent zeta)
  refine ⟨whole, tailBound upper.zetaU, ?_⟩
  cases lower : choice.zetaD with
  | none => simpa only [layerSelectionAboveZetaD, lower] using whole
  | some zeta => simpa only [layerSelectionAboveZetaD, lower] using tailBound zeta


/-- The two literal counts paying the outer complementary construction
sum to at most 20 C5^-1 rhoThird, on the SAME actual N/view/selector. -/
theorem q1215_actual_half_outer_cost_bound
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
    {K : LayerSelectionConstants} (upper : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (choice : q1213OriginalHalfLower upper) (seven : 2 ≤ K.cSeven)
    (reduction : q1213OriginalReduction M K)
    (constants : b1213ConstantRelations K (q1213BoundaryIndex upper.boundary + 1)
      upper.thinIndex choice.exponent parameters.recollisionCap)
    (S : Finset N.data.incidence.Atom) :
    (N.data.incidence.bondComponentNumber (R.atomsThinIoi upper.zetaU) : ℝ) +
      ((Finset.univ.filter (fun component : N.data.incidence.BondComponent Finset.univ =>
        (∀ atom ∈ N.data.incidence.toyBondComponentAtoms Finset.univ component,
          N.data.incidence.degreeIn Finset.univ atom = 4) ∧
        N.data.incidence.toyBondComponentAtoms Finset.univ component ⊆ S)).card : ℝ) ≤
      20 * K.cFive⁻¹ * (choice.rhoThird : ℝ) := by
  classical
  obtain ⟨whole, upper, _⟩ := q1213_actual_half_root_component_bounds M N member trace chosen budget R
    empty cap parent closed positive upper choice seven reduction constants
  have survivors : R.survivors = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro atom
    rw [R.mem_survivors, empty]
    exact Finset.notMem_empty _
  rw [survivors] at whole
  have subsetCount : (Finset.univ.filter (fun component : N.data.incidence.BondComponent Finset.univ =>
      (∀ atom ∈ N.data.incidence.toyBondComponentAtoms Finset.univ component,
        N.data.incidence.degreeIn Finset.univ atom = 4) ∧
      N.data.incidence.toyBondComponentAtoms Finset.univ component ⊆ S)).card ≤
      N.data.incidence.bondComponentNumber Finset.univ := by
    rw [N.data.incidence.b1213BondComponentNumber_eq, Nat.card_eq_fintype_card]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_univ)
  have castCount : ((Finset.univ.filter (fun component : N.data.incidence.BondComponent Finset.univ =>
      (∀ atom ∈ N.data.incidence.toyBondComponentAtoms Finset.univ component,
        N.data.incidence.degreeIn Finset.univ atom = 4) ∧
      N.data.incidence.toyBondComponentAtoms Finset.univ component ⊆ S)).card : ℝ) ≤
      (N.data.incidence.bondComponentNumber Finset.univ : ℝ) := by exact_mod_cast subsetCount
  linarith

end Boltzmann.HardSphere
