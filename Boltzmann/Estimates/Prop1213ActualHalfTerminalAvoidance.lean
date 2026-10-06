module

public import Boltzmann.Estimates.Prop1213OriginalHalfBoundaryChoice
public import Boltzmann.Estimates.Prop1213OriginalBoundaryAvoidance

/-!
# Propagate the half-rho repair through actual terminal avoidance

Construct the maximal crossing on the SAME actual O-prefix target.
The original rootless-component inventory bounds terminal avoidance.
Combining the printed 2R+s envelope with rho <= 2 C7^b rhoPrime gives
the corrected coefficient 4/C10, which is explicitly absorbed by the
original large-constant hierarchy. No terminal count is an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

/-- Original source data construct both half-rho crossing thresholds and
the terminal thin-avoidance estimate on the actual target. The changed
4/C10 coefficient and its absorption are separate output inequalities. -/
theorem q1213_actual_half_boundary_terminal
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (indexCap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (K : LayerSelectionConstants) (reduction : q1213OriginalReduction M K)
    (positive : 0 < M.definition71Rho) (seven : 3 ≤ K.cSeven) (ten : 4 ≤ K.cTen)
    (L : ℕ) (layerCap : M.data.layers.bounds.ellHi ≤ L)
    (top : 2 * K.cSeven ^ L < K.cTwelve)
    (thin : K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤
      K.cSix⁻¹ ^ (parameters.recollisionCap + 2)) :
    ∃ (boundary : q1213Boundary N.data.layers.bounds) (one : AtomLayer N.data.layers.bounds),
      q1213BoundaryIndex boundary + 1 = one.val ∧
      K.cSeven⁻¹ ^ q1213BoundaryIndex boundary * ((N.definition71Rho : ℝ) / 2) ≤
        (q1213BoundaryCount N boundary : ℝ) ∧
      (∀ later : q1213Boundary N.data.layers.bounds,
        q1213BoundaryIndex boundary < q1213BoundaryIndex later →
        (q1213BoundaryCount N later : ℝ) <
          K.cSeven⁻¹ ^ q1213BoundaryIndex later * ((N.definition71Rho : ℝ) / 2)) ∧
      (N.definition71Rho : ℝ) ≤
        2 * K.cSeven ^ q1213BoundaryIndex boundary * (q1213BoundaryCount N boundary : ℝ) ∧
      (q1213BoundaryUShift N R boundary one (parameters.recollisionCap + 2) : ℝ) <
        (K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L) * (q1213BoundaryCount N boundary : ℝ) ∧
      (q1213BoundaryUShift N R boundary one (parameters.recollisionCap + 2) : ℝ) <
        K.cSix⁻¹ ^ (parameters.recollisionCap + 2) * (q1213BoundaryCount N boundary : ℝ) := by
  have lower : N.data.layers.bounds.ellLo = 1 := by rw [← trace.bounds_eq]; exact member.1
  have currentReduction := q1213_actual_prefix_original_reduction M N member trace K reduction
  have currentPositive : 0 < N.definition71Rho := by
    rw [q1213_actual_prefix_original_rho M N trace (fun layer => member.2.2.2.2.2.1.1 layer)]
    exact positive
  have currentCap : N.data.layers.bounds.ellHi ≤ L := by rw [← trace.bounds_eq]; exact layerCap
  obtain ⟨boundary, one, adjacent, threshold, later, rhoBound, next⟩ :=
    q1213_original_half_boundary_choice N lower K currentReduction currentPositive seven ten L currentCap top
  have boundaryCap : q1213BoundaryIndex boundary ≤ L := by
    have high := AtomLayer.le_upper one
    omega
  have inverseNonnegative : 0 ≤ K.cTen⁻¹ := LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cTen
  have rhoGlobal : (N.definition71Rho : ℝ) ≤
      2 * K.cSeven ^ L * (q1213BoundaryCount N boundary : ℝ) := by
    refine rhoBound.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ K.one_le_cSeven boundaryCap) (by norm_num)
  have recollisions := currentReduction.recollisions_le.trans
    (mul_le_mul_of_nonneg_left rhoGlobal inverseNonnegative)
  have terminal := q1213_actual_boundary_terminal_avoidance M N member trace chosen budget R empty
    indexCap boundary one adjacent
  have castTerminal : (q1213BoundaryUShift N R boundary one (parameters.recollisionCap + 2) : ℝ) ≤
      (q1213BoundaryCount N (some one) : ℝ) +
        (layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℝ) := by
    exact_mod_cast terminal
  have printedEnvelope : (q1213BoundaryUShift N R boundary one (parameters.recollisionCap + 2) : ℝ) ≤
      (q1213BoundaryCount N (some one) : ℝ) +
        2 * (layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℝ) := by
    have nonnegative : (0 : ℝ) ≤
        (layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℝ) := Nat.cast_nonneg _
    linarith only [castTerminal, nonnegative]
  have repaired : (q1213BoundaryUShift N R boundary one (parameters.recollisionCap + 2) : ℝ) <
      (K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L) * (q1213BoundaryCount N boundary : ℝ) := by
    calc
      _ ≤ (q1213BoundaryCount N (some one) : ℝ) +
          2 * (layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℝ) := printedEnvelope
      _ < K.cSeven⁻¹ * (q1213BoundaryCount N boundary : ℝ) +
          2 * (K.cTen⁻¹ * (2 * K.cSeven ^ L * (q1213BoundaryCount N boundary : ℝ))) :=
        add_lt_add_of_lt_of_le next (mul_le_mul_of_nonneg_left recollisions (by norm_num))
      _ = _ := by ring
  exact ⟨boundary, one, adjacent, threshold, later, rhoBound, repaired,
    repaired.trans_le (mul_le_mul_of_nonneg_right thin (Nat.cast_nonneg _))⟩

end Boltzmann.HardSphere
