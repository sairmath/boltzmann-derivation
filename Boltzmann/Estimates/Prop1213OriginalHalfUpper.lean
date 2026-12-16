module

public import Boltzmann.Estimates.Prop1213ActualHalfTerminalAvoidance

/-!
# Construct the corrected original upper selector

The selected boundary ranges over H0 and the original positive crossings.
The chosen physical and thin layers still range over the original types.
Only the two (12.23) thresholds change to rho/2. The first actual drop of
the same avoidance counts supplies (12.24), including the lowest fiber.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

/-- The actual choices and threshold rules, with no component or gain
conclusion stored as a field. Existence is proved from source data below. -/
structure q1213OriginalHalfUpper (M : LabeledMolecule) (R : M.data.layers.Refinement)
    (gamma : ℕ) (K : LayerSelectionConstants) where
  boundary : q1213Boundary M.data.layers.bounds
  layerOne : AtomLayer M.data.layers.bounds
  adjacent : q1213BoundaryIndex boundary + 1 = layerOne.val
  crossing_ge : K.cSeven⁻¹ ^ q1213BoundaryIndex boundary * ((M.definition71Rho : ℝ) / 2) ≤
    (q1213BoundaryCount M boundary : ℝ)
  crossing_lt : ∀ later : q1213Boundary M.data.layers.bounds,
    q1213BoundaryIndex boundary < q1213BoundaryIndex later →
    (q1213BoundaryCount M later : ℝ) <
      K.cSeven⁻¹ ^ q1213BoundaryIndex later * ((M.definition71Rho : ℝ) / 2)
  thinIndex : ℕ
  thinIndex_le : thinIndex ≤ gamma + 1
  u_ge : K.cSix⁻¹ ^ thinIndex * (q1213BoundaryCount M boundary : ℝ) ≤
    (q1213BoundaryUShift M R boundary layerOne thinIndex : ℝ)
  u_lt : (q1213BoundaryUShift M R boundary layerOne (thinIndex + 1) : ℝ) <
    K.cSix⁻¹ ^ (thinIndex + 1) * (q1213BoundaryCount M boundary : ℝ)

namespace q1213OriginalHalfUpper

variable {M : LabeledMolecule} {R : M.data.layers.Refinement} {gamma : ℕ} {K : LayerSelectionConstants}

/-- The unchanged actual upper thin layer. -/
def zetaU (sel : q1213OriginalHalfUpper M R gamma K) : ThinLayer M.data.layers.bounds :=
  ⟨sel.layerOne, sel.thinIndex⟩

/-- The count of the chosen original boundary, including H0. -/
noncomputable def rhoPrime (sel : q1213OriginalHalfUpper M R gamma K) : ℕ :=
  q1213BoundaryCount M sel.boundary

/-- The original selected lines first met in the chosen actual fiber. -/
noncomputable def lineSet (sel : q1213OriginalHalfUpper M R gamma K) : Finset M.data.incidence.Line :=
  q1213BoundaryLineSet M R sel.boundary sel.layerOne sel.thinIndex

/-- The actual cardinality, not an independently supplied density. -/
noncomputable def rhoSecond (sel : q1213OriginalHalfUpper M R gamma K) : ℕ := sel.lineSet.card

end q1213OriginalHalfUpper

/-- The same finite thin-index maximization works at every actual
boundary, including H0, because u at zero equals its boundary count. -/
theorem q1213_original_boundary_thin_index (M : LabeledMolecule) (R : M.data.layers.Refinement)
    (boundary : q1213Boundary M.data.layers.bounds) (one : AtomLayer M.data.layers.bounds)
    (gamma : ℕ) (K : LayerSelectionConstants)
    (terminal : (q1213BoundaryUShift M R boundary one (gamma + 2) : ℝ) <
      K.cSix⁻¹ ^ (gamma + 2) * (q1213BoundaryCount M boundary : ℝ)) :
    ∃ j : ℕ, j ≤ gamma + 1 ∧
      K.cSix⁻¹ ^ j * (q1213BoundaryCount M boundary : ℝ) ≤
        (q1213BoundaryUShift M R boundary one j : ℝ) ∧
      (q1213BoundaryUShift M R boundary one (j + 1) : ℝ) <
        K.cSix⁻¹ ^ (j + 1) * (q1213BoundaryCount M boundary : ℝ) := by
  classical
  let candidates := (Finset.range (gamma + 2)).filter (fun j =>
    K.cSix⁻¹ ^ j * (q1213BoundaryCount M boundary : ℝ) ≤
      (q1213BoundaryUShift M R boundary one j : ℝ))
  have zero : 0 ∈ candidates := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rw [pow_zero, one_mul, (q1213_boundary_avoiding_zero M R boundary one).2]
  obtain ⟨j, member, maximal⟩ := Finset.exists_max_image candidates (fun k => k) ⟨0, zero⟩
  obtain ⟨bounded, threshold⟩ := Finset.mem_filter.mp member
  have small := Finset.mem_range.mp bounded
  refine ⟨j, by omega, threshold, ?_⟩
  by_cases last : j = gamma + 1
  · rw [last]
    exact terminal
  · by_contra failure
    have next : j + 1 ∈ candidates :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_of_not_gt failure⟩
    have impossible := maximal (j + 1) next
    omega

/-- Original pre-O source data construct (12.23)-(12.24) on the actual
target and refinement. Neither an upper selector nor a candidate nor a
terminal bound is an input. -/
theorem q1213_actual_original_half_upper_exists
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
    Nonempty (q1213OriginalHalfUpper N R parameters.recollisionCap K) := by
  obtain ⟨boundary, one, adjacent, crossing, later, _, _, terminal⟩ :=
    q1213_actual_half_boundary_terminal M N member trace chosen budget R empty indexCap K reduction
      positive seven ten L layerCap top thin
  obtain ⟨j, bounded, before, after⟩ :=
    q1213_original_boundary_thin_index N R boundary one parameters.recollisionCap K terminal
  exact ⟨{
    boundary := boundary
    layerOne := one
    adjacent := adjacent
    crossing_ge := crossing
    crossing_lt := later
    thinIndex := j
    thinIndex_le := bounded
    u_ge := before
    u_lt := after }⟩

end Boltzmann.HardSphere
