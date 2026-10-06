module

public import Boltzmann.Estimates.Prop1213OriginalRhoReduction

/-!
# Construct the user-approved half-rho boundary threshold

The correction applies only to the two thresholds in (12.23). Original
rho still includes H0, positive crossings and physical recollisions.
With C7 >= 3 and C10 >= 4 the complete boundary geometric sum is at
most 3/2, hence failure of every half-rho candidate contradicts (7.1).
Choose the maximum of this actual finite candidate set. No candidate
or selector is supplied as an input, and zero rho is kept explicit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

private theorem positive_geometric_sum (bounds : LayerBounds) (lower : bounds.ellLo = 1) :
    (∑ layer : AtomLayer bounds, (1 / 3 : ℝ) ^ layer.val) ≤ 1 / 2 := by
  have finite (n : ℕ) : (∑ k ∈ Finset.range n, (1 / 3 : ℝ) ^ (k + 1)) =
      (1 - (1 / 3 : ℝ) ^ n) / 2 := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  have same : (∑ layer : AtomLayer bounds, (1 / 3 : ℝ) ^ layer.val) =
      ∑ k ∈ Finset.range bounds.ellHi, (1 / 3 : ℝ) ^ (k + 1) := by
    apply Finset.sum_bij (fun layer _ => layer.val - 1)
    · intro layer _
      have low := AtomLayer.lower_le layer
      have high := AtomLayer.le_upper layer
      exact Finset.mem_range.mpr (by omega)
    · intro first _ last _ same
      apply Subtype.ext
      have firstLow := AtomLayer.lower_le first
      have lastLow := AtomLayer.lower_le last
      omega
    · intro k member
      refine ⟨⟨k + 1, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩, Finset.mem_univ _, by simp⟩
      · omega
      · have high := Finset.mem_range.mp member
        omega
    · intro layer _
      have low := AtomLayer.lower_le layer
      congr 1
      omega
  rw [same, finite]
  have nonnegative : 0 ≤ (1 / 3 : ℝ) ^ bounds.ellHi := by positivity
  linarith

/-- The original source itself produces a half-rho candidate, including
H0 in the finite search rather than inventing a physical zero layer. -/
theorem q1213_original_half_threshold_nonempty (M : LabeledMolecule)
    (lower : M.data.layers.bounds.ellLo = 1) (K : LayerSelectionConstants)
    (reduction : q1213OriginalReduction M K) (seven : 3 ≤ K.cSeven) (ten : 4 ≤ K.cTen) :
    ∃ boundary : q1213Boundary M.data.layers.bounds,
      K.cSeven⁻¹ ^ q1213BoundaryIndex boundary * ((M.definition71Rho : ℝ) / 2) ≤
        (q1213BoundaryCount M boundary : ℝ) := by
  classical
  have sevenInverse : K.cSeven⁻¹ ≤ (1 / 3 : ℝ) := by
    have bound := inv_anti₀ (by norm_num : (0 : ℝ) < 3) seven
    norm_num at bound ⊢
    exact bound
  have tenInverse : K.cTen⁻¹ ≤ (1 / 4 : ℝ) := by
    have bound := inv_anti₀ (by norm_num : (0 : ℝ) < 4) ten
    norm_num at bound ⊢
    exact bound
  have positiveBound : (∑ layer : AtomLayer M.data.layers.bounds, K.cSeven⁻¹ ^ layer.val) ≤
      (1 / 2 : ℝ) := by
    refine (Finset.sum_le_sum (fun layer _ => ?_)).trans (positive_geometric_sum _ lower)
    exact pow_le_pow_left₀ (inv_nonneg.mpr (zero_le_one.trans K.one_le_cSeven)) sevenInverse _
  have sumBound : (∑ boundary : q1213Boundary M.data.layers.bounds,
      K.cSeven⁻¹ ^ q1213BoundaryIndex boundary) ≤ (3 / 2 : ℝ) := by
    simp only [Fintype.sum_option, q1213BoundaryIndex, pow_zero]
    linarith
  by_contra absent
  push Not at absent
  have strict : (∑ boundary : q1213Boundary M.data.layers.bounds,
      (q1213BoundaryCount M boundary : ℝ)) <
      ∑ boundary : q1213Boundary M.data.layers.bounds,
        K.cSeven⁻¹ ^ q1213BoundaryIndex boundary * ((M.definition71Rho : ℝ) / 2) :=
    Finset.sum_lt_sum (fun boundary _ => (absent boundary).le)
      ⟨none, Finset.mem_univ _, absent none⟩
  rw [← Finset.sum_mul] at strict
  have counts := strict.trans_le (mul_le_mul_of_nonneg_right sumBound
    (by positivity : (0 : ℝ) ≤ (M.definition71Rho : ℝ) / 2))
  have recollisions := reduction.recollisions_le.trans
    (mul_le_mul_of_nonneg_right tenInverse (Nat.cast_nonneg _))
  have identity : (M.definition71Rho : ℝ) =
      (∑ boundary : q1213Boundary M.data.layers.bounds, (q1213BoundaryCount M boundary : ℝ)) +
        (layerSelectionTotalRecollisions M.data.layers M.wellFormed.bondOrientation : ℝ) := by
    rw [q1213_original_rho_boundary_sum, Nat.cast_add, Nat.cast_sum]
  linarith only [counts, recollisions, identity]

/-- Maximize the constructed candidate set; both approved thresholds
use the same original rho/2 and the same boundary index. -/
theorem q1213_original_half_threshold_maximum (M : LabeledMolecule)
    (lower : M.data.layers.bounds.ellLo = 1) (K : LayerSelectionConstants)
    (reduction : q1213OriginalReduction M K) (seven : 3 ≤ K.cSeven) (ten : 4 ≤ K.cTen) :
    ∃ boundary : q1213Boundary M.data.layers.bounds,
      K.cSeven⁻¹ ^ q1213BoundaryIndex boundary * ((M.definition71Rho : ℝ) / 2) ≤
        (q1213BoundaryCount M boundary : ℝ) ∧
      ∀ later : q1213Boundary M.data.layers.bounds,
        q1213BoundaryIndex boundary < q1213BoundaryIndex later →
        (q1213BoundaryCount M later : ℝ) <
          K.cSeven⁻¹ ^ q1213BoundaryIndex later * ((M.definition71Rho : ℝ) / 2) := by
  classical
  obtain ⟨witness, threshold⟩ := q1213_original_half_threshold_nonempty M lower K reduction seven ten
  let candidates := Finset.univ.filter (fun boundary : q1213Boundary M.data.layers.bounds =>
    K.cSeven⁻¹ ^ q1213BoundaryIndex boundary * ((M.definition71Rho : ℝ) / 2) ≤
      (q1213BoundaryCount M boundary : ℝ))
  have present : witness ∈ candidates := Finset.mem_filter.mpr ⟨Finset.mem_univ _, threshold⟩
  obtain ⟨best, member, maximal⟩ := Finset.exists_max_image candidates q1213BoundaryIndex ⟨witness, present⟩
  refine ⟨best, (Finset.mem_filter.mp member).2, ?_⟩
  intro later larger
  by_contra failure
  have next : later ∈ candidates := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt failure⟩
  exact (not_le_of_gt larger) (maximal later next)

/-- Original rho zero forces every actual boundary count and the same
total recollision count to vanish; no strict threshold is claimed. -/
theorem q1213_original_zero_boundary_counts (M : LabeledMolecule) (zero : M.definition71Rho = 0) :
    (∀ boundary : q1213Boundary M.data.layers.bounds, q1213BoundaryCount M boundary = 0) ∧
      layerSelectionTotalRecollisions M.data.layers M.wellFormed.bondOrientation = 0 := by
  have identity := q1213_original_rho_boundary_sum M
  have sumZero : (∑ boundary : q1213Boundary M.data.layers.bounds, q1213BoundaryCount M boundary) = 0 := by
    omega
  refine ⟨?_, by omega⟩
  intro boundary
  have bound : q1213BoundaryCount M boundary ≤
      ∑ other : q1213Boundary M.data.layers.bounds, q1213BoundaryCount M other :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ boundary)
  omega

end Boltzmann.HardSphere
