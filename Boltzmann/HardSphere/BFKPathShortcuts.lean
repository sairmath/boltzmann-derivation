module

public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic

/-!
# Exact path shortcuts for the BFK counting argument

This module accounts for the length saved by replacing ordered disjoint
subpaths with their endpoint chords. A selected interval's endpoints remain
mandatory waypoints. All lengths are sums of actual edge distances, and the
time-index interval conditions are retained explicitly.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

variable {E : Type*} [PseudoMetricSpace E]

/-- Actual edge length of the half-open index interval `[a,b)`. -/
def polygonalIntervalLength (x : ℕ → E) (a b : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico a b, dist (x k) (x (k + 1))

/-- The interval length agrees with the whole-path range sum used in the
reflection estimate. -/
theorem polygonalIntervalLength_zero (x : ℕ → E) (r : ℕ) :
    polygonalIntervalLength x 0 r = ∑ k ∈ Finset.range r, dist (x k) (x (k + 1)) := by
  simp [polygonalIntervalLength, Nat.Ico_zero_eq_range]

/-- Exact additivity at an ordered cut of the edge-index interval. -/
theorem polygonalIntervalLength_add (x : ℕ → E) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    polygonalIntervalLength x a b + polygonalIntervalLength x b c =
      polygonalIntervalLength x a c := by
  exact Finset.sum_Ico_consecutive (fun k => dist (x k) (x (k + 1))) hab hbc

/-- Polygon inequality on the exact subpath carrier. -/
theorem dist_le_polygonalIntervalLength (x : ℕ → E) {a b : ℕ} (hab : a ≤ b) :
    dist (x a) (x b) ≤ polygonalIntervalLength x a b :=
  dist_le_Ico_sum_dist x hab

/-- The length lost when one actual subpath is replaced by its endpoint
chord. -/
def polygonalIntervalLoss (x : ℕ → E) (a b : ℕ) : ℝ :=
  polygonalIntervalLength x a b - dist (x a) (x b)

/-- A shortcut never increases length. -/
theorem polygonalIntervalLoss_nonneg (x : ℕ → E) {a b : ℕ} (hab : a ≤ b) :
    0 ≤ polygonalIntervalLoss x a b :=
  sub_nonneg.mpr (dist_le_polygonalIntervalLength x hab)

/-- All disjoint shortcut losses can be removed while still paying for the
distance between the original outer endpoints. -/
theorem polygonalPath_disjoint_shortcuts
    (t : ℕ) (x : ℕ → E) (a b : ℕ → ℕ) (l r : ℕ)
    (outer : l ≤ r)
    (inside : ∀ i < t, l ≤ a i ∧ a i ≤ b i ∧ b i ≤ r)
    (ordered : ∀ i j, i < j → j < t → b i ≤ a j) :
    (∑ i ∈ Finset.range t, polygonalIntervalLoss x (a i) (b i)) +
      dist (x l) (x r) ≤ polygonalIntervalLength x l r := by
  induction t generalizing r with
  | zero => simpa using dist_le_polygonalIntervalLength x outer
  | succ t ih =>
      obtain ⟨hlat, hatbt, hbtr⟩ := inside t (by omega)
      have hpre := ih (a t) hlat (by
        intro i hi
        exact ⟨(inside i (by omega)).1, (inside i (by omega)).2.1,
          ordered i t hi (by omega)⟩) (by
        intro i j hij hj
        exact ordered i j hij (by omega))
      have hsuf := dist_le_polygonalIntervalLength x hbtr
      have hsplit₁ := polygonalIntervalLength_add x hlat hatbt
      have hsplit₂ := polygonalIntervalLength_add x (le_trans hlat hatbt) hbtr
      have ht₁ := dist_triangle (x l) (x (a t)) (x r)
      have ht₂ := dist_triangle (x (a t)) (x (b t)) (x r)
      rw [Finset.sum_range_succ]
      unfold polygonalIntervalLoss at hpre ⊢
      linarith

/-- All disjoint shortcut losses can be removed while preserving the
selected interval's two endpoints as mandatory waypoints. This is the exact
metric inequality used for the BFK alpha/beta comparison. -/
theorem polygonalPath_disjoint_shortcuts_through
    (t : ℕ) (x : ℕ → E) (a b : ℕ → ℕ) (l r j : ℕ)
    (inside : ∀ i < t, l ≤ a i ∧ a i ≤ b i ∧ b i ≤ r)
    (ordered : ∀ i k, i < k → k < t → b i ≤ a k)
    (selected : j < t) :
    (∑ i ∈ Finset.range t, polygonalIntervalLoss x (a i) (b i)) +
      dist (x l) (x (a j)) + dist (x (a j)) (x (b j)) +
      dist (x (b j)) (x r) ≤ polygonalIntervalLength x l r := by
  induction t generalizing r with
  | zero => omega
  | succ t ih =>
      obtain ⟨hlat, hatbt, hbtr⟩ := inside t (by omega)
      have hinside : ∀ i < t, l ≤ a i ∧ a i ≤ b i ∧ b i ≤ a t := by
        intro i hi
        exact ⟨(inside i (by omega)).1, (inside i (by omega)).2.1,
          ordered i t hi (by omega)⟩
      have hordered : ∀ i k, i < k → k < t → b i ≤ a k := by
        intro i k hik hk
        exact ordered i k hik (by omega)
      have hsuf := dist_le_polygonalIntervalLength x hbtr
      have hsplit₁ := polygonalIntervalLength_add x hlat hatbt
      have hsplit₂ := polygonalIntervalLength_add x (le_trans hlat hatbt) hbtr
      rw [Finset.sum_range_succ]
      by_cases hj : j = t
      · subst j
        have hpre := polygonalPath_disjoint_shortcuts t x a b l (a t)
          hlat hinside hordered
        unfold polygonalIntervalLoss at hpre ⊢
        linarith
      · have hjt : j < t := by omega
        have hpre := ih (a t) hinside hordered hjt
        have ht₁ := dist_triangle (x (b j)) (x (a t)) (x r)
        have ht₂ := dist_triangle (x (a t)) (x (b t)) (x r)
        unfold polygonalIntervalLoss at hpre ⊢
        linarith

/-- A point lying on an actual edge creates no more triangle excess than
the loss of the containing subpath. The edge-carrier equality is explicit,
so this theorem applies to an affine segment point without assuming the
desired subpath estimate. -/
theorem triangleExcess_le_polygonalIntervalLoss_of_on_edge
    (x : ℕ → E) (a b k : ℕ) (z : E)
    (hak : a ≤ k) (hkb : k < b)
    (onEdge : dist (x k) z + dist z (x (k + 1)) = dist (x k) (x (k + 1))) :
    dist (x a) z + dist z (x b) - dist (x a) (x b) ≤
      polygonalIntervalLoss x a b := by
  have hleft := dist_le_polygonalIntervalLength x hak
  have hright := dist_le_polygonalIntervalLength x (show k + 1 ≤ b by omega)
  have htleft := dist_triangle (x a) (x k) z
  have htright := dist_triangle z (x (k + 1)) (x b)
  have hs₁ := polygonalIntervalLength_add x hak (show k ≤ k + 1 by omega)
  have hs₂ := polygonalIntervalLength_add x (show a ≤ k + 1 by omega)
    (show k + 1 ≤ b by omega)
  have hedge : polygonalIntervalLength x k (k + 1) = dist (x k) (x (k + 1)) := by
    simp [polygonalIntervalLength]
  unfold polygonalIntervalLoss
  linarith

/-- The actual ordered subpaths and edge comparison points imply the strict
sum-alpha versus beta inequality whenever the whole path is strictly shorter
than its route through the selected common-intersection point. -/
theorem polygonalPath_sum_triangleExcess_lt
    (t : ℕ) (x : ℕ → E) (a b edge : ℕ → ℕ) (z : ℕ → E)
    (l r j : ℕ) (g : E)
    (inside : ∀ i < t, l ≤ a i ∧ a i ≤ b i ∧ b i ≤ r)
    (ordered : ∀ i k, i < k → k < t → b i ≤ a k)
    (edge_inside : ∀ i < t, a i ≤ edge i ∧ edge i < b i)
    (onEdge : ∀ i < t, dist (x (edge i)) (z i) +
      dist (z i) (x (edge i + 1)) = dist (x (edge i)) (x (edge i + 1)))
    (selected : j < t)
    (strictLength : polygonalIntervalLength x l r < dist (x l) g + dist g (x r)) :
    (∑ i ∈ Finset.range t,
      (dist (x (a i)) (z i) + dist (z i) (x (b i)) - dist (x (a i)) (x (b i)))) <
      dist (x (a j)) g + dist g (x (b j)) - dist (x (a j)) (x (b j)) := by
  have hshortcut := polygonalPath_disjoint_shortcuts_through t x a b l r j
    inside ordered selected
  have halpha :
      (∑ i ∈ Finset.range t,
        (dist (x (a i)) (z i) + dist (z i) (x (b i)) - dist (x (a i)) (x (b i)))) ≤
      ∑ i ∈ Finset.range t, polygonalIntervalLoss x (a i) (b i) := by
    apply Finset.sum_le_sum
    intro i hi
    have hit : i < t := Finset.mem_range.mp hi
    exact triangleExcess_le_polygonalIntervalLoss_of_on_edge x (a i) (b i) (edge i)
      (z i) (edge_inside i hit).1 (edge_inside i hit).2 (onEdge i hit)
  have hfirst := dist_triangle (x l) (x (a j)) g
  have hlast := dist_triangle g (x (b j)) (x r)
  linarith

/-- Every point with an ordered affine parameter lies on its actual edge in
the metric sense required above. Neither the edge nor its velocity must be
nonzero for this identity. -/
theorem affine_edge_point_dist_add {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p v : F) (length s : ℝ) (hs : 0 ≤ s) (hsl : s ≤ length) :
    dist p (p + s • v) + dist (p + s • v) (p + length • v) =
      dist p (p + length • v) := by
  have hl : 0 ≤ length := le_trans hs hsl
  have he₁ : p - (p + s • v) = (-s) • v := by module
  have he₂ : (p + s • v) - (p + length • v) = (s - length) • v := by module
  have he₃ : p - (p + length • v) = (-length) • v := by module
  simp only [dist_eq_norm, he₁, he₂, he₃, norm_smul, Real.norm_eq_abs,
    abs_neg, abs_of_nonneg hs, abs_of_nonneg hl, abs_of_nonpos (sub_nonpos.mpr hsl)]
  ring

end Boltzmann.HardSphere
