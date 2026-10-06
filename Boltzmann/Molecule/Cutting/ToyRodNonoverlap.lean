module

public import Boltzmann.Basic.PhaseSpace

/-!
# Original non-overlap for ordered positions with physical rank offsets

Adding rank times the positive diameter to ordered scalar positions gives
the paper's original pairwise non-overlap condition after embedding along
a unit direction. Contact occurs precisely at equal scalar positions of
adjacent ranks. Velocities remain arbitrary and no collision schedule,
sorting certificate, or molecule reader is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

/-- The exact separation of two ordered physical ranks, including their
original diameter offsets. -/
theorem toy_rank_offset_distance
    {d N : ℕ} (direction : Velocity d) (hunit : ‖direction‖ = 1)
    (epsilon : ℝ) (hepsilon : 0 ≤ epsilon)
    (coordinates : Fin N → ℝ) (hordered : Monotone coordinates)
    (first second : Fin N) (horder : first ≤ second) :
    dist ((coordinates first + (first.val : ℝ) * epsilon) • direction)
      ((coordinates second + (second.val : ℝ) * epsilon) • direction) =
        coordinates second - coordinates first +
          ((second.val : ℝ) - (first.val : ℝ)) * epsilon := by
  have hc := hordered horder
  have hi : (first.val : ℝ) ≤ (second.val : ℝ) := by exact_mod_cast horder
  rw [dist_comm, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, hunit, mul_one,
    abs_of_nonneg (by nlinarith [mul_nonneg (sub_nonneg.mpr hi) hepsilon])]
  ring

/-- Ordered scalar positions with rank offsets satisfy the original
configuration non-overlap predicate for arbitrary particle velocities. -/
theorem toy_rank_offset_nonoverlap
    {d N : ℕ} (direction : Velocity d) (hunit : ‖direction‖ = 1)
    (epsilon : ℝ) (hepsilon : 0 ≤ epsilon)
    (coordinates : Fin N → ℝ) (hordered : Monotone coordinates)
    (velocities : Fin N → Velocity d) :
    Nonoverlap epsilon (fun rank =>
      ((coordinates rank + (rank.val : ℝ) * epsilon) • direction, velocities rank)) := by
  intro first second hne
  change epsilon ≤ dist ((coordinates first + (first.val : ℝ) * epsilon) • direction)
    ((coordinates second + (second.val : ℝ) * epsilon) • direction)
  have ordered_bound (a b : Fin N) (hab : a < b) :
      epsilon ≤ dist ((coordinates a + (a.val : ℝ) * epsilon) • direction)
        ((coordinates b + (b.val : ℝ) * epsilon) • direction) := by
    rw [toy_rank_offset_distance direction hunit epsilon hepsilon coordinates hordered a b hab.le]
    have hc := hordered hab.le
    have hi : (a.val : ℝ) + 1 ≤ (b.val : ℝ) := by exact_mod_cast hab
    nlinarith [mul_nonneg (by linarith : 0 ≤ (b.val : ℝ) - a.val - 1) hepsilon]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ordered_bound first second hlt
  · rw [dist_comm]
    exact ordered_bound second first hgt

/-- At positive diameter, only adjacent ranks with equal scalar positions
are in contact. Nonadjacent ranks therefore cannot create extra contacts. -/
theorem toy_rank_offset_contact_iff
    {d N : ℕ} (direction : Velocity d) (hunit : ‖direction‖ = 1)
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (coordinates : Fin N → ℝ) (hordered : Monotone coordinates)
    (first second : Fin N) (horder : first < second) :
    dist ((coordinates first + (first.val : ℝ) * epsilon) • direction)
      ((coordinates second + (second.val : ℝ) * epsilon) • direction) = epsilon ↔
        second.val = first.val + 1 ∧ coordinates first = coordinates second := by
  rw [toy_rank_offset_distance direction hunit epsilon hepsilon.le
    coordinates hordered first second horder.le]
  have hc := hordered horder.le
  have hi : first.val + 1 ≤ second.val := horder
  constructor
  · intro heq
    have hadj : second.val = first.val + 1 := by
      by_contra hn
      have htwo : first.val + 2 ≤ second.val := by omega
      have htwo' : (first.val : ℝ) + 2 ≤ (second.val : ℝ) := by exact_mod_cast htwo
      nlinarith [mul_pos (by linarith : 0 < (second.val : ℝ) - first.val - 1) hepsilon]
    refine ⟨hadj, ?_⟩
    have hr : (second.val : ℝ) = (first.val : ℝ) + 1 := by exact_mod_cast hadj
    nlinarith
  · rintro ⟨hadj, hsame⟩
    have hr : (second.val : ℝ) = (first.val : ℝ) + 1 := by exact_mod_cast hadj
    rw [hsame, hr]
    ring

end

end Boltzmann.Molecule
