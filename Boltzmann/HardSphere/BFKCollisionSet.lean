module

public import Boltzmann.HardSphere.RegularTrajectory

/-!
# Global finiteness from uniform finite-horizon collision bounds

A set-cardinality convention must not identify an infinite collision set
with a finite one. This module first proves genuine finiteness using finite
subsets and only then bounds the global `ncard`. No compactness or local
finiteness is inferred merely from the word "discrete".
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open scoped NNReal

/-- Uniformly bounded finite initial sections of a nonnegative-time set
force the entire set to be finite with the same real-valued bound. -/
theorem finite_and_ncard_le_of_uniform_initial_sections (s : Set ℝ≥0) (B : ℝ)
    (sections : ∀ T : ℝ≥0, (s ∩ Set.Iic T).Finite ∧
      ((s ∩ Set.Iic T).ncard : ℝ) ≤ B) :
    s.Finite ∧ (s.ncard : ℝ) ≤ B := by
  classical
  have bound_finite_subset : ∀ u : Set ℝ≥0, u ⊆ s → u.Finite → (u.ncard : ℝ) ≤ B := by
    intro u hus hu
    let T : ℝ≥0 := hu.toFinset.sup id
    have hsub : u ⊆ s ∩ Set.Iic T := by
      intro x hx
      refine ⟨hus hx, ?_⟩
      exact Finset.le_sup (f := id) (hu.mem_toFinset.mpr hx)
    have hcard := Set.ncard_le_ncard hsub (sections T).1
    have hreal : (u.ncard : ℝ) ≤ (s ∩ Set.Iic T).ncard := by exact_mod_cast hcard
    exact hreal.trans (sections T).2
  have hs : s.Finite := by
    by_contra hinfinite
    obtain ⟨n, hn⟩ := exists_nat_gt B
    obtain ⟨u, hus, hu, hcard⟩ := Set.Infinite.exists_subset_ncard_eq hinfinite n
    have hb := bound_finite_subset u hus hu
    rw [hcard] at hb
    exact (not_le_of_gt hn) hb
  exact ⟨hs, bound_finite_subset s Set.Subset.rfl hs⟩

/-- Actual admissibility and uniform bounds on every regular finite horizon
produce the existing global collision-bound certificate. -/
theorem globalCollisionBound_of_uniform_horizon_bounds
    {d N : ℕ} {ε B : ℝ} {γ : RawTrajectory d N}
    (admissible : AdmissibleTrajectory ε γ)
    (regular : ∀ T : ℝ≥0, RegularTrajectoryOn ε γ T)
    (bounds : ∀ T : ℝ≥0, ((regular T).collisionCount : ℝ) ≤ B) :
    GlobalCollisionBound ε γ B := by
  have h := finite_and_ncard_le_of_uniform_initial_sections (collisionTimes ε γ) B
    (fun T => ⟨(regular T).collisionTimesFinite, bounds T⟩)
  exact ⟨admissible, h.1, h.2⟩

end Boltzmann.HardSphere
