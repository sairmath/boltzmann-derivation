module

public import Boltzmann.HardSphere.BFKCollisionSet

/-!
# One collision bound for the whole real line

The same bound on every actual final section implies the same bound on
the whole real carrier. Every finite subset fits in one final section;
two half-line estimates are never added. Finiteness is established before
using `ncard`, whose value on an infinite set must not be read as a count.
The physical restriction and event-identification lemmas are separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

/-- A uniform bound on finite final sections of a real-time set gives
global finiteness with exactly the same bound, including both time
directions. This lemma is purely about the displayed actual set and does
not claim that a physical trajectory has the required section bounds. -/
theorem finite_and_ncard_le_of_uniform_final_sections (s : Set ℝ) (B : ℝ)
    (sections : ∀ a : ℝ, (s ∩ Set.Ici a).Finite ∧
      ((s ∩ Set.Ici a).ncard : ℝ) ≤ B) :
    s.Finite ∧ (s.ncard : ℝ) ≤ B := by
  have bound_finite_subset : ∀ u : Set ℝ, u ⊆ s → u.Finite → (u.ncard : ℝ) ≤ B := by
    intro u hus hu
    obtain ⟨a, ha⟩ := hu.bddBelow
    have subset : u ⊆ s ∩ Set.Ici a := fun x hx => ⟨hus hx, ha hx⟩
    have cardinal := Set.ncard_le_ncard subset (sections a).1
    have realBound : (u.ncard : ℝ) ≤ (s ∩ Set.Ici a).ncard := by
      exact_mod_cast cardinal
    exact realBound.trans (sections a).2
  have finite : s.Finite := by
    by_contra infinite
    obtain ⟨n, hn⟩ := exists_nat_gt B
    obtain ⟨u, hus, hu, cardinal⟩ := Set.Infinite.exists_subset_ncard_eq infinite n
    have bound := bound_finite_subset u hus hu
    rw [cardinal] at bound
    exact (not_le_of_gt hn) bound
  exact ⟨finite, bound_finite_subset s Set.Subset.rfl finite⟩

end Boltzmann.HardSphere
