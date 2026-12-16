module

public import Boltzmann.Molecule.Cutting.ToySortedRods
public import Mathlib.Topology.Order.LeftRight

/-!
# Incoming sorting and the original left-continuous velocity convention

A strict key comparison at an event persists in a left neighborhood.
At a position tie, the negative-velocity key is essential: the larger
velocity approaches from the left and is therefore already ranked first.
Finite intersection of these pointwise comparisons fixes the entire actual
sorting permutation, including its value at the event itself.

The original sorted raw trajectory consequently has left-continuous
velocities at every nonnegative time, including zero. No simple-event,
trajectory-admissibility or eventual-permutation assumption is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Filter Topology Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- Each strict original key comparison persists to the left of its time.
A tie uses the incoming negative-velocity ordering, not a right-side limit. -/
theorem toyGhostKey_eventually_lt_left {N : ℕ} (X V : Fin N → ℝ)
    (time : ℝ) (first second : Fin N)
    (horder : toyGhostKey X V time first < toyGhostKey X V time second) :
    ∀ᶠ t in 𝓝[Set.Iic time] time,
      toyGhostKey X V t first < toyGhostKey X V t second := by
  simp only [toyGhostKey, Prod.Lex.toLex_lt_toLex, neg_lt_neg_iff] at horder ⊢
  rcases horder with hposition | ⟨htie, hvelocity⟩
  · have hfirst : ContinuousAt (fun t : ℝ => X first + t * V first) time := by fun_prop
    have hsecond : ContinuousAt (fun t : ℝ => X second + t * V second) time := by fun_prop
    exact ((hfirst.eventually_lt hsecond hposition).filter_mono nhdsWithin_le_nhds).mono
      fun _ h => Or.inl h
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change t ≤ time at ht
    rcases lt_or_eq_of_le ht with hlt | rfl
    · left
      have hproduct : 0 < (time - t) * (V first - V second) :=
        mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hvelocity)
      nlinarith [htie]
    · exact Or.inr ⟨htie, hvelocity⟩

/-- The actual rank-to-original-label permutation is constant in a left
neighborhood, equal to its event-time incoming permutation. -/
theorem toyGhostLabelPermutation_eventually_eq_left {N : ℕ} (X V : Fin N → ℝ)
    (hV : Function.Injective V) (time : ℝ) :
    ∀ᶠ t in 𝓝[Set.Iic time] time,
      toyGhostLabelPermutation X V t = toyGhostLabelPermutation X V time := by
  have hstrict : StrictMono
      (toyGhostKey X V time ∘ toyGhostLabelPermutation X V time) :=
    (Tuple.monotone_sort (toyGhostKey X V time)).strictMono_of_injective
      ((toyGhostKey_injective_of_velocity_injective X V hV time).comp
        (toyGhostLabelPermutation X V time).injective)
  have hpair (first second : Fin N) :
      ∀ᶠ t in 𝓝[Set.Iic time] time, first < second →
        toyGhostKey X V t (toyGhostLabelPermutation X V time first) <
          toyGhostKey X V t (toyGhostLabelPermutation X V time second) := by
    by_cases hlt : first < second
    · exact (toyGhostKey_eventually_lt_left X V time _ _ (hstrict hlt)).mono
        fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hlt h).elim
  filter_upwards [Filter.eventually_all.mpr fun first =>
    Filter.eventually_all.mpr fun second => hpair first second] with t ht
  have hstrictAt : StrictMono
      (toyGhostKey X V t ∘ toyGhostLabelPermutation X V time) :=
    fun _ _ h => ht _ _ h
  have hsorted : toyGhostLabelPermutation X V time = Tuple.sort (toyGhostKey X V t) := by
    apply Tuple.eq_sort_iff.mpr
    refine ⟨hstrictAt.monotone, ?_⟩
    intro first second hlt heq
    exact ((hstrictAt hlt).ne heq).elim
  exact hsorted.symm

/-- Every original physical rank of the sorted raw trajectory has the
paper's left-continuous velocity, with no positivity restriction on time. -/
theorem toySortedRodTrajectory_velocity_leftContinuous {d N : ℕ}
    (direction : Velocity d) (epsilon : ℝ) (X V : Fin N → ℝ)
    (hV : Function.Injective V) (rank : Fin N) (time : ℝ≥0) :
    VelocityLeftContinuousAt (toySortedRodTrajectory direction epsilon X V) rank time := by
  have hcoe : Tendsto (fun t : ℝ≥0 => (t : ℝ))
      (𝓝[Set.Iic time] time) (𝓝[Set.Iic (time : ℝ)] (time : ℝ)) :=
    NNReal.continuous_coe.continuousWithinAt.tendsto_nhdsWithin fun _ ht => ht
  have hperm := hcoe.eventually (toyGhostLabelPermutation_eventually_eq_left X V hV (time : ℝ))
  have hvelocity : trajectoryVelocity (toySortedRodTrajectory direction epsilon X V) rank
      =ᶠ[𝓝[Set.Iic time] time]
      fun _ => V (toyGhostLabelPermutation X V (time : ℝ) rank) • direction := by
    filter_upwards [hperm] with t ht
    change V (toyGhostLabelPermutation X V (t : ℝ) rank) • direction = _
    rw [ht]
  exact continuousWithinAt_const.congr_of_eventuallyEq hvelocity rfl

end
end Boltzmann.Molecule
