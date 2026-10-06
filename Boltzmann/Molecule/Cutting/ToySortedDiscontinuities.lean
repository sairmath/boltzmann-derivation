module

public import Boltzmann.Molecule.Cutting.ToySortedRods
public import Boltzmann.Molecule.Cutting.ToyAffineCrossing

/-!
# Velocity discontinuities of the constructed sorted path

Away from an actual original-pair crossing, all scalar positions are
strictly ordered. The corresponding original-label permutation is locally
constant in a full neighborhood. Thus every velocity is continuous there,
and the original velocity-discontinuity set is a subset of the explicit
finite pair-event set. No simplicity of events or collision law is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Filter Topology Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- Away from the complete original-pair event set, the actual sorting
permutation is constant in a full neighborhood, not only on one side. -/
theorem toyGhostLabelPermutation_eventually_eq_of_not_crossing {N : ℕ}
    (X V : Fin N → ℝ) (hV : Function.Injective V) (time : ℝ)
    (htime : time ∉ toyAffineCrossingTimes X V) :
    ∀ᶠ t in 𝓝 time,
      toyGhostLabelPermutation X V t = toyGhostLabelPermutation X V time := by
  have hstrict : StrictMono (fun rank =>
      X (toyGhostLabelPermutation X V time rank) +
        time * V (toyGhostLabelPermutation X V time rank)) :=
    (toyGhostLabelPermutation_positions_monotone X V time).strictMono_of_injective
      ((toyAffine_coordinates_injective_of_not_mem X V hV time htime).comp
        (toyGhostLabelPermutation X V time).injective)
  have hp (r s : Fin N) : ∀ᶠ t in 𝓝 time, r < s →
      X (toyGhostLabelPermutation X V time r) + t * V (toyGhostLabelPermutation X V time r) <
        X (toyGhostLabelPermutation X V time s) + t * V (toyGhostLabelPermutation X V time s) := by
    by_cases hrs : r < s
    · have hr : ContinuousAt (fun t : ℝ =>
          X (toyGhostLabelPermutation X V time r) +
            t * V (toyGhostLabelPermutation X V time r)) time := by fun_prop
      have hs : ContinuousAt (fun t : ℝ =>
          X (toyGhostLabelPermutation X V time s) +
            t * V (toyGhostLabelPermutation X V time s)) time := by fun_prop
      exact (hr.eventually_lt hs (hstrict hrs)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hrs h).elim
  filter_upwards [Filter.eventually_all.mpr fun r =>
    Filter.eventually_all.mpr fun s => hp r s] with t ht
  have hk : StrictMono (toyGhostKey X V t ∘ toyGhostLabelPermutation X V time) := by
    intro r s hrs
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (ht r s hrs))
  symm
  apply Tuple.eq_sort_iff.mpr
  exact ⟨hk.monotone, fun _ _ hrs heq => ((hk hrs).ne heq).elim⟩

/-- Every original physical rank has continuous velocity at a time outside
the actual finite set of scalar pair crossings. -/
theorem toySortedRodTrajectory_velocity_continuous_of_not_crossing {d N : ℕ}
    (direction : Velocity d) (epsilon : ℝ) (X V : Fin N → ℝ)
    (hV : Function.Injective V) (rank : Fin N) (time : ℝ≥0)
    (htime : (time : ℝ) ∉ toyAffineCrossingTimes X V) :
    VelocityContinuousAt (toySortedRodTrajectory direction epsilon X V) rank time := by
  have hp := NNReal.continuous_coe.continuousAt.eventually
    (toyGhostLabelPermutation_eventually_eq_of_not_crossing X V hV (time : ℝ) htime)
  have hv : trajectoryVelocity (toySortedRodTrajectory direction epsilon X V) rank
      =ᶠ[𝓝 time] fun _ => V (toyGhostLabelPermutation X V (time : ℝ) rank) • direction := by
    filter_upwards [hp] with t ht
    change V (toyGhostLabelPermutation X V (t : ℝ) rank) • direction = _
    rw [ht]
  exact continuousAt_const.congr_of_eventuallyEq hv

/-- The original velocity-discontinuity times are among the explicitly
constructed original-pair crossing times on the actual nonnegative axis. -/
theorem toySortedRodTrajectory_discontinuityTimes_subset {d N : ℕ}
    (direction : Velocity d) (epsilon : ℝ) (X V : Fin N → ℝ)
    (hV : Function.Injective V) :
    velocityDiscontinuityTimes (toySortedRodTrajectory direction epsilon X V) ⊆
      (fun t : ℝ≥0 => (t : ℝ)) ⁻¹' (toyAffineCrossingTimes X V : Set ℝ) := by
  rintro time ⟨rank, hdiscontinuous⟩
  by_contra htime
  exact hdiscontinuous
    (toySortedRodTrajectory_velocity_continuous_of_not_crossing direction epsilon X V hV
      rank time htime)

/-- In particular, the constructed path has a finite original set of
velocity-discontinuity times; its discreteness is a consequence. -/
theorem toySortedRodTrajectory_discontinuityTimes_finite {d N : ℕ}
    (direction : Velocity d) (epsilon : ℝ) (X V : Fin N → ℝ)
    (hV : Function.Injective V) :
    (velocityDiscontinuityTimes (toySortedRodTrajectory direction epsilon X V)).Finite :=
  ((toyAffineCrossingTimes X V).finite_toSet.preimage NNReal.coe_injective.injOn).subset
    (toySortedRodTrajectory_discontinuityTimes_subset direction epsilon X V hV)

end
end Boltzmann.Molecule
