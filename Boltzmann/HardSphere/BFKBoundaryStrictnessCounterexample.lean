module

public import Boltzmann.HardSphere.BFKFiniteTrajectory

/-!
# A genuine cylinder-path counterexample to the supplied strict clause

BFK.tex Lemma 2 permits the comparison point to lie on the boundary of
the common cylinder intersection, but then claims strictness whenever a
collision occurs. A radial single collision at the comparison point has
equality. The construction here uses the ACTUAL hard-sphere pair update,
unit normals, positive flight lengths and a genuine velocity change.

The counterexample is realized with two particles in every dimension at
least two. It does not refute the nonstrict length bound or the proved
strict-interior repair used by the collision-count argument.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere.BFK

open scoped InnerProductSpace BigOperators

/-- One strictly incoming radial collision at the supplied actual contact
configuration. The two endpoints coincide outside the reflecting cylinder.
All velocities are genuine configuration-space pair reflections. -/
def radialSingleReflectionTrajectory {N d : ℕ}
    (p : Configuration N d) (i j : Fin N) (hij : i ≠ j)
    (ω : Boltzmann.Velocity d) (unit : ‖ω‖ = 1)
    (contact : p i - p j = ω) : FiniteTrajectory N d := by
  let u := collisionCylinderNormal i j ω
  have hu : ‖u‖ = 1 := norm_collisionCylinderNormal i j hij ω unit
  have inward : ⟪-u, u⟫_ℝ = -1 := by
    rw [inner_neg_left, real_inner_self_eq_norm_sq, hu]
    norm_num
  have reflected : configurationCollision i j ω (-u) = u := by
    rw [configurationCollision_eq_reflection _ _ _ hij]
    change -u - (2 * ⟪-u, u⟫_ℝ) • u = u
    rw [inward]
    module
  have changed : u ≠ -u := by
    intro same
    have he := congrArg (fun v => ⟪v, u⟫_ℝ) same
    rw [inward, real_inner_self_eq_norm_sq, hu] at he
    norm_num at he
  refine {
    collisionCount := 1
    position := fun k => if k = 1 then p else p + u
    velocity := fun k => if k = 0 then -u else u
    flightLength := fun _ => 1
    first := fun _ => i
    second := fun _ => j
    normal := fun _ => ω
    flightLength_pos := fun _ _ => zero_lt_one
    velocity_unit := ?_
    flight := ?_
    distinct := fun _ _ => hij
    normal_unit := fun _ _ => unit
    contact := ?_
    incoming := ?_
    collision := ?_
    collision_changes := ?_
  }
  · intro k _
    split_ifs <;> simpa only [norm_neg] using hu
  · intro k hk
    have cases : k = 0 ∨ k = 1 := by omega
    rcases cases with rfl | rfl <;> simp
  · intro k hk
    have hk0 : k = 0 := by omega
    simpa [hk0] using contact
  · intro k hk
    have hk0 : k = 0 := by omega
    subst k
    apply (collisionCylinder_incoming_iff (-u) i j ω).mp
    change ⟪-u, u⟫_ℝ ≤ 0
    rw [inward]
    norm_num
  · intro k hk
    have hk0 : k = 0 := by omega
    subst k
    simpa using reflected.symm
  · intro k hk
    have hk0 : k = 0 := by omega
    subst k
    simpa using changed

/-- The radial physical path has one genuine collision, a common-cylinder
comparison point, and equality rather than strictness in the source bound. -/
theorem radialSingleReflectionTrajectory_length_eq
    {N d : ℕ} (p : Configuration N d) (i j : Fin N) (hij : i ≠ j)
    (ω : Boltzmann.Velocity d) (unit : ‖ω‖ = 1) (contact : p i - p j = ω) :
    let path := radialSingleReflectionTrajectory p i j hij ω unit contact
    path.collisionCount = 1 ∧
      (∀ k < path.collisionCount, p ∈ cylinder (path.first k) (path.second k)) ∧
      (∑ k ∈ Finset.range (path.collisionCount + 1),
        dist (path.position k) (path.position (k + 1))) =
        dist (path.position 0) p + dist p (path.position (path.collisionCount + 1)) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro _ _
    change ‖p i - p j‖ ≤ 1
    rw [contact, unit]
  · simp [radialSingleReflectionTrajectory, Finset.sum_range_succ]

/-- A concrete two-particle witness exists in every source dimension.
There is only one unordered distinct particle pair, so the example has no
multiple reflection. The physical diameter is the source unit diameter. -/
theorem exists_twoParticle_boundary_strictness_counterexample
    {d : ℕ} (hd : 2 ≤ d) :
    ∃ (path : FiniteTrajectory 2 d) (g : Configuration 2 d),
      path.collisionCount = 1 ∧
      (∀ k < path.collisionCount, g ∈ cylinder (path.first k) (path.second k)) ∧
      ¬ ((∑ k ∈ Finset.range (path.collisionCount + 1),
          dist (path.position k) (path.position (k + 1))) <
        dist (path.position 0) g + dist g (path.position (path.collisionCount + 1))) := by
  let ω : Boltzmann.Velocity d := PiLp.single 2 (⟨0, by omega⟩ : Fin d) (1 : ℝ)
  have unit : ‖ω‖ = 1 := by simp [ω]
  let p : Configuration 2 d := PiLp.single 2 (0 : Fin 2) ω
  have contact : p 0 - p 1 = ω := by simp [p]
  let path := radialSingleReflectionTrajectory p 0 1 (by decide) ω unit contact
  obtain ⟨count, common, equality⟩ :=
    radialSingleReflectionTrajectory_length_eq p 0 1 (by decide) ω unit contact
  exact ⟨path, p, count, common, by rw [equality]; exact lt_irrefl _⟩

end Boltzmann.HardSphere.BFK
