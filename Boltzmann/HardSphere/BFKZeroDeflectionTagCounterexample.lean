module

public import Boltzmann.HardSphere.BFKHardSphereReflection

/-!
# Why zero-deflection contact tags cannot be counted as BFK collisions

The supplied BFK.tex allows the non-strict incoming sign. At zero
coefficient its displayed reflection is the identity. Two touching
particles translating with the SAME nonzero velocity therefore admit
arbitrarily many ordered positive-time tags satisfying that algebraic
contact/update rule, while their velocity never changes.

These tags are NOT actual collisions under the project's velocity-change
event convention. The countermodel identifies why that convention is
essential; it does not refute the proved bound on actual reflections.
With two particles there is only one distinct unordered pair, so no
simultaneous distinct-pair event is hidden in the construction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere.BFK

open scoped InnerProductSpace

/-- In every source dimension, a genuinely moving straight two-particle
path has arbitrarily many strictly ordered positive contact tags satisfying
the literal non-strict incoming sign and exact optional reflection formula.
All tagged updates are identities, so they are not velocity-change events. -/
theorem exists_arbitrarily_many_zeroDeflection_contact_tags
    {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    ∃ (x : ℝ → Configuration 2 d) (v : Configuration 2 d)
        (ω : Boltzmann.Velocity d) (tags : Fin m → ℝ),
      ‖ω‖ = 1 ∧ Function.Injective x ∧ StrictMono tags ∧
      (∀ k, 0 < tags k) ∧
      (∀ s t, x t = x s + (t - s) • v) ∧
      (∀ t, x t 0 - x t 1 = ω) ∧
      collisionCoefficient (v 0) (v 1) ω = 0 ∧
      configurationCollision 0 1 ω v = v ∧
      (∀ k, ‖x (tags k) 0 - x (tags k) 1‖ = 1 ∧
        collisionCoefficient (v 0) (v 1) ω ≤ 0 ∧ configurationCollision 0 1 ω v = v) := by
  let ω : Boltzmann.Velocity d := PiLp.single 2 (⟨0, by omega⟩ : Fin d) (1 : ℝ)
  have unit : ‖ω‖ = 1 := by simp [ω]
  let p : Configuration 2 d := PiLp.single 2 (0 : Fin 2) ω
  let v : Configuration 2 d := WithLp.toLp 2 (fun _ : Fin 2 => ω)
  let x := fun t : ℝ => p + t • v
  have contact (t : ℝ) : x t 0 - x t 1 = ω := by
    simp only [x, p, v, PiLp.add_apply, PiLp.smul_apply, PiLp.single_eq_same,
      PiLp.single_eq_of_ne 2 (by decide : (1 : Fin 2) ≠ 0), zero_add]
    abel
  have coefficient : collisionCoefficient (v 0) (v 1) ω = 0 := by
    simp [v, collisionCoefficient]
  have unchanged : configurationCollision 0 1 ω v = v := by
    ext k
    simp [configurationCollision, postVelocity, postPartnerVelocity, v, collisionCoefficient]
  refine ⟨x, v, ω, (fun k => (k.1 : ℝ) + 1), unit, ?_, ?_, ?_, ?_, contact,
    coefficient, unchanged, ?_⟩
  · intro s t same
    have first := congrArg (fun q : Configuration 2 d => ⟪q 0, ω⟫_ℝ) same
    simp only [x, p, v, PiLp.add_apply, PiLp.smul_apply, PiLp.single_eq_same,
      inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, unit, one_pow,
      mul_one] at first
    linarith
  · intro i j less
    have castLess : (i.1 : ℝ) < (j.1 : ℝ) := by exact_mod_cast less
    change (i.1 : ℝ) + 1 < (j.1 : ℝ) + 1
    linarith
  · intro k
    positivity
  · intro s t
    dsimp [x]
    module
  · intro k
    exact ⟨by rw [contact, unit], coefficient.le, unchanged⟩

end Boltzmann.HardSphere.BFK
