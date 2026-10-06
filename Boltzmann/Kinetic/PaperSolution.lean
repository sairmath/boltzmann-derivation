module

public import Boltzmann.Kinetic.MildSolution

/-!
# Legacy extended-time characteristic solution predicate

AUDIT STATUS (2026-09-12): this historical predicate requires collision
finiteness at ALL real times and two-sided derivatives even at the endpoints.
These extra extension requirements are not printed in Theorem 1. They are
removed in `Boltzmann.Kinetic.IntervalClassicalSolution`, whose new predicate
depends only on `[0,T]` and is explicitly classical along characteristics.
The old declaration is preserved for compatibility; the new file proves its
one-way transport and an explicit chain-rule bridge. The source's unspecified
solution-class convention remains unresolved, not silently identified with
either interface.

Definition 1.4 prints the Cauchy problem in differential form,

```text
(d_t + v . grad_x) f = Q(f),    f(0, x, v) = f_0(x, v)
```

and Theorem 1 then says only "suppose the solution `f(t,z)` to the Boltzmann
equation (1.13) exists on `[0, t_fin]`".  The source does not say which notion of
solution is meant -- classical, strong, mild or weak -- and the plan requires
that this be recorded rather than silently resolved.  It is recorded here.

What is formalized is the printed equation read literally.  The left-hand side
of (1.13) is the derivative along free-transport characteristics, so the
predicate says exactly that: moving with a phase point, the rate of change of
the density is the collision operator there.  No `d_t` and `grad_x` appear
separately, because their combination is what the equation uses.

The connection to the mild predicate is proved in one direction only.  A
solution in this sense, together with interval integrability of the Duhamel
integrand, is a mild solution: that is the fundamental theorem of calculus along
characteristics.  The converse is *not* proved and is not claimed; a mild
solution need not be differentiable, and nothing here says the two notions
agree.

As with the mild predicate, the collision operator is real valued and consumes a
finiteness certificate, so finiteness is a visible field and the differential
identity is stated on real values.
-/

@[expose] public section

namespace Boltzmann.Kinetic

open MeasureTheory intervalIntegral
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The legacy all-real-time, two-sided characteristic predicate. It imposes
extension requirements beyond the printed interval and is not a frozen
paper-facing definition. Its interval-local successor and explicit bridges
are in `Boltzmann.Kinetic.IntervalClassicalSolution`. -/
structure PaperBoltzmannSolution (T : ℝ) (initial : NonnegativePhaseDensity d)
    (f : TimeDependentDensity d) : Prop where
  /-- The collision integrals are finite wherever the operator is formed. -/
  collision_finite : ∀ s : ℝ, ∀ w : Boltzmann.PhasePoint d,
    CollisionIntegralsFinite (f s) w.1 w.2
  /-- The solution starts at the initial datum. -/
  initial_eq : f 0 = initial
  /-- Equation (1.13), as the derivative along a characteristic.  Following the
  phase point `freeTransport s w`, the density changes at the rate given by the
  collision operator at that point. -/
  characteristic_deriv : ∀ w : Boltzmann.PhasePoint d, ∀ s ∈ Set.uIcc (0 : ℝ) T,
    HasDerivAt (fun r : ℝ ↦ (f r (freeTransport r w)).toReal)
      (collisionOperator (f s) (freeTransport s w).1 (freeTransport s w).2
        (collision_finite s (freeTransport s w))) s

namespace PaperBoltzmannSolution

variable {T : ℝ} {initial : NonnegativePhaseDensity d}
  {f : TimeDependentDensity d}

/-- Along a characteristic the density transports as the Duhamel identity
requires: the base point at time `s` for a target `z` at time `t` is
`freeTransport (s - t) z`. -/
theorem characteristic_base (t s : ℝ) (z : Boltzmann.PhasePoint d) :
    freeTransport s (freeTransport (-t) z) = freeTransport (s - t) z := by
  rw [← freeTransport_add]
  ring_nf

end PaperBoltzmannSolution

/-- A paper solution is a mild solution, given interval integrability of the
Duhamel integrand.

This is the fundamental theorem of calculus along characteristics, and it is the
only relation between the two predicates that this development proves.  The
converse is not proved: a mild solution need not be differentiable. -/
theorem MildBoltzmannSolution.of_paper {T : ℝ}
    {initial : NonnegativePhaseDensity d} {f : TimeDependentDensity d}
    (solution : PaperBoltzmannSolution T initial f)
    (integrable : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z : Boltzmann.PhasePoint d,
      IntervalIntegrable
        (mildDuhamelIntegrand f solution.collision_finite t z) volume 0 t) :
    MildBoltzmannSolution T initial f where
  collision_finite := solution.collision_finite
  initial_eq := solution.initial_eq
  integrand_intervalIntegrable := integrable
  duhamel := by
    intro t ht z
    have deriv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt
          (fun r : ℝ ↦ (f r (freeTransport (r - t) z)).toReal)
          (mildDuhamelIntegrand f solution.collision_finite t z s) s := by
      intro s hs
      have hsT : s ∈ Set.uIcc (0 : ℝ) T := by
        rw [Set.uIcc_of_le ht.1] at hs
        rw [Set.uIcc_of_le (ht.1.trans ht.2)]
        exact ⟨hs.1, hs.2.trans ht.2⟩
      have base :=
        solution.characteristic_deriv (freeTransport (-t) z) s hsT
      simpa [PaperBoltzmannSolution.characteristic_base,
        mildDuhamelIntegrand, neg_sub] using base
    have ftc :=
      integral_eq_sub_of_hasDerivAt deriv (integrable t ht z)
    have start : (f 0 (freeTransport (0 - t) z)).toReal =
        (transportDensity t initial z).toReal := by
      rw [solution.initial_eq]
      simp [transportDensity, zero_sub]
    have finish : (f t (freeTransport (t - t) z)).toReal = (f t z).toReal := by
      simp
    rw [finish, start] at ftc
    linarith [ftc]

end

end Boltzmann.Kinetic
