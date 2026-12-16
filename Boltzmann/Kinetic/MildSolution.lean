module

public import Boltzmann.Kinetic.BolNorm

/-!
# The mild (Duhamel) form of the Boltzmann equation

The plan records that the source does not choose among classical, strong, mild
and weak solution notions in Theorem 1, and that the proof implementation uses a
mild/Duhamel predicate because Sections 14 and the appendix expand in Duhamel
form.  This file supplies that predicate and nothing else: it is *a* solution
notion, not the paper-facing one, and no correspondence between them is claimed
here.

The identity is

```text
f(t) = S(t) f_0 + integral over s in [0,t] of S(t-s) Q(f(s)) ds
```

with `S(t)` the action of free transport on densities and `Q` the collision
operator of equation (1.13).

Two things force the shape of the predicate.

First, `S(t)` acts on a density by composing with the *inverse* flow, so
`(S(t) g) z = g (freeTransport (-t) z)`.  Transporting a density forward means
reading it at the point that flows to `z`.

Second, the collision operator in this library is real valued and takes a
finiteness certificate as an argument, because it is a difference of two
extended-nonnegative integrals.  The identity therefore cannot be stated without
that certificate at every time and point, and it cannot be stated in the
extended-nonnegative values either.  Both facts are visible in the fields below:
finiteness of the collision integrals is a field, interval integrability of the
Duhamel integrand is a field, and the identity itself is stated on real values.
None of the three is hidden inside a proof.

Nothing about existence, uniqueness, nonnegativity propagation, or mass
conservation is asserted.
-/

@[expose] public section

namespace Boltzmann.Kinetic

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- A time-dependent nonnegative phase density. -/
abbrev TimeDependentDensity (d : ℕ) := ℝ → NonnegativePhaseDensity d

/-- Free transport acting on a density: the transported density reads the
original at the point that flows to the given one. -/
def transportDensity (t : ℝ) (g : NonnegativePhaseDensity d) :
    NonnegativePhaseDensity d :=
  fun z ↦ g (freeTransport (-t) z)

@[simp]
theorem transportDensity_zero (g : NonnegativePhaseDensity d) :
    transportDensity 0 g = g := by
  funext z
  simp [transportDensity]

@[simp]
theorem transportDensity_apply (t : ℝ) (g : NonnegativePhaseDensity d)
    (z : Boltzmann.PhasePoint d) :
    transportDensity t g z = g (freeTransport (-t) z) := rfl

/-- The Duhamel integrand at time `s`, for the identity evaluated at time `t`
and phase point `z`: the collision operator of the solution at time `s`, read at
the point that flows to `z` over the remaining time. -/
def mildDuhamelIntegrand (f : TimeDependentDensity d)
    (finite : ∀ s : ℝ, ∀ w : Boltzmann.PhasePoint d,
      CollisionIntegralsFinite (f s) w.1 w.2)
    (t : ℝ) (z : Boltzmann.PhasePoint d) (s : ℝ) : ℝ :=
  collisionOperator (f s)
    (freeTransport (-(t - s)) z).1 (freeTransport (-(t - s)) z).2
    (finite s (freeTransport (-(t - s)) z))

/-- A mild solution of the Boltzmann equation on `[0, T]` with initial datum
`initial`.

Every analytic obligation is a field: the collision integrals are finite at
every time and point, the Duhamel integrand is interval integrable, and the
identity holds on real values. -/
structure MildBoltzmannSolution (T : ℝ) (initial : NonnegativePhaseDensity d)
    (f : TimeDependentDensity d) : Prop where
  /-- The collision integrals are finite wherever the operator is formed. -/
  collision_finite : ∀ s : ℝ, ∀ w : Boltzmann.PhasePoint d,
    CollisionIntegralsFinite (f s) w.1 w.2
  /-- The solution starts at the initial datum. -/
  initial_eq : f 0 = initial
  /-- The Duhamel integrand is interval integrable over the elapsed time. -/
  integrand_intervalIntegrable : ∀ t ∈ Set.Icc (0 : ℝ) T,
    ∀ z : Boltzmann.PhasePoint d,
      IntervalIntegrable
        (mildDuhamelIntegrand f collision_finite t z) volume 0 t
  /-- The Duhamel identity, on real values. -/
  duhamel : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z : Boltzmann.PhasePoint d,
    (f t z).toReal =
      (transportDensity t initial z).toReal +
        ∫ s in (0 : ℝ)..t, mildDuhamelIntegrand f collision_finite t z s

namespace MildBoltzmannSolution

variable {T : ℝ} {initial : NonnegativePhaseDensity d} {f : TimeDependentDensity d}

/-- At time zero the Duhamel identity reduces to the initial condition, which
the predicate already carries as a separate field. -/
theorem duhamel_zero (solution : MildBoltzmannSolution T initial f)
    (hT : 0 ≤ T) (z : Boltzmann.PhasePoint d) :
    (f 0 z).toReal = (initial z).toReal := by
  have identity := solution.duhamel 0 (Set.left_mem_Icc.2 hT) z
  simpa using identity

end MildBoltzmannSolution

end

end Boltzmann.Kinetic
