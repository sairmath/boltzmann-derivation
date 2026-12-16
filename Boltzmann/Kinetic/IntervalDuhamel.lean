module

public import Boltzmann.Kinetic.IntervalClassicalSolution

/-!
# Interval-local Duhamel formula from the characteristic differential equation

Source: the complete locked-paper Definition 1.4 / Theorem 1 context on
pages 5--7 and Proposition A.1 with its proof on pages 188--189. Equation
(A.6) follows by integrating the derivative along free-transport
characteristics. The collision operator and its normalization are unchanged.

Only collision finiteness on `[0,T]` is required. The real collision term is
extended by zero outside that interval solely to supply an ambient integrand
to interval integration; the on-interval identification is proved explicitly.
No collision operator is formed from unavailable finiteness evidence outside
the interval. No density value or derivative outside the interval enters the
result.

The forward theorem uses closed-interval continuity derived from the existing
within-interval derivative, interior differentiability, and an explicit
interval-integrability hypothesis. The converse is restricted to collision
terms continuous along characteristics on the same interval. Neither direction
identifies these interfaces with arbitrary weak solutions or resolves the
paper's unspecified solution-class convention.

Both interfaces here are the bare real-representative cores. A finite-valued
density interpretation additionally uses the existing finite/measurable
wrapper; it is not inferred from `toReal`. The explicit formula retains
`gain.toReal - loss.toReal`; expanding this into a signed real velocity/sphere
integral still requires its measurable finite-integral representation bridge.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory intervalIntegral
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- Collision finiteness restricted to the literal solution time interval. -/
abbrev IntervalCollisionIntegralsFinite (T : ℝ) (f : TimeDependentDensity d) : Prop :=
  ∀ s ∈ paperSolutionTimeInterval T, ∀ z : Boltzmann.PhasePoint d,
    CollisionIntegralsFinite (f s) z.1 z.2

/-- Exact collision operator on `[0,T]`, extended by zero outside only for
ambient interval-integration syntax. The extension asserts no outside dynamics. -/
def intervalCollisionOperator (T : ℝ) (f : TimeDependentDensity d)
    (finite : IntervalCollisionIntegralsFinite T f)
    (s : ℝ) (z : Boltzmann.PhasePoint d) : ℝ := by
  classical
  exact if hs : s ∈ paperSolutionTimeInterval T then
    collisionOperator (f s) z.1 z.2 (finite s hs z)
  else 0

/-- The integration extension is exactly the existing collision operator
at every permitted time, including the two endpoints. -/
theorem intervalCollisionOperator_of_mem (T : ℝ) (f : TimeDependentDensity d)
    (finite : IntervalCollisionIntegralsFinite T f)
    (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T) (z : Boltzmann.PhasePoint d) :
    intervalCollisionOperator T f finite s z =
      collisionOperator (f s) z.1 z.2 (finite s hs z) := by
  simp only [intervalCollisionOperator, dite_eq_left hs]

/-- Outside the solution interval only the chosen integration extension is
zero; no vanishing of a physical collision operator is asserted there. -/
theorem intervalCollisionOperator_of_not_mem (T : ℝ) (f : TimeDependentDensity d)
    (finite : IntervalCollisionIntegralsFinite T f)
    (s : ℝ) (hs : s ∉ paperSolutionTimeInterval T) (z : Boltzmann.PhasePoint d) :
    intervalCollisionOperator T f finite s z = 0 := by
  simp only [intervalCollisionOperator, dite_eq_right hs]

/-- The collision term evaluated along the characteristic with base point `w`. -/
def intervalCharacteristicCollision (T : ℝ) (f : TimeDependentDensity d)
    (finite : IntervalCollisionIntegralsFinite T f)
    (w : Boltzmann.PhasePoint d) (s : ℝ) : ℝ :=
  intervalCollisionOperator T f finite s (freeTransport s w)

/-- The collision term at time `s`, transported to a target `(t,z)`, using
the literal backward characteristic `x - (t-s)v` in equation (A.6). -/
def intervalDuhamelIntegrand (T : ℝ) (f : TimeDependentDensity d)
    (finite : IntervalCollisionIntegralsFinite T f)
    (t : ℝ) (z : Boltzmann.PhasePoint d) (s : ℝ) : ℝ :=
  intervalCollisionOperator T f finite s (freeTransport (s - t) z)

/-- Exact characteristic reparameterization of the Duhamel integrand. -/
theorem intervalDuhamelIntegrand_eq_characteristic (T : ℝ)
    (f : TimeDependentDensity d) (finite : IntervalCollisionIntegralsFinite T f)
    (t : ℝ) (z : Boltzmann.PhasePoint d) :
    intervalDuhamelIntegrand T f finite t z =
      intervalCharacteristicCollision T f finite (freeTransport (-t) z) := by
  funext s
  simp only [intervalDuhamelIntegrand, intervalCharacteristicCollision,
    PaperBoltzmannSolution.characteristic_base]

/-- Following a fixed characteristic removes the target-time shift in the
integrand, as an equality of functions, not merely an integral identity. -/
theorem intervalDuhamelIntegrand_on_characteristic (T : ℝ)
    (f : TimeDependentDensity d) (finite : IntervalCollisionIntegralsFinite T f)
    (t : ℝ) (w : Boltzmann.PhasePoint d) :
    intervalDuhamelIntegrand T f finite t (freeTransport t w) =
      intervalCharacteristicCollision T f finite w := by
  rw [intervalDuhamelIntegrand_eq_characteristic]
  simp only [← freeTransport_add, neg_add_cancel, freeTransport_zero]

/-- On the integration interval, the integrand is literally gain minus loss
at `x-(t-s)v`. These are the existing full-sphere and velocity integrals;
neither their kernel nor their normalization is changed. -/
theorem intervalDuhamelIntegrand_of_mem_eq_gain_sub_loss
    (T : ℝ) (f : TimeDependentDensity d) (finite : IntervalCollisionIntegralsFinite T f)
    (t : ℝ) (z : Boltzmann.PhasePoint d)
    (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T) :
    intervalDuhamelIntegrand T f finite t z s =
      (collisionGain (f s) (z.1 - (t - s) • z.2) z.2).toReal -
        (collisionLoss (f s) (z.1 - (t - s) • z.2) z.2).toReal := by
  rw [intervalDuhamelIntegrand, intervalCollisionOperator_of_mem T f finite s hs,
    collisionOperator]
  have time_eq : s - t = -(t - s) := by ring
  simp only [freeTransport, time_eq, neg_smul, sub_eq_add_neg]

/-- The interval-local mild interface. Its convergence field covers only
the elapsed interval `[0,t]`; collision finiteness covers only `[0,T]`. -/
structure IntervalMildBoltzmannSolution (T : ℝ)
    (initial : NonnegativePhaseDensity d) (f : TimeDependentDensity d) : Prop where
  collision_finite : IntervalCollisionIntegralsFinite T f
  initial_eq : f 0 = initial
  integrand_intervalIntegrable : ∀ t ∈ paperSolutionTimeInterval T,
    ∀ z : Boltzmann.PhasePoint d,
      IntervalIntegrable (intervalDuhamelIntegrand T f collision_finite t z) volume 0 t
  duhamel : ∀ t ∈ paperSolutionTimeInterval T, ∀ z : Boltzmann.PhasePoint d,
    (f t z).toReal = (transportDensity t initial z).toReal +
      ∫ s in (0 : ℝ)..t, intervalDuhamelIntegrand T f collision_finite t z s

/-- Equation (A.6), proved by the fundamental theorem of calculus. Only
interior ordinary derivatives are used; endpoint continuity follows from the
within-interval derivatives already present in the classical interface. -/
theorem IntervalClassicalBoltzmannSolution.duhamel_of_intervalIntegrable
    {T : ℝ} {initial : NonnegativePhaseDensity d} {f : TimeDependentDensity d}
    (solution : IntervalClassicalBoltzmannSolution T initial f)
    (t : ℝ) (ht : t ∈ paperSolutionTimeInterval T) (z : Boltzmann.PhasePoint d)
    (integrable : IntervalIntegrable
      (intervalDuhamelIntegrand T f solution.collision_finite t z) volume 0 t) :
    (f t z).toReal = (transportDensity t initial z).toReal +
      ∫ s in (0 : ℝ)..t,
        intervalDuhamelIntegrand T f solution.collision_finite t z s := by
  let w := freeTransport (-t) z
  have continuous : ContinuousOn
      (fun s : ℝ ↦ (f s (freeTransport s w)).toReal) (Set.Icc 0 t) :=
    (solution.characteristic_continuousOn w).mono
      (fun _ hs ↦ ⟨hs.1, hs.2.trans ht.2⟩)
  have derivative : ∀ s ∈ Set.Ioo 0 t,
      HasDerivAt (fun r : ℝ ↦ (f r (freeTransport r w)).toReal)
        (intervalDuhamelIntegrand T f solution.collision_finite t z s) s := by
    intro s hs
    have hsT : s ∈ paperSolutionTimeInterval T :=
      ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have base := solution.characteristic_derivAt_interior w s
      ⟨hs.1, hs.2.trans_le ht.2⟩
    simpa only [intervalDuhamelIntegrand_eq_characteristic,
      intervalCharacteristicCollision, intervalCollisionOperator_of_mem T f
        solution.collision_finite s hsT, w] using base
  have fundamental := integral_eq_sub_of_hasDerivAt_of_le ht.1
    continuous derivative integrable
  have finish : freeTransport t w = z := by
    simp only [w, ← freeTransport_add, add_neg_cancel, freeTransport_zero]
  have start : (f 0 (freeTransport 0 w)).toReal =
      (transportDensity t initial z).toReal := by
    simp only [freeTransport_zero, solution.initial_eq, transportDensity, w]
  rw [finish, start] at fundamental
  linarith

/-- Equation (A.6) in its explicit backward-position coordinates, with the
same finite gain-minus-loss collision integral as equation (1.13). Removing
the integration extension uses pointwise equality throughout `[0,t]`. -/
theorem IntervalClassicalBoltzmannSolution.duhamel_gain_sub_loss
    {T : ℝ} {initial : NonnegativePhaseDensity d} {f : TimeDependentDensity d}
    (solution : IntervalClassicalBoltzmannSolution T initial f)
    (t : ℝ) (ht : t ∈ paperSolutionTimeInterval T) (z : Boltzmann.PhasePoint d)
    (integrable : IntervalIntegrable
      (intervalDuhamelIntegrand T f solution.collision_finite t z) volume 0 t) :
    (f t z).toReal = (initial (z.1 - t • z.2, z.2)).toReal +
      ∫ s in (0 : ℝ)..t,
        ((collisionGain (f s) (z.1 - (t - s) • z.2) z.2).toReal -
          (collisionLoss (f s) (z.1 - (t - s) • z.2) z.2).toReal) := by
  have identity := solution.duhamel_of_intervalIntegrable t ht z integrable
  have integral_eq :
      (∫ s in (0 : ℝ)..t,
        intervalDuhamelIntegrand T f solution.collision_finite t z s) =
      ∫ s in (0 : ℝ)..t,
        ((collisionGain (f s) (z.1 - (t - s) • z.2) z.2).toReal -
          (collisionLoss (f s) (z.1 - (t - s) • z.2) z.2).toReal) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht.1] at hs
    exact intervalDuhamelIntegrand_of_mem_eq_gain_sub_loss T f
      solution.collision_finite t z s ⟨hs.1, hs.2.trans ht.2⟩
  rw [integral_eq] at identity
  simpa only [transportDensity, freeTransport, neg_smul, sub_eq_add_neg] using identity

/-- The actual FTC consequence packages into the interval-local mild
interface without imposing collision finiteness at other real times. -/
theorem IntervalMildBoltzmannSolution.of_intervalClassical
    {T : ℝ} {initial : NonnegativePhaseDensity d} {f : TimeDependentDensity d}
    (solution : IntervalClassicalBoltzmannSolution T initial f)
    (integrable : ∀ t ∈ paperSolutionTimeInterval T, ∀ z : Boltzmann.PhasePoint d,
      IntervalIntegrable (intervalDuhamelIntegrand T f solution.collision_finite t z)
        volume 0 t) :
    IntervalMildBoltzmannSolution T initial f where
  collision_finite := solution.collision_finite
  initial_eq := solution.initial_eq
  integrand_intervalIntegrable := integrable
  duhamel t ht z := solution.duhamel_of_intervalIntegrable t ht z (integrable t ht z)

/-- Continuity of the collision term along every characteristic supplies
exactly the interval integrability required for the forward Duhamel theorem. -/
theorem intervalDuhamelIntegrand_intervalIntegrable_of_characteristicContinuous
    (T : ℝ) (f : TimeDependentDensity d) (finite : IntervalCollisionIntegralsFinite T f)
    (continuous : ∀ w : Boltzmann.PhasePoint d,
      ContinuousOn (intervalCharacteristicCollision T f finite w)
        (paperSolutionTimeInterval T))
    (t : ℝ) (ht : t ∈ paperSolutionTimeInterval T) (z : Boltzmann.PhasePoint d) :
    IntervalIntegrable (intervalDuhamelIntegrand T f finite t z) volume 0 t := by
  rw [intervalDuhamelIntegrand_eq_characteristic]
  exact ((continuous (freeTransport (-t) z)).mono
    (fun _ hs ↦ ⟨hs.1, hs.2.trans ht.2⟩)).intervalIntegrable_of_Icc ht.1

/-- The mild identity evaluated along a fixed characteristic has the exact
fixed-base form needed to differentiate its upper integration endpoint. -/
theorem IntervalMildBoltzmannSolution.characteristic_duhamel
    {T : ℝ} {initial : NonnegativePhaseDensity d} {f : TimeDependentDensity d}
    (solution : IntervalMildBoltzmannSolution T initial f)
    (t : ℝ) (ht : t ∈ paperSolutionTimeInterval T) (w : Boltzmann.PhasePoint d) :
    (f t (freeTransport t w)).toReal = (initial w).toReal +
      ∫ s in (0 : ℝ)..t,
        intervalCharacteristicCollision T f solution.collision_finite w s := by
  have identity := solution.duhamel t ht (freeTransport t w)
  rw [intervalDuhamelIntegrand_on_characteristic] at identity
  simpa only [transportDensity, ← freeTransport_add, neg_add_cancel,
    freeTransport_zero] using identity

/-- A continuous collision term along characteristics turns the mild
identity back into the within-interval differential equation. FTC is applied
within `[0,T]`, including its one-sided endpoints; outside continuity is not used. -/
theorem IntervalMildBoltzmannSolution.to_intervalClassical_of_characteristicContinuous
    {T : ℝ} {initial : NonnegativePhaseDensity d} {f : TimeDependentDensity d}
    (solution : IntervalMildBoltzmannSolution T initial f)
    (continuous : ∀ w : Boltzmann.PhasePoint d,
      ContinuousOn (intervalCharacteristicCollision T f solution.collision_finite w)
        (paperSolutionTimeInterval T)) :
    IntervalClassicalBoltzmannSolution T initial f where
  collision_finite := solution.collision_finite
  initial_eq := solution.initial_eq
  characteristic_deriv w s hs := by
    haveI : Fact (s ∈ Set.Icc (0 : ℝ) T) := ⟨hs⟩
    have integrable := solution.integrand_intervalIntegrable s hs (freeTransport s w)
    rw [intervalDuhamelIntegrand_on_characteristic] at integrable
    have curveContinuous : ContinuousOn
        (intervalCharacteristicCollision T f solution.collision_finite w)
        (Set.Icc 0 T) := continuous w
    have fundamental : HasDerivWithinAt
        (fun t : ℝ ↦ ∫ r in (0 : ℝ)..t,
          intervalCharacteristicCollision T f solution.collision_finite w r)
        (intervalCharacteristicCollision T f solution.collision_finite w s)
        (Set.Icc 0 T) s :=
      integral_hasDerivWithinAt_right integrable
        (curveContinuous.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s)
        (curveContinuous s hs)
    have derivative := (fundamental.const_add (initial w).toReal).congr_of_mem
      (f₁ := fun t : ℝ ↦ (f t (freeTransport t w)).toReal)
      (fun t ht ↦ solution.characteristic_duhamel t ht w) hs
    simpa only [paperSolutionTimeInterval, intervalCharacteristicCollision,
      intervalCollisionOperator_of_mem T f solution.collision_finite s hs] using derivative

/-- The interval classical and mild interfaces are equivalent under the
explicit additional continuity of the collision term along characteristics.
This is not an equivalence with an unspecified weak solution notion. -/
theorem intervalClassical_iff_intervalMild_of_characteristicContinuous
    (T : ℝ) (initial : NonnegativePhaseDensity d) (f : TimeDependentDensity d)
    (finite : IntervalCollisionIntegralsFinite T f)
    (continuous : ∀ w : Boltzmann.PhasePoint d,
      ContinuousOn (intervalCharacteristicCollision T f finite w)
        (paperSolutionTimeInterval T)) :
    IntervalClassicalBoltzmannSolution T initial f ↔
      IntervalMildBoltzmannSolution T initial f := by
  constructor
  · intro solution
    exact IntervalMildBoltzmannSolution.of_intervalClassical solution
      (fun t ht z ↦
        intervalDuhamelIntegrand_intervalIntegrable_of_characteristicContinuous
          T f finite continuous t ht z)
  · intro solution
    exact solution.to_intervalClassical_of_characteristicContinuous continuous

end

end Boltzmann.Kinetic
