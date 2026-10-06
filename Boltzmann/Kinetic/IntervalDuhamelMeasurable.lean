module

public import Boltzmann.Kinetic.IntervalDuhamel
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Unconditional time measurability of the interval Duhamel integrand

Source: locked paper 2408.07818v3, Definition 1.4 / Theorem 1, pages 5--7,
and the complete Proposition A.1 proof, pages 188--189, especially (A.6).

The existing characteristic differential equation determines the collision
integrand on `(0,T)` as the derivative of the actual real characteristic
curve. Derivatives are measurable. The interval integration extension is
zero outside `[0,T]`, and the two endpoint values are measurable point
modifications. This proves measurability on all real times, without imposing
any outside-time dynamics or any additional regularity hypothesis.

No Maxwellian bound, density-slice measurability, time integrability,
nonnegative terminal time, or admissibility of the target time is required.
Only measurability is concluded: finiteness of the time integral remains a
separate analytical obligation. In particular no phase-space almost-everywhere
bound is promoted to a bound along every characteristic.
-/

@[expose] public section

namespace Boltzmann.Kinetic

open MeasureTheory

noncomputable section

set_option autoImplicit false
set_option warningAsError true

/-- The actual zero-extended Duhamel integrand is measurable in time on the
whole real line. On the open solution interval it is a genuine derivative;
outside the closed interval it is zero; at most two endpoint values remain.
The statement also covers the empty and singleton solution intervals. -/
theorem IntervalClassicalBoltzmannSolution.measurable_intervalDuhamelIntegrand
    {d : ℕ} {T : ℝ} {initial : NonnegativePhaseDensity d} {f : TimeDependentDensity d}
    (solution : IntervalClassicalBoltzmannSolution T initial f)
    (t : ℝ) (z : Boltzmann.PhasePoint d) :
    Measurable (intervalDuhamelIntegrand T f solution.collision_finite t z) := by
  classical
  let w := freeTransport (-t) z
  let curve : ℝ → ℝ := fun r ↦ (f r (freeTransport r w)).toReal
  let integrand := intervalDuhamelIntegrand T f solution.collision_finite t z
  have interior : ∀ s ∈ Set.Ioo (0 : ℝ) T, integrand s = deriv curve s := by
    intro s hs
    have hsT : s ∈ paperSolutionTimeInterval T := ⟨hs.1.le, hs.2.le⟩
    have derivative : HasDerivAt curve (integrand s) s := by
      simpa only [curve, integrand, intervalDuhamelIntegrand_eq_characteristic,
        intervalCharacteristicCollision,
        intervalCollisionOperator_of_mem T f solution.collision_finite s hsT, w]
        using solution.characteristic_derivAt_interior w s hs
    exact derivative.deriv.symm
  have exterior : ∀ s ∉ Set.Icc (0 : ℝ) T, integrand s = 0 := by
    intro s hs
    exact intervalCollisionOperator_of_not_mem T f solution.collision_finite
      s hs (freeTransport (s - t) z)
  let representative : ℝ → ℝ := fun s ↦
    if s = 0 then integrand 0 else
      if s = T then integrand T else
        if s ∈ Set.Ioo (0 : ℝ) T then deriv curve s else 0
  have measurable : Measurable representative := by
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      (Measurable.ite (measurableSet_singleton T) measurable_const
        (Measurable.ite measurableSet_Ioo (measurable_deriv curve) measurable_const))
  have identification : integrand = representative := by
    funext s
    by_cases hzero : s = 0
    · simp only [representative, hzero, ite_eq_left]
    by_cases hterminal : s = T
    · subst s
      simp only [representative, ite_eq_right hzero, ite_eq_left]
    by_cases hopen : s ∈ Set.Ioo (0 : ℝ) T
    · simpa only [representative, ite_eq_right hzero, ite_eq_right hterminal, ite_eq_left hopen]
        using interior s hopen
    · have hclosed : s ∉ Set.Icc (0 : ℝ) T := by
        intro hs
        exact hopen ⟨lt_of_le_of_ne hs.1 (Ne.symm hzero), lt_of_le_of_ne hs.2 hterminal⟩
      simpa only [representative, ite_eq_right hzero, ite_eq_right hterminal, ite_eq_right hopen]
        using exterior s hclosed
  rw [show intervalDuhamelIntegrand T f solution.collision_finite t z = representative
    from identification]
  exact measurable

/-- For the actual Duhamel integrand, only finiteness of the norm integral
remains in the interval-integrability premise: its measurable-representative
requirement is already a theorem. The exact unordered half-open interval of
`IntervalIntegrable` is retained, without a sign assumption on the target time. -/
theorem IntervalClassicalBoltzmannSolution.intervalIntegrable_duhamel_iff_hasFiniteIntegral
    {d : ℕ} {T : ℝ} {initial : NonnegativePhaseDensity d} {f : TimeDependentDensity d}
    (solution : IntervalClassicalBoltzmannSolution T initial f)
    (t : ℝ) (z : Boltzmann.PhasePoint d) :
    IntervalIntegrable (intervalDuhamelIntegrand T f solution.collision_finite t z)
        volume 0 t ↔
      HasFiniteIntegral (intervalDuhamelIntegrand T f solution.collision_finite t z)
        (volume.restrict (Set.uIoc 0 t)) := by
  rw [intervalIntegrable_iff]
  exact and_iff_right (solution.measurable_intervalDuhamelIntegrand t z).aestronglyMeasurable

end

end Boltzmann.Kinetic
