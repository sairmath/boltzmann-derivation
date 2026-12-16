module

public import Boltzmann.HardSphere.OriginalFlow

/-!
# Integrating the actual pointwise free-flight law on one open interval

Locked source: arXiv:2408.07818v3, equation (1.3), Definitions 1.1
and 3.15, printed pages 3--4 and 29--30. The proof extracts the local
analytic core of `OriginalFreeFlightTrajectory.intervalFreeFlight`.

An arbitrary raw trajectory need satisfy the ORIGINAL pointwise equation
only at the times in the displayed open interval. Every corresponding
real time is positive, so its within-derivative on `Ici 0` is an ordinary
derivative. Zero velocity derivative makes velocity constant, and the
position derivative then integrates to the affine path with that SAME
velocity. Returning to nonnegative time gives literal ParticleFreeFlightOn.

No collision predicate, diameter, admissibility, trajectory certificate,
global future equation, or assumed affine reader is used. The endpoints
are excluded; their continuity and any cutoff derivative remain separate
obligations. The positive-length premise marks the intended interval but
is not needed by the analytic core, which also covers an empty interval.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open scoped NNReal

noncomputable section

/-- Pointwise equation (1.3) on the actual open interval gives exact free
flight there, with the constant velocity equal to the position slope. -/
theorem particleFreeFlightOn_of_pointwiseFreeFlightOn_Ioo
    {d N : ℕ} {gamma : RawTrajectory d N} (particle : Fin N)
    {a b : ℝ≥0} (_ordered : a < b)
    (pointwise : ∀ time ∈ Set.Ioo a b, OriginalFreeFlightAt gamma particle time) :
    ParticleFreeFlightOn gamma particle (Set.Ioo a b) := by
  let s : Set ℝ := Set.Ioo (a : ℝ) (b : ℝ)
  let phase : ℝ → Boltzmann.PhasePoint d :=
    originalParticleRealTimePath gamma particle
  let position : ℝ → Boltzmann.Position d := fun x => (phase x).1
  let velocity : ℝ → Boltzmann.Velocity d := fun x => (phase x).2
  have phaseDerivative : ∀ x ∈ s, HasDerivAt phase (velocity x, 0) x := by
    intro x hx
    have positive : 0 < x :=
      lt_of_le_of_lt (show (0 : ℝ) ≤ (a : ℝ) from a.2) hx.1
    have coeTime : (x.toNNReal : ℝ) = x := Real.coe_toNNReal x positive.le
    have inside : x.toNNReal ∈ Set.Ioo a b := by
      constructor
      · exact NNReal.coe_lt_coe.mp (by simpa [coeTime] using hx.1)
      · exact NNReal.coe_lt_coe.mp (by simpa [coeTime] using hx.2)
    have within := pointwise x.toNNReal inside
    have ordinary : HasDerivAt (originalParticleRealTimePath gamma particle)
        (Boltzmann.velocity (gamma x.toNNReal particle), 0)
        (x.toNNReal : ℝ) :=
      within.hasDerivAt (Ici_mem_nhds (by simpa [coeTime] using positive))
    simpa [phase, velocity, originalParticleRealTimePath, coeTime,
      Boltzmann.velocity] using ordinary
  have velocityDerivative : ∀ x ∈ s, HasDerivAt velocity 0 x := by
    intro x hx
    simpa [velocity, phase] using (phaseDerivative x hx).hasFDerivAt.snd.hasDerivAt
  have velocityDifferentiable : DifferentiableOn ℝ velocity s := by
    intro x hx
    exact (velocityDerivative x hx).differentiableAt.differentiableWithinAt
  have velocityDerivativeZero : s.EqOn (deriv velocity) 0 := by
    intro x hx
    simpa using (velocityDerivative x hx).deriv
  obtain ⟨v, velocityConstant⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    isPreconnected_Ioo velocityDifferentiable velocityDerivativeZero
  have positionDerivative : ∀ x ∈ s, HasDerivAt position v x := by
    intro x hx
    have first : HasDerivAt position (velocity x) x := by
      simpa [position, phase] using (phaseDerivative x hx).hasFDerivAt.fst.hasDerivAt
    simpa [velocityConstant x hx] using first
  have positionDifferentiable : DifferentiableOn ℝ position s := by
    intro x hx
    exact (positionDerivative x hx).differentiableAt.differentiableWithinAt
  let linear : ℝ → Boltzmann.Position d := fun x => x • v
  have linearDerivative (x : ℝ) : HasDerivAt linear v x := by
    simpa [linear] using (hasDerivAt_id x).smul_const v
  have linearDifferentiable : DifferentiableOn ℝ linear s := by
    intro x _hx
    exact (linearDerivative x).differentiableAt.differentiableWithinAt
  have derivativeEq : s.EqOn (deriv position) (deriv linear) := by
    intro x hx
    rw [(positionDerivative x hx).deriv, (linearDerivative x).deriv]
  obtain ⟨initialPosition, positionAffine⟩ := isOpen_Ioo.exists_eq_add_of_deriv_eq
    isPreconnected_Ioo positionDifferentiable linearDifferentiable derivativeEq
  refine ⟨initialPosition, v, ?_, ?_⟩
  · intro time inside
    have realInside : (time : ℝ) ∈ s :=
      ⟨by exact_mod_cast inside.1, by exact_mod_cast inside.2⟩
    have value := positionAffine realInside
    simpa [position, phase, linear, originalParticleRealTimePath, add_comm,
      trajectoryPosition, Boltzmann.position] using value
  · intro time inside
    have realInside : (time : ℝ) ∈ s :=
      ⟨by exact_mod_cast inside.1, by exact_mod_cast inside.2⟩
    simpa [velocity, phase, originalParticleRealTimePath, trajectoryVelocity,
      Boltzmann.velocity] using velocityConstant (time : ℝ) realInside

end

end Boltzmann.HardSphere
