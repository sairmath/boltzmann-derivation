module

public import Boltzmann.HardSphere.AlexanderIncomingFreeContinuation

/-!
# Exact pointwise free-flight equation for the incoming continuation

The germ transport includes the within-`Ici 0` derivative at time zero.
The free tail is differentiated as the literal Euclidean shear; its
derivative is not inferred merely from absence of velocity discontinuities.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set Boltzmann.Kinetic
open scoped NNReal Topology

/-- Full phase-germ equality transports the exact equation `(x,v)'=(v,0)`,
including the relative nonnegative-time derivative at zero. -/
theorem OriginalFreeFlightAt.alexander_congr_of_eventuallyEq
    {d N : ℕ} {γ δ : RawTrajectory d N} {t : ℝ≥0} {i : Fin N}
    (flight : OriginalFreeFlightAt γ i t) (same : δ =ᶠ[𝓝 t] γ) :
    OriginalFreeFlightAt δ i t := by
  have clock : Tendsto Real.toNNReal (𝓝 (t : ℝ)) (𝓝 t) := by
    simpa only [Real.toNNReal_coe] using continuous_real_toNNReal.tendsto (t : ℝ)
  have lifted : originalParticleRealTimePath δ i =ᶠ[𝓝[Ici (0 : ℝ)] (t : ℝ)]
      originalParticleRealTimePath γ i := by
    filter_upwards [(clock.eventually same).filter_mono nhdsWithin_le_nhds] with s hs
    exact congrFun hs i
  have value : δ t = γ t := same.eq_of_nhds
  have derivative := flight.congr_of_eventuallyEq lifted
    (lifted.eq_of_nhdsWithin t.property)
  simpa only [OriginalFreeFlightAt, value] using derivative

/-- The shifted full free shear obeys the literal pointwise equation at
every nonnegative time. No separation or collision-free certificate is used. -/
theorem alexander_shiftedFreeTransport_pointwise
    {d N : ℕ} (Z : Boltzmann.Configuration d N) (U t : ℝ≥0) (i : Fin N) :
    OriginalFreeFlightAt
      (fun s => configurationFreeTransport ((s : ℝ) - (U : ℝ)) Z) i t := by
  have position : HasDerivAt
      (fun s : ℝ => (Z i).1 + (s - (U : ℝ)) • (Z i).2) (Z i).2 (t : ℝ) := by
    simpa only [one_smul, id_eq] using
      (((hasDerivAt_id (t : ℝ)).sub_const (U : ℝ)).smul_const (Z i).2).const_add (Z i).1
  have phase := position.prodMk (hasDerivAt_const (t : ℝ) (Z i).2)
  apply phase.hasDerivWithinAt.congr_of_mem _ t.property
  intro s hs
  simp only [originalParticleRealTimePath, configurationFreeTransport, freeTransport,
    Real.coe_toNNReal s hs]

/-- The continued trajectory has the exact free-flight derivative after
the cut, including the incoming terminal time strictly after that cut. -/
theorem alexanderIncomingFreeContinuation_pointwise
    {d N : ℕ} (γ : RawTrajectory d N) {U t : ℝ≥0} (after : U < t) (i : Fin N) :
    OriginalFreeFlightAt (alexanderIncomingFreeContinuation γ U) i t :=
  (alexander_shiftedFreeTransport_pointwise (γ U) U t i).alexander_congr_of_eventuallyEq
    (alexanderIncomingFreeContinuation_eventuallyEq_free γ after)

end Boltzmann.HardSphere
