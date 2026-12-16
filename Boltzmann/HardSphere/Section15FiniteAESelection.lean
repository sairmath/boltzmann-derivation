module

public import Boltzmann.HardSphere.ModifiedDynamicsAERealization
public import Boltzmann.HardSphere.RegularTrajectory

/-!
# Selecting a finite certified AE history with its OWN finiteness witness

Source: Remark 3.16, Proposition 4.5(1) and Appendix A of
arXiv:2408.07818v3. The independent dynamical input is precisely AE
existence of a certificate with finite collisions on every bounded
horizon. The choice below retains THAT same certificate together with
its finiteness proof. Choosing an arbitrary certificate first would not
justify transferring the existential finiteness property to it.

No existence, uniqueness, measurable flow, integral identity, molecular
majorant or (3.20) is added as an axiom. The input remains an explicit
ordinary hypothesis; the selected exceptional set is exactly the failure
set of this joint property. It never asks for bad-state certificates.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Set
open scoped NNReal

noncomputable section

/-- Select the finite certificate and its all-horizon witness together,
only on the one good initial set supplied by the independent AE input. -/
theorem section15_exists_finiteAERealization
    {d N : ℕ} {epsilon : ℝ} {Pro : ModifiedGoverningProperty d N epsilon}
    (input : ∀ᵐ initial : Configuration d N ∂volume,
      ∃ certificate : ModifiedDynamicsCertificate epsilon Pro initial,
        ∀ horizon : ℝ≥0, (collisionTimesUpTo epsilon certificate.trajectory horizon).Finite) :
    ∃ realization : ModifiedDynamicsAERealization epsilon Pro,
      ∀ initial (outside : initial ∉ realization.exceptional) (horizon : ℝ≥0),
        (collisionTimesUpTo epsilon (realization.certificate initial outside).trajectory horizon).Finite := by
  let good (initial : Configuration d N) : Prop :=
    ∃ certificate : ModifiedDynamicsCertificate epsilon Pro initial,
      ∀ horizon : ℝ≥0, (collisionTimesUpTo epsilon certificate.trajectory horizon).Finite
  let bad : Set (Configuration d N) := {initial | ¬ good initial}
  have badNull : volume bad = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    simpa only [bad, Set.mem_ofPred_eq, not_not] using input
  let realization : ModifiedDynamicsAERealization epsilon Pro :=
    { exceptional := bad
      exceptional_null := badNull
      certificate := fun initial outside => (show good initial from not_not.mp outside).choose }
  refine ⟨realization, ?_⟩
  intro initial outside horizon
  exact (show good initial from not_not.mp outside).choose_spec horizon

/-- The selected finite realization contains no stronger existence input
than AE existence of finite certificates on the original initial carrier. -/
theorem section15_finiteAERealization_iff
    {d N : ℕ} {epsilon : ℝ} {Pro : ModifiedGoverningProperty d N epsilon} :
    (∃ realization : ModifiedDynamicsAERealization epsilon Pro,
      ∀ initial (outside : initial ∉ realization.exceptional) (horizon : ℝ≥0),
        (collisionTimesUpTo epsilon (realization.certificate initial outside).trajectory horizon).Finite) ↔
    ∀ᵐ initial : Configuration d N ∂volume,
      ∃ certificate : ModifiedDynamicsCertificate epsilon Pro initial,
        ∀ horizon : ℝ≥0, (collisionTimesUpTo epsilon certificate.trajectory horizon).Finite := by
  constructor
  · rintro ⟨realization, finiteHistory⟩
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp realization.exceptional_null]
      with initial outside
    exact ⟨realization.certificate initial outside, finiteHistory initial outside⟩
  · exact section15_exists_finiteAERealization

end

end Boltzmann.HardSphere

