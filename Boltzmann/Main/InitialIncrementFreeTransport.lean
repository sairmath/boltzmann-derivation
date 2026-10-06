module

public import Boltzmann.Main.ReservedWeightFreeTransport
public import Boltzmann.Estimates.InitialLocalIncrementNorm

/-!
# The actual initial increment's free-transport norm

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the free term in (A.6), localization (A.9)--(A.10), and the
actual initial spatial derivative in the joint hypothesis (1.17).

The existing decreasing-weight free-transport estimate is applied to
an arbitrary nonnegative phase function before using the reserved weight
comparison. This retains the exact transport map, original closed cells,
and every velocity. The zero-time branch is direct weight monotonicity.

For the ACTUAL initial increment, the local mean-value and exact lattice
multiplicity estimate supplies its source norm at 2*beta. Thus its entire
transported ordinary norm is bounded linearly in the shift, uniformly over
bounded shifts and the exact closed time carrier. No global constant is
summed over cells and no continuity of the initial derivative is assumed.

This is only the genuine free term for increment evolution, not an evolved
increment estimate, full gradient propagation, (A.5), or Theorem 1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Statistical Boltzmann.Estimates Set
open scoped ENNReal

noncomputable section

/-- A uniform closed-time free-transport comparison for any literal density,
at the reserved weight still above beta. Initial values and norms may
be infinite; neither regularity nor an evolution equation is required. -/
theorem bolNorm_reserved_freeTransport_le
    {d : ℕ} {beta T : ℝ} (hcover : LatticeBallsCover d)
    (hbeta : 0 < beta) (hT : 0 ≤ T)
    (f : NonnegativePhaseDensity d) {t : ℝ} (ht : t ∈ Icc 0 T) :
    bolNorm (theoremOneReservedWeight beta T t) (transportDensity t f) ≤
      theoremOneFreeTransportCoefficient beta T d * bolNorm (2 * beta) f := by
  have hone : (1 : ℝ≥0∞) ≤ theoremOneFreeTransportCoefficient beta T d := by
    unfold theoremOneFreeTransportCoefficient
    split_ifs
    · exact le_rfl
    · exact le_add_right le_rfl
  apply (bolNorm_mono_beta
    ((theoremOneReservedWeight_properties hbeta hT).2.2.1 t ht).2.2
      (transportDensity t f)).trans
  by_cases hzero : t = 0
  · subst t
    have heq : bolNorm (theoremOneDecreasingWeight beta T 0) (transportDensity 0 f) =
        bolNorm (2 * beta) f := by
      simp only [theoremOneDecreasingWeight, mul_zero, sub_zero,
        transportDensity_zero]
    rw [heq]
    exact (one_mul _).symm.le.trans (mul_le_mul' hone le_rfl)
  · have hr : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hzero)
    have hTzero : T ≠ 0 := ne_of_gt (hr.trans_le ht.2)
    have hdecay : theoremOneDecreasingWeight beta T t - 2 * beta ≤
        -((beta / (T + 1)) * t) := by
      dsimp [theoremOneDecreasingWeight]
      exact le_of_eq (by ring)
    have hfree := bolNorm_freeTransport_le hcover
      (theoremOneDecreasingWeight_properties hbeta hT).1 hr ht.2 hdecay f
    apply hfree.trans
    apply mul_le_mul' _ le_rfl
    simp only [theoremOneFreeTransportCoefficient, hTzero, ite_false]
    exact le_add_left le_rfl

/-- The true initial spatial increment has a uniformly O(shift) transported
ordinary Bol norm. The coefficient keeps only beta, horizon, dimension,
the fixed displacement radius and the original joint initial bound. -/
theorem theoremOneClassical_reserved_bolNorm_initialIncrement_freeTransport_le
    {d : ℕ} {beta T B₀ R : ℝ} (hcover : LatticeBallsCover d)
    (hbeta : 0 < beta) (hT : 0 ≤ T)
    (f₀ : OneParticleProbabilityDensity d)
    (regularity : TheoremOneClassicalInitialRegularity beta B₀ f₀)
    {t : ℝ} (ht : t ∈ Icc 0 T) (h : Boltzmann.Position d) (hh : ‖h‖ ≤ R) :
    bolNorm (theoremOneReservedWeight beta T t)
        (transportDensity t (fun z : Boltzmann.PhasePoint d ↦
          ENNReal.ofReal |spatialDensityIncrement f₀ h z.1 z.2|)) ≤
      ENNReal.ofReal ‖h‖ *
        (theoremOneFreeTransportCoefficient beta T d *
          (Nat.card {j : Fin d → ℤ // ‖latticePosition j‖ ≤ R + 2 * ((d : ℝ) + 1)} : ℝ≥0∞) *
            ENNReal.ofReal B₀) := by
  apply (bolNorm_reserved_freeTransport_le hcover hbeta hT _ ht).trans
  calc
    _ ≤ theoremOneFreeTransportCoefficient beta T d *
        (ENNReal.ofReal ‖h‖ *
          (Nat.card {j : Fin d → ℤ // ‖latticePosition j‖ ≤ R + 2 * ((d : ℝ) + 1)} : ℝ≥0∞) *
            ENNReal.ofReal B₀) :=
      mul_le_mul' le_rfl
        (regularity.bolNorm_spatialDensityIncrement_le_card_mul_norm hcover le_rfl h hh)
    _ = _ := by ac_rfl

end

end Boltzmann.Main
