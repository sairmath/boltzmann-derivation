module

public import Boltzmann.Main.TheoremOneFreeTransport
public import Boltzmann.Estimates.WeightedLatticeLocalization

/-!
# A reserved source weight and the genuine weighted free term

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189. The original target weight beta and original source weight
2 beta are unchanged. An auxiliary affine schedule is placed strictly
below the source weight already at zero, so the newly proved fixed
positive-reserve preliminary bounds apply without an endpoint gap.

This schedule is exactly the arithmetic mean of beta and the previously
proved source-dependent decreasing schedule. It stays at least beta,
has initial value 3 beta / 2, and retains a positive decay rate depending
only on beta and T. It does not redefine a source density or norm.

The all-velocity spatial-essential weighted lattice sum is bounded ABOVE
by the actual ordinary Bol norm for nonnegative lattice scale, without
claiming equality or spatial regularity. For the actual initial free
transport, the previously proved ordinary free-term estimate therefore
supplies the same finite, scale-uniform source-dependent coefficient.
No evolved-density norm, desired Volterra bound, or ordinary norm
finiteness of the solution is assumed or concluded.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic MeasureTheory
open scoped ENNReal

noncomputable section

/-- Auxiliary spatial-essential sums are dominated by the literal ordinary
Bol norm at nonnegative scale. This is one-sided and allows infinity;
no evolved spatial regularity or equality of representatives is used. -/
theorem tsum_weighted_iSup_essSup_position_le_bolNorm
    {d : ℕ} {lambda : ℝ} (hlambda : 0 ≤ lambda) (beta : ℝ)
    (f : NonnegativePhaseDensity d) :
    (∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k) *
      ⨆ v : Boltzmann.Velocity d, essSup
        (fun x : Boltzmann.Position d ↦ bolIntegrand beta f (x, v))
        (volume.restrict {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})) ≤
      bolNorm beta f := by
  apply ENNReal.tsum_le_tsum
  intro k
  have hweight : ENNReal.ofReal (latticeExponentialWeight lambda k) ≤ 1 := by
    apply ENNReal.ofReal_le_one.mpr
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlambda)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hcell : (⨆ v : Boltzmann.Velocity d, essSup
      (fun x : Boltzmann.Position d ↦ bolIntegrand beta f (x, v))
      (volume.restrict {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})) ≤
        bolLocalSup beta f k := by
    apply iSup_le
    intro v
    refine essSup_le_of_ae_le _ ?_
    have hclosed : MeasurableSet {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)} :=
      (isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const))
        continuous_const).measurableSet
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (Boltzmann.Position d))) hclosed]
      with x hx
    exact le_iSup (fun z : {z : Boltzmann.PhasePoint d // ‖z.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ)} ↦
      bolIntegrand beta f z.1) ⟨(x, v), hx⟩
  exact (mul_le_mul' hweight hcell).trans_eq (one_mul _)

end

end Boltzmann.Estimates

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Statistical Boltzmann.Estimates MeasureTheory
open scoped ENNReal

noncomputable section

/-- Auxiliary affine schedule with a genuine source-weight reserve at
zero, while remaining above the unchanged final target weight beta. -/
def theoremOneReservedWeight (beta T t : ℝ) : ℝ :=
  (beta + theoremOneDecreasingWeight beta T t) / 2

/-- Exact initial value, positive decay rate, source/target comparisons,
continuity and two-time difference of the reserved auxiliary schedule. -/
theorem theoremOneReservedWeight_properties
    {beta T : ℝ} (hbeta : 0 < beta) (hT : 0 ≤ T) :
    0 < beta / (2 * (T + 1)) ∧
    theoremOneReservedWeight beta T 0 = 3 * beta / 2 ∧
    (∀ t ∈ Set.Icc 0 T,
      beta ≤ theoremOneReservedWeight beta T t ∧
        theoremOneReservedWeight beta T t ≤ 3 * beta / 2 ∧
        theoremOneReservedWeight beta T t ≤ theoremOneDecreasingWeight beta T t) ∧
    Continuous (theoremOneReservedWeight beta T) ∧
    ∀ s t : ℝ,
      theoremOneReservedWeight beta T t - theoremOneReservedWeight beta T s =
        -(beta / (2 * (T + 1))) * (t - s) := by
  have hp := theoremOneDecreasingWeight_properties hbeta hT
  refine ⟨div_pos hbeta (by positivity), ?_, ?_, ?_, ?_⟩
  · rw [theoremOneReservedWeight, hp.2.1]
    ring
  · intro t ht
    have htweight := hp.2.2.1 t ht
    dsimp only [theoremOneReservedWeight]
    constructor
    · linarith
    constructor <;> linarith
  · unfold theoremOneReservedWeight theoremOneDecreasingWeight
    fun_prop
  · intro s t
    unfold theoremOneReservedWeight theoremOneDecreasingWeight
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

/-- The original essential source bound at 2 beta supplies the reserved
schedule bound with the same A, still at phase-essential scope. -/
theorem theoremOneReservedWeight_essSup
    {d : ℕ} {beta T A : ℝ} {f : TimeDependentDensity d}
    (hbeta : 0 < beta) (hT : 0 ≤ T)
    (bound : maxwellianEssSupBound beta A f T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight (theoremOneReservedWeight beta T t) z * f t z)
        volume ≤ ENNReal.ofReal A := by
  apply (essSup_mono_ae (Filter.Eventually.of_forall fun z ↦
    mul_le_mul' (maxwellianWeight_mono_beta
      ((theoremOneReservedWeight_properties hbeta hT).2.2.1 t ht).2.2 z) le_rfl)).trans
  exact theoremOneDecreasingWeight_essSup hbeta hT bound ht

/-- The actual initial free term has a uniform-in-scale bound from the
unchanged JOINT initial regularity and literal lattice cover alone.
The auxiliary schedule is compared to the already-proved ordinary free
term; this is not a propagated norm estimate for the nonlinear solution. -/
theorem theoremOneClassical_reserved_weightedSpatialEssential_freeTransport_le
    {d : ℕ} {beta T B₀ lambda : ℝ}
    (hcover : LatticeBallsCover d) (hbeta : 0 < beta) (hT : 0 ≤ T)
    (hlambda : 0 ≤ lambda) (f₀ : OneParticleProbabilityDensity d)
    (regularity : TheoremOneClassicalInitialRegularity beta B₀ f₀)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k) *
      ⨆ v : Boltzmann.Velocity d, essSup
        (fun x : Boltzmann.Position d ↦
          bolIntegrand (theoremOneReservedWeight beta T t)
            (transportDensity t f₀) (x, v))
        (volume.restrict {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})) ≤
      theoremOneFreeTransportCoefficient beta T d * ENNReal.ofReal B₀ := by
  apply (tsum_weighted_iSup_essSup_position_le_bolNorm hlambda
    (theoremOneReservedWeight beta T t) (transportDensity t f₀)).trans
  apply (bolNorm_mono_beta
    ((theoremOneReservedWeight_properties hbeta hT).2.2.1 t ht).2.2
      (transportDensity t f₀)).trans
  exact theoremOneClassical_bolNorm_initial_freeTransport_le
    hcover hbeta hT f₀ regularity ht

end

end Boltzmann.Main
