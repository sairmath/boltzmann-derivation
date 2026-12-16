module

public import Boltzmann.Main.TheoremOneFixedVelocityPreliminary
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# A reserved Gaussian cap for the same spatially continuous representative

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, source weight (1.16) and the strictly decreasing weight required
in (A.3)--(A.10). The original target beta is unchanged.

The actual original-source estimate already gives a Gaussian cap at EVERY
fixed velocity and spatial-AE positions for any 0 < gamma < 2*beta.
The specified q is not chosen again: its every-velocity spatial-AE equality
to the original density transfers that same cap. Spatial continuity of q
and the full support of position volume make the closed sublevel set the
whole position space, separately at each admitted time and each velocity.
No common uncountable event, phase-AE restriction or velocity mask is used.

The actual finite coefficient is obtained before its real reconstruction.
Choosing gamma = 3*beta/2 recovers exactly the previously constructed
finite background amplitude while leaving a positive reserve ABOVE beta.
This does not start below beta or change the eventual target to beta/2.
It adds no desired cap, equation, norm bound, or new representative premise.
Only the specified representative's already proved spatial continuity and
every-velocity equality fields are used. No gradient evolution or complete
(A.5) is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Estimates MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The actual original-source Gaussian reserve holds at EVERY position
and velocity for the SAME spatially continuous representative. The explicit
finite amplitude is reconstructed only after its finiteness is proved. -/
theorem theoremOneClassical_sameRepresentative_pointwise_gaussian_preliminary
    {d : ℕ} {beta gamma T A B₀ : ℝ} {f q : TimeDependentDensity d}
    (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hd : 2 ≤ d) (hcover : LatticeBallsCover d)
    (hgamma : 0 < gamma) (hgap : gamma < 2 * beta) (hT : 0 ≤ T)
    (bound : maxwellianEssSupBound beta A f T)
    (regularity : Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B₀ f₀)
    (spatial : ∀ t ∈ Icc 0 T, ∀ v : Boltzmann.Velocity d,
      Continuous (fun x : Boltzmann.Position d ↦ q t (x, v)))
    (equal : ∀ t ∈ Icc 0 T, ∀ v : Boltzmann.Velocity d,
      ∀ᵐ x : Boltzmann.Position d ∂volume, q t (x, v) = f t (x, v)) :
    let C := ENNReal.ofReal B₀ + ENNReal.ofReal T *
      gaussianGainReserveCoefficient A gamma (2 * beta) d
    C ≠ ⊤ ∧ ∀ t ∈ Icc 0 T, ∀ z : Boltzmann.PhasePoint d,
      q t z ≤ ENNReal.ofReal C.toReal * ENNReal.ofReal (Real.exp (-gamma * ‖z.2‖ ^ 2)) := by
  obtain ⟨hC, hsource⟩ := theoremOneClassical_forall_velocity_ae_position_gaussian_preliminary
    f₀ solution hd hcover hgamma hgap hT bound regularity
  refine ⟨hC, ?_⟩
  intro t ht z
  rw [ENNReal.ofReal_toReal hC]
  have hbound : ∀ᵐ x : Boltzmann.Position d ∂volume,
      q t (x, z.2) ≤ (ENNReal.ofReal B₀ + ENNReal.ofReal T *
        gaussianGainReserveCoefficient A gamma (2 * beta) d) *
          ENNReal.ofReal (Real.exp (-gamma * ‖z.2‖ ^ 2)) := by
    filter_upwards [hsource t ht z.2, equal t ht z.2] with x hx heq
    exact heq.trans_le hx
  exact ((volume : Measure (Boltzmann.Position d)).dense_of_ae hbound).induction
    (P := fun x : Boltzmann.Position d ↦ q t (x, z.2) ≤
      (ENNReal.ofReal B₀ + ENNReal.ofReal T *
        gaussianGainReserveCoefficient A gamma (2 * beta) d) *
          ENNReal.ofReal (Real.exp (-gamma * ‖z.2‖ ^ 2)))
    (fun _ hx ↦ hx) (isClosed_le (spatial t ht z.2) continuous_const) z.1

end

end Boltzmann.Main
