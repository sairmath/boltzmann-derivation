module

public import Boltzmann.Estimates.Proposition518InitialCapLog
public import Boltzmann.Main.Proposition518InitialCloseUnion

/-!
# Fixed-scale A0-to-B0 initial close-union endpoint

Definition 1.6(3) and equation (1.32) express the Proposition-5.18 initial cap
`A_0` as a fixed natural power of the terminal logarithmic cap once the
dimension `d` and layer count `L` are fixed.  This module composes that exact
representation bridge with the conditional `B0` close-union estimate.

The fixed data `d`, `L`, `beta`, and `B0` precede one positive epsilon
threshold.  Every later compatible `Proposition325Parameters` supplies its
own epsilon, and that same `parameters.epsilon` is used in the threshold
comparison, the closed neighborhoods, the logarithmic cardinality bound, and
the final power.  There is no independently quantified epsilon that could
drift from the parameter block.

The result remains conditional on `LatticeBallsCover d`, which the current
Euclidean integer-lattice unit-ball representation provides exactly for
`d <= 4`; it makes no all-dimensional claim.  It does not choose the
Definition-1.6 parameter hierarchy or construct a compatible parameter
block, a cover witness, the natural premise `H.card <= A_0`, or the concrete
initial-data package.  The zero-time and closed-time capstones still do not
carry that `initialDataAssumptions` premise.

This is a one-stop composition of two conservative auxiliary bounds.  It is
not the inequality printed after equation (5.81), does not repair that
inequality, and proves neither a forest or cumulant estimate, Proposition
5.18, nor a zero-time correlation rate.
-/

@[expose] public section

namespace Boltzmann.Main

open MeasureTheory Metric Boltzmann.Kinetic Boltzmann.Estimates
open Boltzmann.Molecule
open scoped ENNReal

noncomputable section

set_option autoImplicit false

/-- For fixed `d`, `L`, `beta`, and `B0`, one threshold controls the initial
mass in every finite closed-neighborhood union whose cardinality is bounded
by the later compatible parameter block's natural `A_0` cap. -/
theorem exists_pos_initialCloseUnion_lintegral_le_rpow_of_A_zero_fixedScales
    (d L : ℕ) (beta B0 : ℝ)
    (hd : 2 ≤ d) (hbeta : 0 < beta) (hB0 : 0 ≤ B0) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.DimensionCompatible d → parameters.L = L →
        parameters.epsilon ≤ epsilon0 →
        ∀ {ι : Type*} [DecidableEq ι]
          (H : Finset ι), H.card ≤ parameters.A 0 →
          ∀ (gradientBound : ℝ → ℝ → NonnegativePhaseDensity d → Prop)
            (_hcov : LatticeBallsCover d)
            (f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d),
            (concreteMainStatementModel gradientBound)
                |>.initialDataAssumptions beta B0 (fun z ↦ f0 z) →
            ∀ (anchor : ι → Boltzmann.Position d),
              (∫⁻ z in ⋃ i : {i // i ∈ H},
                  {z : Boltzmann.PhasePoint d |
                    dist z.1 (anchor i.1) ≤ parameters.epsilon},
                  f0 z ∂volume) ≤
                ENNReal.ofReal
                  (parameters.epsilon ^ ((d : ℝ) - (1 : ℝ) / 2)) := by
  obtain ⟨epsilon0, hepsilon0, hall⟩ :=
    exists_pos_initialCloseUnion_lintegral_le_rpow_of_mainInitialData
      d beta B0 ((((10 * d) ^ 2) ^ L : ℕ) : ℝ) hd hbeta hB0
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro parameters hdimension hL hepsilon_le ι inst H hHA gradientBound
    hcov f0 hinitial anchor
  letI : DecidableEq ι := inst
  exact hall gradientBound hcov f0 hinitial H anchor parameters.epsilon
    parameters.epsilon_positive hepsilon_le
    (proposition518_finset_card_cast_le_absLog_rpow_of_le_A_zero_fixedScales
      d L parameters hdimension hL H hHA)

end


end Boltzmann.Main
