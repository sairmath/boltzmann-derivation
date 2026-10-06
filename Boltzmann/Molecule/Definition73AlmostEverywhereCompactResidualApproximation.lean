module

public import Boltzmann.Molecule.Definition73UnrestrictedResidualIntegralTransport
public import Boltzmann.Molecule.Definition73AlmostEverywhereInverseTestContinuity
public import Boltzmann.Molecule.Definition73CompactTestZeroValue
public import Mathlib.MeasureTheory.Integral.PeakFunction

/-!
# Bottom-AE compact-test approximation without the strict-support cutoff

Locked source: arXiv:2408.07818v3, the COMPLETE Definition 7.3,
Remark 7.4, Proposition 7.5 proof and Remarks 7.6--7.7, printed
pages 64--67. On one ordinary-bottom AE set, the actual ordinary-volume
approximation of the simultaneous literal residual converges to the
independently defined residual-Dirac integral for EVERY continuous compact
original test. The test need not be supported inside the incoming stratum.
The same bottom-AE set precedes all tests and all normalized profiles.

Off the strict stratum the printed flux vanishes pointwise, proving exact
ordinary transport without a support hypothesis. The genuine inverse test
is integrable by a compact forward-image bound, not assumed globally
continuous. At zero, actual uniform grazing avoidance and compactness
give continuity on that one bottom-AE set. The standard approximate-
identity theorem then applies to the distinguished zero residual.

Both ordinary integrals and profile normalization use the literal ORIGINAL
atom-indexed product volume. The scaling exponent is the dimension of the
full original atom-output phase/time carrier. Printed flux occurs once;
the radial Jacobian cancels its own inverse off contact, and is identified
with printed flux only at individually proved contact radii.

Positive dimension and epsilon are retained. Empty atom carriers and empty
strict fibers remain included. This is bottom-AE convergence of compact
tests, NOT convergence after bottom integration, a result for arbitrary
noncompact or discontinuous tests, a physical prescription-indicator
identity, arbitrary fixed-end disintegration, or the full printed Delta.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set Filter Bornology
open scoped Topology

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- One actual bottom-AE set supports the genuine ordinary approximation
for all continuous compact tests and all nonnegative compact unit-integral
profiles, without requiring the test support to lie in the strict stratum. -/
theorem ae_tendsto_integral_definition73LiteralResidual_printedFlux_compact
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∀ᵐ bottom : Definition73BottomEndPhaseConfiguration d M ∂volume,
      ∀ q : (M.Atom → Definition73LocalPhaseTimeOutput d) → ℝ,
        Continuous q → HasCompactSupport q →
        ∀ profile : (M.Atom → Definition73LocalPhaseTimeOutput d) → ℝ,
          (∀ residual, 0 ≤ profile residual) → HasCompactSupport profile →
          (∫ residual, profile residual ∂(Measure.pi fun _ : M.Atom =>
            (volume : Measure (Definition73LocalPhaseTimeOutput d))) = 1) →
          Tendsto (fun scale : ℝ =>
            ∫ outputs,
              (scale ^ Module.finrank ℝ (M.Atom → Definition73LocalPhaseTimeOutput d) *
                profile (scale • definition73FixedBottomLiteralPrintedResidual
                  hpath presentations epsilon bottom outputs)) *
                (definition73FixedBottomPrintedFluxProduct
                  hpath presentations epsilon bottom outputs).toReal * q outputs
              ∂(Measure.pi fun _ : M.Atom =>
                (volume : Measure (Definition73LocalPhaseTimeOutput d))))
            atTop (𝓝 (∫ outputs, q outputs ∂definition73FixedBottomResidualDiracMeasure
              hpath presentations epsilon bottom)) := by
  filter_upwards [ae_continuousAt_definition73LiteralResidualCompactTest_zero
    schedule hpath presentations hd hepsilon] with bottom continuousAtZero
  intro q hq hcompact profile hprofile hprofileCompact hprofileOne
  let test := definition73FixedBottomLiteralResidualCompactTest
    schedule hpath presentations epsilon bottom q
  have integrableTest := integrable_definition73FixedBottomLiteralResidualCompactTest
    schedule hpath presentations hepsilon bottom q hq hcompact
  have compactDecay : HasCompactSupport
      (fun residual : M.Atom → Definition73LocalPhaseTimeOutput d =>
        ‖residual‖ ^ Module.finrank ℝ (M.Atom → Definition73LocalPhaseTimeOutput d) *
          profile residual) := hprofileCompact.mul_left
  have decay : Tendsto
      (fun residual : M.Atom → Definition73LocalPhaseTimeOutput d =>
        ‖residual‖ ^ Module.finrank ℝ (M.Atom → Definition73LocalPhaseTimeOutput d) *
          profile residual)
      (cobounded (M.Atom → Definition73LocalPhaseTimeOutput d)) (𝓝 0) := by
    simpa only [Metric.cobounded_eq_cocompact] using compactDecay.is_zero_at_infty
  have approximate : Tendsto (fun scale : ℝ =>
      ∫ residual,
        (scale ^ Module.finrank ℝ (M.Atom → Definition73LocalPhaseTimeOutput d) *
          profile (scale • residual)) * test residual
        ∂(Measure.pi fun _ : M.Atom =>
          (volume : Measure (Definition73LocalPhaseTimeOutput d))))
      atTop (𝓝 (test 0)) := by
    simpa only [smul_eq_mul] using
      (tendsto_integral_comp_smul_smul_of_integrable hprofile hprofileOne decay
        integrableTest (continuousAtZero q hq hcompact))
  have value : test 0 = ∫ outputs, q outputs ∂definition73FixedBottomResidualDiracMeasure
      hpath presentations epsilon bottom :=
    definition73FixedBottomLiteralResidualCompactTest_zero_eq_integral
      schedule hpath presentations epsilon bottom q
  rw [value] at approximate
  apply approximate.congr
  intro scale
  exact (integral_definition73LiteralResidual_printedFlux_eq_compactTest_unrestricted
    schedule hpath presentations hepsilon bottom q
    (fun residual =>
      scale ^ Module.finrank ℝ (M.Atom → Definition73LocalPhaseTimeOutput d) *
        profile (scale • residual))).symm

end

end Boltzmann.Molecule
