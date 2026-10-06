module

public import Boltzmann.Molecule.Definition73LiteralResidualIntegralTransport
public import Boltzmann.Molecule.Definition73CompactTestZeroValue
public import Mathlib.MeasureTheory.Integral.PeakFunction

/-!
# A genuine ordinary-volume approximation of the actual residual Dirac

Locked source: arXiv:2408.07818v3, the COMPLETE Definition 7.3,
Remark 7.4, Proposition 7.5 proof and Remarks 7.6--7.7, printed
pages 64--67. Here the approximate delta is an ordinary real function of
the EXISTING simultaneous residual, integrated against the ORIGINAL
atom-indexed product volume and the printed flux exactly once.

For continuous compact tests supported entirely inside the actual strict
incoming stratum, these ordinary integrals converge to the independently
defined residual-Dirac integral. The approximation profile is nonnegative,
compactly supported and has integral one in that SAME product volume.
Its dilation exponent is the actual real dimension of the full original
atom-output space; no scalar residual or ordered vector block is omitted.

The proof uses the actual change of variables with its radial Jacobian,
the continuous inverse-coordinate test with the exact off-contact ratio,
and the usual approximate-identity theorem. Only at residual zero are the
two fluxes identified, using each actual atom's contact equation. Neither
an assumed integral identity nor an almost-everywhere residual-parameter
statement is used to select this distinguished zero fiber.

The compact strict-support cutoff is NOT removed. This does not establish
critical/grazing concentration control, arbitrary fixed-end disintegration,
the physical prescribed indicator, or the full Proposition 7.5. Empty atom
carriers and zero-dimensional output spaces remain included. No volume or
flux normalization is changed, and no new analytical premise stands for a
missing Jacobian, inverse, contact solution or limiting assertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set Filter Bornology
open scoped Topology

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

variable {M : RawIncidence} {d : ℕ}

/-- Ordinary mollified literal residual integrals, weighted by the original
printed flux, converge to the independently defined residual-Dirac integral
for compact tests inside the genuine strict stratum. -/
theorem tendsto_integral_definition73LiteralResidual_printedFlux_compact
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (q : (M.Atom → Definition73LocalPhaseTimeOutput d) → ℝ)
    (hq : Continuous q) (hcompact : HasCompactSupport q)
    (hsupport : tsupport q ⊆ definition73FixedBottomPrintedStrictStratum
      hpath presentations bottom)
    (profile : (M.Atom → Definition73LocalPhaseTimeOutput d) → ℝ)
    (hprofile : ∀ residual, 0 ≤ profile residual)
    (hprofileCompact : HasCompactSupport profile)
    (hprofileOne : ∫ residual, profile residual ∂(Measure.pi fun _ : M.Atom =>
      (volume : Measure (Definition73LocalPhaseTimeOutput d))) = 1) :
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
  let test := definition73FixedBottomLiteralResidualCompactTest
    schedule hpath presentations epsilon bottom q
  have regular := definition73FixedBottomLiteralResidualCompactTest_continuous_hasCompactSupport
    schedule hpath presentations hepsilon bottom q hq hcompact hsupport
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
        (regular.1.integrable_of_hasCompactSupport regular.2.1) regular.1.continuousAt)
  have value : test 0 = ∫ outputs, q outputs ∂definition73FixedBottomResidualDiracMeasure
      hpath presentations epsilon bottom :=
    definition73FixedBottomLiteralResidualCompactTest_zero_eq_integral
      schedule hpath presentations epsilon bottom q
  rw [value] at approximate
  apply approximate.congr
  intro scale
  exact (integral_definition73LiteralResidual_printedFlux_eq_compactTest
    schedule hpath presentations epsilon bottom q hsupport
    (fun residual =>
      scale ^ Module.finrank ℝ (M.Atom → Definition73LocalPhaseTimeOutput d) *
        profile (scale • residual))).symm

end

end Boltzmann.Molecule
