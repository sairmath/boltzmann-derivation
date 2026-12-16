module

public import Boltzmann.Molecule.Definition73BottomIntegratedCompactResidualApproximation
public import Boltzmann.Molecule.Definition73JointOrdinaryIntegrandIntegrable
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The actual product-volume compact-test residual approximation

Locked source: arXiv:2408.07818v3, COMPLETE Definition 7.3, Remark 7.4,
the Proposition 7.5 proof and Remarks 7.6--7.7, printed pages 64--67.
The approximating integral is one genuine integral in the product of the
ORIGINAL bottom volume and the literal atom-output product volume. It uses
the existing simultaneous residual, the full real output dimension and the
printed flux exactly once, with the original continuous compact joint test.

At every positive scale, the actual joint integrand is proved integrable.
Only then is Fubini applied to identify its product integral with the
already treated iterated integral. Eventually positive scales suffice to
transfer the existing limit. No pointwise Borel profile, joint-L1, Fubini,
domination or strict-support hypothesis is supplied.

The target is unchanged: the ordinary bottom integral of the independently
defined residual-Dirac fiber integrals. It is NOT renamed as a paper Delta
or replaced by a presumed joint kernel. The result closes only the original
ordinary left-hand Fubini step. It does not cover discontinuous whole-domain
or physical indicators, noncompact tests, arbitrary fixed ends or the full
Proposition 7.5. Empty atom and bottom carriers remain included, with no
finite-carrier or volume-instance replacement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set Filter
open scoped Topology

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The genuine original product-volume ordinary approximants converge to
the unchanged bottom integral of the independent residual-Dirac fibers.
The needed joint integrability and Fubini identity are derived. -/
theorem tendsto_integral_definition73JointLiteralResidual_printedFlux_compact
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (Q : (Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d)) → ℝ)
    (hQ : Continuous Q) (hcompact : HasCompactSupport Q)
    (profile : (M.Atom → Definition73LocalPhaseTimeOutput d) → ℝ)
    (hprofile : ∀ residual, 0 ≤ profile residual)
    (hprofileCompact : HasCompactSupport profile)
    (hprofileOne : ∫ residual, profile residual ∂(Measure.pi fun _ : M.Atom =>
      (volume : Measure (Definition73LocalPhaseTimeOutput d))) = 1) :
    Tendsto (fun scale : ℝ =>
      ∫ history : Definition73BottomEndPhaseConfiguration d M ×
          (M.Atom → Definition73LocalPhaseTimeOutput d),
        (scale ^ Module.finrank ℝ (M.Atom → Definition73LocalPhaseTimeOutput d) *
          profile (scale • definition73FixedBottomLiteralPrintedResidual
            hpath presentations epsilon history.1 history.2)) *
          (definition73FixedBottomPrintedFluxProduct
            hpath presentations epsilon history.1 history.2).toReal * Q history
        ∂((volume : Measure (Definition73BottomEndPhaseConfiguration d M)).prod
          (Measure.pi fun _ : M.Atom =>
            (volume : Measure (Definition73LocalPhaseTimeOutput d)))))
      atTop (𝓝 (∫ bottom : Definition73BottomEndPhaseConfiguration d M,
        ∫ outputs, Q (bottom, outputs)
          ∂definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom)) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by infer_instance
  letI : SigmaFinite (volume : Measure (PhasePoint d × PhasePoint d)) := by infer_instance
  letI : SigmaFinite (volume : Measure (Definition73LocalPhaseTimeOutput d)) := by
    change SigmaFinite ((volume : Measure (PhasePoint d × PhasePoint d)).prod
      (volume : Measure ℝ))
    infer_instance
  letI : SigmaFinite (volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
    change SigmaFinite (Measure.pi fun _ : M.BottomEnd => (volume : Measure (PhasePoint d)))
    infer_instance
  letI : SigmaFinite (Measure.pi fun _ : M.Atom =>
      (volume : Measure (Definition73LocalPhaseTimeOutput d))) := by infer_instance
  have iteratedLimit :=
    tendsto_integral_bottom_integral_definition73LiteralResidual_printedFlux_compact
      schedule hpath presentations hd hepsilon Q hQ hcompact
      profile hprofile hprofileCompact hprofileOne
  apply iteratedLimit.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with scale positive
  exact (integral_prod _
    (integrable_definition73LiteralResidual_scaledPrintedFlux_joint
      schedule hpath presentations hepsilon Q hQ hcompact
      profile hprofile hprofileOne scale positive)).symm

end

end Boltzmann.Molecule
