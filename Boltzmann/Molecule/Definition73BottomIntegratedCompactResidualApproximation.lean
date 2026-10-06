module

public import Boltzmann.Molecule.Definition73JointCompactTestMeasurability
public import Boltzmann.Molecule.Definition73CompactBottomIntegralBound
public import Boltzmann.Molecule.Definition73OrdinaryFiberIntegralMeasurable
public import Boltzmann.Molecule.Definition73AlmostEverywhereCompactResidualApproximation
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The genuine residual approximation after ordinary bottom integration

Locked source: arXiv:2408.07818v3, COMPLETE Definition 7.3, Remark 7.4,
the Proposition 7.5 proof and Remarks 7.6--7.7, printed pages 64--67.
For every continuous compact joint test, the original iterated ordinary
integrals converge to the original bottom integral of the independent
residual-Dirac fibers. No strict-support cutoff or Borel-profile premise
is added. Positive dimension and diameter are explicit.

The bottom-AE set is the actual uniform grazing-avoidance set, and compact
sections allow the original test to vary with the bottom. A single derived
compact-bottom L1 bound dominates all positive scales. The original fiber
integrals are measurably identified with integrals of a Borel representative
ONLY through proved residual-coordinate transport; no nonlinear composition
of a merely AE-measurable profile is presumed measurable.

This is convergence of the displayed ITERATED integrals. It does not assert
Fubini for the original joint integrand, replace the target by a differently
defined Delta, or cover discontinuous whole-domain/physical indicators,
noncompact observables, arbitrary fixed ends or the whole Proposition 7.5.
The original product volumes, full output dimension and single printed flux
are unchanged, including empty atom carriers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set Filter
open scoped Topology

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- Actual iterated ordinary bottom/output approximants converge to the
ordinary bottom integral of the independent residual-Dirac fibers.
All domination and measurability hypotheses are proved, not supplied. -/
theorem tendsto_integral_bottom_integral_definition73LiteralResidual_printedFlux_compact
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
      ∫ bottom : Definition73BottomEndPhaseConfiguration d M,
        ∫ outputs,
          (scale ^ Module.finrank ℝ (M.Atom → Definition73LocalPhaseTimeOutput d) *
            profile (scale • definition73FixedBottomLiteralPrintedResidual
              hpath presentations epsilon bottom outputs)) *
            (definition73FixedBottomPrintedFluxProduct
              hpath presentations epsilon bottom outputs).toReal * Q (bottom, outputs)
          ∂(Measure.pi fun _ : M.Atom =>
            (volume : Measure (Definition73LocalPhaseTimeOutput d))))
      atTop (𝓝 (∫ bottom : Definition73BottomEndPhaseConfiguration d M,
        ∫ outputs, Q (bottom, outputs)
          ∂definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom)) := by
  letI : BorelSpace (Definition73LocalPhaseTimeOutput d) := by
    change BorelSpace (((Position d × Velocity d) × (Position d × Velocity d)) × ℝ)
    infer_instance
  letI : SecondCountableTopology (Definition73LocalPhaseTimeOutput d) := by
    change SecondCountableTopology
      (((Position d × Velocity d) × (Position d × Velocity d)) × ℝ)
    infer_instance
  letI : BorelSpace (Definition73BottomEndPhaseConfiguration d M) := by
    change BorelSpace (M.BottomEnd → PhasePoint d)
    infer_instance
  letI : SecondCountableTopology (Definition73BottomEndPhaseConfiguration d M) := by
    change SecondCountableTopology (M.BottomEnd → PhasePoint d)
    infer_instance
  obtain ⟨bound, _nonnegative, integrableBound, approximationBound⟩ :=
    exists_integrable_compactBottomBound_definition73LiteralResidual_integral
      schedule hpath presentations hepsilon Q hQ hcompact
  apply tendsto_integral_filter_of_dominated_convergence
    ((Prod.fst '' tsupport Q).indicator (fun _ => bound))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with scale hscale
    exact (stronglyMeasurable_integral_definition73LiteralResidual_scaledPrintedFlux
      schedule hpath presentations hepsilon Q hQ.measurable profile
      (integrable_of_integral_eq_one hprofileOne).aestronglyMeasurable
      scale hscale.ne').aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with scale hscale
    exact Filter.Eventually.of_forall
      (approximationBound profile hprofile hprofileOne scale hscale)
  · exact integrableBound
  · filter_upwards [ae_tendsto_integral_definition73LiteralResidual_printedFlux_compact
      schedule hpath presentations hd hepsilon] with bottom convergence
    have sectionTest := continuous_hasCompactSupport_definition73JointCompactTest_section
      Q hQ hcompact bottom
    exact convergence (fun outputs => Q (bottom, outputs)) sectionTest.1 sectionTest.2
      profile hprofile hprofileCompact hprofileOne

end

end Boltzmann.Molecule
