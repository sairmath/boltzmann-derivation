module

public import Boltzmann.Molecule.Definition73FullRealCompactResidualApproximation
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Radon characterization of the existing full regular associated measure

Locked source: arXiv:2408.07818v3, COMPLETE Definition 7.3, Remark 7.4,
Proposition 7.5 proof and Remarks 7.6--7.7, printed pages 64--67.
The measure below is the independently constructed full regular associated
measure on the ORIGINAL star-edge phase / complete real atom-time carrier.
It is not introduced by naming a new measure as the source distribution.

Its proved compact-test integrability implies finiteness on every compact:
a compactly supported continuous Urysohn function equals one on the compact,
and its actual restricted integrability forces the compact to have finite
measure. Local finiteness and regularity then follow from the existing
finite-dimensional topology. These statements allow every real diameter,
every natural dimension and empty carriers. No measure, measurable-space,
topology or finite enumeration is replaced.

For positive dimension and diameter, a FIXED supplied nonnegative compact
unit-integral profile gives a nonvacuous uniqueness characterization by the
established actual ORIGINAL-volume residual / printed-flux approximants.
Any locally finite measure with those same compact continuous test limits
is the existing regular associated measure. Regularity of that candidate
is derived, not an extra physical hypothesis. The original ordinary volume,
actual residual, single printed-flux factor and all real times are literal.

This identifies the regular compact-test measure. It does not interchange
a mollifier limit with a discontinuous domain indicator, infer nullity of
the strict parent-order boundary, or prove the physical indicator in (7.10).
Restriction of an identified measure and indicator-weighted approximation
remain distinct operations. Fullness stays explicit for the star-edge chart.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set Filter TopologicalSpace
open scoped Topology CompactlySupported

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The existing full regular associated measure is finite on every compact,
derived from its genuine compact-test integrability for all real diameters. -/
theorem isFiniteMeasureOnCompacts_definition73FullRegularAssociatedMeasure
    (schedule : M.Definition73AtomLinearization) (hfull : M.IsFull)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    IsFiniteMeasureOnCompacts (schedule.definition73FullRegularAssociatedMeasure
      (d := d) hfull hpath presentations epsilon) := by
  classical
  letI : BorelSpace (Definition73RealAssociatedVariables d M) := by
    change BorelSpace ((Definition73StarEdge M → PhasePoint d) × (M.Atom → ℝ))
    infer_instance
  letI : LocallyCompactSpace (Definition73RealAssociatedVariables d M) := by
    change LocallyCompactSpace
      ((Definition73StarEdge M → PhasePoint d) × (M.Atom → ℝ))
    infer_instance
  constructor
  intro K hK
  obtain ⟨bump, onCompact, compactSupport, _, _⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen
      hK isOpen_univ (subset_univ K)
  have bumpIntegrable := integrable_definition73FullRegularAssociatedMeasure_compact
    schedule hfull hpath presentations epsilon bump bump.continuous
    (hasCompactSupport_def.mpr compactSupport)
  have oneIntegrable : IntegrableOn
      (fun _ : Definition73RealAssociatedVariables d M => (1 : ℝ)) K
      (schedule.definition73FullRegularAssociatedMeasure
        hfull hpath presentations epsilon) :=
    bumpIntegrable.integrableOn.congr_fun onCompact hK.measurableSet
  simpa using (integrableOn_const_iff (C := (1 : ℝ))).mp oneIntegrable

/-- Actual local finiteness, without a diameter, dimension or nonempty-carrier
restriction and without replacing the singular measure by ordinary volume. -/
theorem isLocallyFiniteMeasure_definition73FullRegularAssociatedMeasure
    (schedule : M.Definition73AtomLinearization) (hfull : M.IsFull)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    IsLocallyFiniteMeasure (schedule.definition73FullRegularAssociatedMeasure
      (d := d) hfull hpath presentations epsilon) := by
  classical
  letI : LocallyCompactSpace (Definition73RealAssociatedVariables d M) := by
    change LocallyCompactSpace
      ((Definition73StarEdge M → PhasePoint d) × (M.Atom → ℝ))
    infer_instance
  letI := isFiniteMeasureOnCompacts_definition73FullRegularAssociatedMeasure
    (d := d) schedule hfull hpath presentations epsilon
  infer_instance

/-- The independently constructed original full-real measure is regular
in its unchanged finite-dimensional Borel topology. -/
theorem regular_definition73FullRegularAssociatedMeasure
    (schedule : M.Definition73AtomLinearization) (hfull : M.IsFull)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    (schedule.definition73FullRegularAssociatedMeasure
      (d := d) hfull hpath presentations epsilon).Regular := by
  classical
  letI : BorelSpace (Definition73RealAssociatedVariables d M) := by
    change BorelSpace ((Definition73StarEdge M → PhasePoint d) × (M.Atom → ℝ))
    infer_instance
  letI : PseudoMetrizableSpace (Definition73RealAssociatedVariables d M) := by
    change PseudoMetrizableSpace
      ((Definition73StarEdge M → PhasePoint d) × (M.Atom → ℝ))
    infer_instance
  letI : SigmaCompactSpace (Definition73RealAssociatedVariables d M) := by
    change SigmaCompactSpace
      ((Definition73StarEdge M → PhasePoint d) × (M.Atom → ℝ))
    infer_instance
  letI := isLocallyFiniteMeasure_definition73FullRegularAssociatedMeasure
    (d := d) schedule hfull hpath presentations epsilon
  exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _

/-- A locally finite measure realizing the SAME actual original-volume
compact-test residual limits is uniquely the existing full regular measure.
The fixed admissible profile is supplied explicitly, so the characterization
does not quantify over a potentially empty family of profiles. -/
theorem definition73FullRegularAssociatedMeasure_unique_of_compactResidualLimits
    (schedule : M.Definition73AtomLinearization) (hfull : M.IsFull)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (profile : (M.Atom → Definition73LocalPhaseTimeOutput d) → ℝ)
    (hprofile : ∀ residual, 0 ≤ profile residual)
    (hprofileCompact : HasCompactSupport profile)
    (hprofileOne : ∫ residual, profile residual ∂(Measure.pi fun _ : M.Atom =>
      (volume : Measure (Definition73LocalPhaseTimeOutput d))) = 1)
    (candidate : Measure (Definition73RealAssociatedVariables d M))
    [IsLocallyFiniteMeasure candidate]
    (hlimits : ∀ (Q : Definition73RealAssociatedVariables d M → ℝ),
      Continuous Q → HasCompactSupport Q →
      Tendsto (fun scale : ℝ =>
        ∫ input : Definition73RealAssociatedVariables d M,
          let history := definition73AtomOutputHistoryMeasurableEquiv hpath presentations
            (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull input)
          (scale ^ Module.finrank ℝ (M.Atom → Definition73LocalPhaseTimeOutput d) *
            profile (scale • definition73FixedBottomLiteralPrintedResidual
              hpath presentations epsilon history.1 history.2)) *
            (definition73FixedBottomPrintedFluxProduct
              hpath presentations epsilon history.1 history.2).toReal * Q input
          ∂definition73RealAssociatedLebesgueVolume d M)
        atTop (𝓝 (∫ input, Q input ∂candidate))) :
    candidate = schedule.definition73FullRegularAssociatedMeasure
      hfull hpath presentations epsilon := by
  classical
  letI : BorelSpace (Definition73RealAssociatedVariables d M) := by
    change BorelSpace ((Definition73StarEdge M → PhasePoint d) × (M.Atom → ℝ))
    infer_instance
  letI : LocallyCompactSpace (Definition73RealAssociatedVariables d M) := by
    change LocallyCompactSpace
      ((Definition73StarEdge M → PhasePoint d) × (M.Atom → ℝ))
    infer_instance
  letI : PseudoMetrizableSpace (Definition73RealAssociatedVariables d M) := by
    change PseudoMetrizableSpace
      ((Definition73StarEdge M → PhasePoint d) × (M.Atom → ℝ))
    infer_instance
  letI : SigmaCompactSpace (Definition73RealAssociatedVariables d M) := by
    change SigmaCompactSpace
      ((Definition73StarEdge M → PhasePoint d) × (M.Atom → ℝ))
    infer_instance
  letI : candidate.Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure candidate
  letI := regular_definition73FullRegularAssociatedMeasure
    (d := d) schedule hfull hpath presentations epsilon
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro Q
  exact tendsto_nhds_unique
    (hlimits Q Q.continuous Q.hasCompactSupport)
    (tendsto_integral_definition73FullRealLiteralResidual_printedFlux_compact
      schedule hfull hpath presentations hd hepsilon Q Q.continuous Q.hasCompactSupport
      profile hprofile hprofileCompact hprofileOne)

end

end Boltzmann.Molecule
