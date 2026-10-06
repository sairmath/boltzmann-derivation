module

public import Boltzmann.Molecule.Definition73JointCompactResidualApproximation
public import Boltzmann.Molecule.Definition73ResidualDiracCompactTransfer
public import Boltzmann.Molecule.Definition73AtomOutputHistoryVolume

/-!
# Actual full-real ordinary-volume compact residual approximation

Locked source: arXiv:2408.07818v3, the COMPLETE Definition 7.3,
Remark 7.4, Proposition 7.5 proof and Remarks 7.6--7.7, printed
pages 64--67. The approximating integral is in the existing ORIGINAL
star-edge phase / complete real atom-time Lebesgue volume. Its residual
and single printed-flux factor are read through the actual full-real
all-edge chart followed by the actual bottom / atom-output history chart.

Both charts preserve their original ordinary volumes with scalar one.
The established history-volume theorem is checked against an explicitly
typed native bottom-volume target, without replacing a measure or
installing a finite-carrier instance. The inverse
charts preserve continuity and compact support by their established
homeomorphism laws. The history approximation therefore transports to
the genuine original ordinary integral, not a renamed history measure.

The limit is the existing independent full regular associated measure.
Its compact-test integral theorem identifies the unchanged residual-Dirac
target; no singular measure is replaced by ordinary volume. A second
statement retains exactly the existing associated epsilon prefactor.

Positive dimension and epsilon, a continuous compact signed original test,
and a nonnegative compact unit-integral profile are explicit. Profile L1
and AE strong measurability, joint L1 and Fubini are derived upstream,
not supplied as new premises. Fullness is used only for the original
star-edge chart. Empty carriers and every real atom-time coordinate remain.
No physical or whole-domain indicator, arbitrary fixed-end disintegration,
noncompact-test limit, unrestricted paper Delta or Proposition 7.5 is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set Filter
open scoped Topology

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private theorem fullRealHistory_measurePreserving
    (hfull : M.IsFull) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) :
    MeasurePreserving
      ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
        (d := d) hfull).trans
          (definition73AtomOutputHistoryMeasurableEquiv hpath presentations))
      (definition73RealAssociatedLebesgueVolume d M)
      ((volume : Measure (Definition73BottomEndPhaseConfiguration d M)).prod
        (Measure.pi fun _ : M.Atom =>
          (volume : Measure (Definition73LocalPhaseTimeOutput d)))) := by
  have historyVolume : MeasurePreserving
      (definition73AtomOutputHistoryMeasurableEquiv (d := d) hpath presentations)
      ((volume : Measure (Definition73AllEdgePhaseConfiguration d M)).prod
        (volume : Measure (Definition73RealAtomTimes M)))
      ((volume : Measure (Definition73BottomEndPhaseConfiguration d M)).prod
        (Measure.pi fun _ : M.Atom =>
          (volume : Measure (Definition73LocalPhaseTimeOutput d)))) :=
    measurePreserving_definition73AtomOutputHistoryMeasurableEquiv
      (d := d) hpath presentations
  have fullVolume : MeasurePreserving
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) hfull)
      (definition73RealAssociatedLebesgueVolume d M)
      ((volume : Measure (Definition73AllEdgePhaseConfiguration d M)).prod
        (volume : Measure (Definition73RealAtomTimes M))) := by
    simpa only [definition73RealAtomTimeLebesgueVolume] using
      measurePreserving_definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
        (d := d) hfull
  exact historyVolume.comp fullVolume

/-- Actual ORIGINAL full-real Lebesgue-volume approximants converge to the
existing full regular associated measure, with both coordinate changes
proved measure-preserving rather than introduced as assumptions. -/
theorem tendsto_integral_definition73FullRealLiteralResidual_printedFlux_compact
    (schedule : M.Definition73AtomLinearization) (hfull : M.IsFull)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (Q : Definition73RealAssociatedVariables d M → ℝ)
    (hQ : Continuous Q) (hcompact : HasCompactSupport Q)
    (profile : (M.Atom → Definition73LocalPhaseTimeOutput d) → ℝ)
    (hprofile : ∀ residual, 0 ≤ profile residual)
    (hprofileCompact : HasCompactSupport profile)
    (hprofileOne : ∫ residual, profile residual ∂(Measure.pi fun _ : M.Atom =>
      (volume : Measure (Definition73LocalPhaseTimeOutput d))) = 1) :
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
      atTop (𝓝 (∫ input, Q input ∂schedule.definition73FullRegularAssociatedMeasure
        hfull hpath presentations epsilon)) := by
  let fullChart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
    (d := d) hfull
  let historyChart := definition73AtomOutputHistoryMeasurableEquiv
    (d := d) hpath presentations
  let chart := fullChart.trans historyChart
  let atomVolume := Measure.pi fun _ : M.Atom =>
    (volume : Measure (Definition73LocalPhaseTimeOutput d))
  let jointVolume :=
    (volume : Measure (Definition73BottomEndPhaseConfiguration d M)).prod atomVolume
  let test := fun history : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d) =>
    Q (fullChart.symm (historyChart.symm history))
  let historyIntegrand := fun (scale : ℝ)
      (history : Definition73BottomEndPhaseConfiguration d M ×
        (M.Atom → Definition73LocalPhaseTimeOutput d)) =>
    (scale ^ Module.finrank ℝ (M.Atom → Definition73LocalPhaseTimeOutput d) *
      profile (scale • definition73FixedBottomLiteralPrintedResidual
        hpath presentations epsilon history.1 history.2)) *
      (definition73FixedBottomPrintedFluxProduct
        hpath presentations epsilon history.1 history.2).toReal * test history
  let originalIntegrand := fun (scale : ℝ) (input : Definition73RealAssociatedVariables d M) =>
    let history := chart input
    (scale ^ Module.finrank ℝ (M.Atom → Definition73LocalPhaseTimeOutput d) *
      profile (scale • definition73FixedBottomLiteralPrintedResidual
        hpath presentations epsilon history.1 history.2)) *
      (definition73FixedBottomPrintedFluxProduct
        hpath presentations epsilon history.1 history.2).toReal * Q input
  change Tendsto (fun scale => ∫ input, originalIntegrand scale input
      ∂definition73RealAssociatedLebesgueVolume d M)
    atTop (𝓝 (∫ input, Q input ∂schedule.definition73FullRegularAssociatedMeasure
      hfull hpath presentations epsilon))
  have historyLimit := tendsto_integral_definition73JointLiteralResidual_printedFlux_compact
    schedule hpath presentations hd hepsilon test
    (continuous_definition73FullRealHistoryPullback hfull hpath presentations hQ)
    (hasCompactSupport_definition73FullRealHistoryPullback hfull hpath presentations hcompact)
    profile hprofile hprofileCompact hprofileOne
  have target := integral_definition73FullRegularAssociatedMeasure_compact
    schedule hfull hpath presentations epsilon Q hQ hcompact
  change (∫ input, Q input ∂schedule.definition73FullRegularAssociatedMeasure
      hfull hpath presentations epsilon) =
    ∫ bottom : Definition73BottomEndPhaseConfiguration d M,
      ∫ outputs, test (bottom, outputs)
        ∂definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom at target
  rw [← target] at historyLimit
  change Tendsto (fun scale => ∫ history, historyIntegrand scale history ∂jointVolume)
    atTop (𝓝 (∫ input, Q input ∂schedule.definition73FullRegularAssociatedMeasure
      hfull hpath presentations epsilon)) at historyLimit
  have chartVolume : MeasurePreserving chart
      (definition73RealAssociatedLebesgueVolume d M) jointVolume :=
    fullRealHistory_measurePreserving hfull hpath presentations
  apply historyLimit.congr
  intro scale
  calc
    _ = ∫ input, historyIntegrand scale (chart input)
        ∂definition73RealAssociatedLebesgueVolume d M :=
      (chartVolume.integral_comp' (historyIntegrand scale)).symm
    _ = ∫ input, originalIntegrand scale input
        ∂definition73RealAssociatedLebesgueVolume d M := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun input => by
        simp only [historyIntegrand, originalIntegrand, test, chart,
          MeasurableEquiv.trans_apply, MeasurableEquiv.symm_apply_apply]

/-- Multiplying the actual original ordinary approximants by the unchanged
Definition-7.3 epsilon factor gives the EXISTING regular associated
functional, without identifying it with the unrestricted paper Delta. -/
theorem tendsto_definition73FullRegularAssociatedIntegral_literalResidual_compact
    (schedule : M.Definition73AtomLinearization) (hfull : M.IsFull)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (Q : Definition73RealAssociatedVariables d M → ℝ)
    (hQ : Continuous Q) (hcompact : HasCompactSupport Q)
    (profile : (M.Atom → Definition73LocalPhaseTimeOutput d) → ℝ)
    (hprofile : ∀ residual, 0 ≤ profile residual)
    (hprofileCompact : HasCompactSupport profile)
    (hprofileOne : ∫ residual, profile residual ∂(Measure.pi fun _ : M.Atom =>
      (volume : Measure (Definition73LocalPhaseTimeOutput d))) = 1) :
    Tendsto (fun scale : ℝ =>
      definition73AssociatedEpsilonFactor d M epsilon *
        ∫ input : Definition73RealAssociatedVariables d M,
          let history := definition73AtomOutputHistoryMeasurableEquiv hpath presentations
            (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull input)
          (scale ^ Module.finrank ℝ (M.Atom → Definition73LocalPhaseTimeOutput d) *
            profile (scale • definition73FixedBottomLiteralPrintedResidual
              hpath presentations epsilon history.1 history.2)) *
            (definition73FixedBottomPrintedFluxProduct
              hpath presentations epsilon history.1 history.2).toReal * Q input
          ∂definition73RealAssociatedLebesgueVolume d M)
      atTop (𝓝 (schedule.definition73FullRegularAssociatedIntegral
        hfull hpath presentations epsilon Q)) := by
  unfold RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedIntegral
  exact (tendsto_integral_definition73FullRealLiteralResidual_printedFlux_compact
    schedule hfull hpath presentations hd hepsilon Q hQ hcompact
    profile hprofile hprofileCompact hprofileOne).const_mul
      (definition73AssociatedEpsilonFactor d M epsilon)

end

end Boltzmann.Molecule
