module

public import Boltzmann.Molecule.Definition73NonfullFixedJointVolume
public import Boltzmann.Molecule.Definition73NonfullScaledProfileIdentity
public import Boltzmann.Molecule.Definition73JointCompactResidualApproximation
public import Boltzmann.Molecule.Definition73AtomOutputHistoryVolume

/-!
# Mixed-fixed joint profile limits in the original coordinates

Definition 7.3(4), Remark 7.4 and Remark 8.15: all original fixed parameters
are retained and paired with the SAME continuous compact joint test.
Ordinary fixed-parameter volume is used only on the approximating side.
The limit is the independently defined nonfull regular JOINT measure,
not a density over fixed-parameter volume or a pointwise conditional law.

Actual volume charts and the existing history residual approximation
derive both L1 and the limit. No fullness, fixed orientation, all-C,
source factorization, inner-L1 or limit-exchange premise is added.
The limit retains positive dimension/epsilon and compact test/profile scope;
unrestricted Delta and the physical indicator remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NonfullJointProfileLimit

open Classical MeasureTheory Filter
open NonfullFixedCoordinateTransfer NonfullFixedJointVolume
open NonfullScaledProfileIdentity
open scoped Topology

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private theorem historyVolume (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) :
    MeasurePreserving
      ((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)).symm.trans
        (definition73AtomOutputHistoryMeasurableEquiv hpath presentations))
      ((definition73RealAssociatedLebesgueVolume d M).prod
        (volume : Measure (Definition73FixedPhaseConfiguration d M)))
      ((volume : Measure (Definition73BottomEndPhaseConfiguration d M)).prod
        (Measure.pi fun _ : M.Atom =>
          (volume : Measure (Definition73LocalPhaseTimeOutput d)))) :=
  (measurePreserving_definition73AtomOutputHistoryMeasurableEquiv
    (d := d) hpath presentations).comp
      (measurePreserving_nonfullFixedCoordinateMeasurableEquiv_symm d M)

/-- Original star/time AND retained fixed-parameter ordinary-volume L1 is
derived from actual history L1. This does not assert every fixed slice is L1. -/
theorem integrable_scaledProfileFluxProduct_nonfull_joint
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon)
    (Q : Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
    (profiles : M.Atom → Definition73LocalPhaseTimeOutput d → ℝ)
    (nonnegative : ∀ atom point, 0 ≤ profiles atom point)
    (unitMass : ∀ atom, ∫ point, profiles atom point = 1)
    {scale : ℝ} (positiveScale : 0 < scale) :
    Integrable (fun input => Q input *
      (definition73AllEdgeProfileFluxProduct presentations epsilon
        (definition73ScaledLocalResidualProfiles profiles scale)
        (definition73GlueFixedPhase d M input.2 input.1.1, input.1.2)).toReal)
      ((definition73RealAssociatedLebesgueVolume d M).prod
        (volume : Measure (Definition73FixedPhaseConfiguration d M))) := by
  let fixedChart := nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)
  let historyChart := definition73AtomOutputHistoryMeasurableEquiv (d := d) hpath presentations
  let test := fun history : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d) =>
    Q (fixedChart (historyChart.symm history))
  have testContinuous : Continuous test :=
    continuous_definition73HistoryPullback hpath presentations
      (continuousQ.comp continuous_nonfullFixedCoordinateMeasurableEquiv)
  have testCompact : HasCompactSupport test :=
    hasCompactSupport_definition73HistoryPullback hpath presentations
      (hasCompactSupport_nonfullFixedCoordinatePullback compactQ)
  have joint := integrable_definition73LiteralResidual_scaledPrintedFlux_joint
    schedule hpath presentations positive test testContinuous testCompact
    (definition73ProductResidualProfile profiles)
    (definition73ProductResidualProfile_nonneg profiles nonnegative)
    (integral_definition73ProductResidualProfile_eq_one profiles unitMass) scale positiveScale
  have pull := (historyVolume hpath presentations).integrable_comp_of_integrable joint
  apply pull.congr
  exact Filter.Eventually.of_forall fun input =>
    (scaledProfileFluxProduct_nonfull_test_eq hpath presentations epsilon profiles
      nonnegative positiveScale Q input).symm

/-- Compact joint tests of arbitrary mixed fixed ends converge to the
existing nonfull native regular joint source. The WHOLE limit is transferred
through exact measure-preserving charts; no inner limit is exchanged. -/
theorem tendsto_integral_scaledProfileFluxProduct_nonfull_joint_compact
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Q : Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
    (profiles : M.Atom → Definition73LocalPhaseTimeOutput d → ℝ)
    (nonnegative : ∀ atom point, 0 ≤ profiles atom point)
    (compactProfiles : ∀ atom, HasCompactSupport (profiles atom))
    (unitMass : ∀ atom, ∫ point, profiles atom point = 1) :
    Tendsto (fun scale : ℝ =>
      ∫ input, Q input *
        (definition73AllEdgeProfileFluxProduct presentations epsilon
          (definition73ScaledLocalResidualProfiles profiles scale)
          (definition73GlueFixedPhase d M input.2 input.1.1, input.1.2)).toReal
        ∂((definition73RealAssociatedLebesgueVolume d M).prod
          (volume : Measure (Definition73FixedPhaseConfiguration d M))))
      atTop (𝓝 (∫ input, Q input
        ∂nonfullFixedRegularJointMeasure schedule presentations epsilon)) := by
  let fixedChart := nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)
  let historyChart := definition73AtomOutputHistoryMeasurableEquiv (d := d) hpath presentations
  let chart := fixedChart.symm.trans historyChart
  let test := fun history : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d) =>
    Q (fixedChart (historyChart.symm history))
  let density := fun (scale : ℝ)
      (history : Definition73BottomEndPhaseConfiguration d M ×
        (M.Atom → Definition73LocalPhaseTimeOutput d)) =>
    (scale ^ Module.finrank ℝ (M.Atom → Definition73LocalPhaseTimeOutput d) *
      definition73ProductResidualProfile profiles
        (scale • definition73FixedBottomLiteralPrintedResidual
          hpath presentations epsilon history.1 history.2)) *
      (definition73FixedBottomPrintedFluxProduct
        hpath presentations epsilon history.1 history.2).toReal * test history
  have original := tendsto_integral_definition73JointLiteralResidual_printedFlux_compact
    schedule hpath presentations hd positive test
    (continuous_definition73HistoryPullback hpath presentations
      (continuousQ.comp continuous_nonfullFixedCoordinateMeasurableEquiv))
    (hasCompactSupport_definition73HistoryPullback hpath presentations
      (hasCompactSupport_nonfullFixedCoordinatePullback compactQ))
    (definition73ProductResidualProfile profiles)
    (definition73ProductResidualProfile_nonneg profiles nonnegative)
    (hasCompactSupport_definition73ProductResidualProfile profiles compactProfiles)
    (integral_definition73ProductResidualProfile_eq_one profiles unitMass)
  have target := integral_nonfullFixedRegularJointMeasure_compact
    schedule hpath presentations epsilon Q continuousQ compactQ
  change (∫ input, Q input ∂nonfullFixedRegularJointMeasure schedule presentations epsilon) =
    ∫ bottom : Definition73BottomEndPhaseConfiguration d M,
      ∫ outputs, test (bottom, outputs)
        ∂definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom at target
  rw [← target] at original
  apply original.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with scale positiveScale
  calc
    _ = ∫ input, density scale (chart input)
        ∂((definition73RealAssociatedLebesgueVolume d M).prod
          (volume : Measure (Definition73FixedPhaseConfiguration d M))) :=
      ((historyVolume hpath presentations).integral_comp' (density scale)).symm
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun input =>
        (scaledProfileFluxProduct_nonfull_test_eq hpath presentations epsilon profiles
          nonnegative positiveScale Q input).symm

end
end Boltzmann.Molecule.NonfullJointProfileLimit
