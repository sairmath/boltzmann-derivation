module

public import Boltzmann.Molecule.OriginalTerminalProfileLimit
public import Boltzmann.Molecule.Definition73NonfullFixedCoordinateTransfer

/-!
# Actual complete-tree profiles target the original regular joint source

Locked paper: Definition 7.3 / Proposition 7.5, printed pp. 64--67;
Proposition 8.14 / Remark 8.15 and Proposition 8.18, pp. 72--74.
The SAME original all-edge compact continuous test pulls back through the
existing genuine history homeomorphism. C1973's actual complete-tree
source theorem supplies positive-scale L1 and the common profile limit.

The target is the original scheduled regular joint measure and,
equivalently, its exact nonfull star/time plus ALL-original-fixed
pushforward. No independent fixed-parameter product replaces that target.
All original chain blocks, empty ends and signed clocks are retained.

No new source, decoder-recovery, L1 or limit premise is supplied. Positive
dimension and epsilon and the compact native unit-mass profile keep their
existing scope. This does not assert rough-test convergence, physical
acceptance, every-fixed classical kernels or full P8.18 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalTerminalRegularSourceLimit

open Classical MeasureTheory Filter
open ActualProfileCutTree ActualTerminalResidualImage OriginalTerminalProfileLimit
open ActualTerminalScheduleCoordinates
open NonfullFixedCoordinateTransfer
open ActualTerminalClassStarSource
open scoped Topology

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {d : ℕ}

/-- Positive-scale original-tree L1 and the common profile limit target
the SAME original regular joint source, equivalently its exact nonfull
star/time and retained-fixed coordinates. No source equality is assumed. -/
theorem integrable_and_tendsto_originalTree_regularSource
    (tree : CutTree data wf) (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Continuous Q) (hcompact : HasCompactSupport Q)
    (profile : TreeResidual tree presentations d → ℝ)
    (hprofile : ∀ residual, 0 ≤ profile residual)
    (hprofileCompact : HasCompactSupport profile)
    (hprofileOne : ∫ residual : TreeResidual tree presentations d,
      profile residual ∂volume = 1) :
    let H := (PhaseBlocks tree d ×
      Definition73FixedPhaseConfiguration d data.incidence) × Definition73RealAtomTimes data.incidence
    let mu : Measure H := ((blockMeasure tree d).prod
      (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))).prod
        (volume : Measure (Definition73RealAtomTimes data.incidence))
    let state := fun input : H =>
      (allEdgeReader tree d input.1.2 input.1.1, input.2)
    let history := fun input : H =>
      definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed presentations (state input)
    let C := TreeResidual tree presentations d
    let kernel := fun (scale : ℝ) (residual : C) =>
      scale ^ Module.finrank ℝ C * profile (scale • residual)
    let integrand := fun (scale : ℝ) (input : H) =>
      kernel scale (projectResidual tree presentations
        (definition73FixedBottomLiteralPrintedResidual wf.linePathWellFormed presentations epsilon
          (history input).1 (history input).2)) *
        (definition73FixedBottomPrintedFluxProduct wf.linePathWellFormed presentations epsilon
          (history input).1 (history input).2).toReal * Q (state input)
    (∀ scale : ℝ, 0 < scale → Integrable (integrand scale) mu) ∧
    Tendsto (fun scale : ℝ => ∫ input : H, integrand scale input ∂mu)
      atTop (𝓝 (∫ originalState, Q originalState
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon)) ∧
    Tendsto (fun scale : ℝ => ∫ input : H, integrand scale input ∂mu)
      atTop (𝓝 (∫ input : Definition73RealAssociatedVariables d data.incidence ×
          Definition73FixedPhaseConfiguration d data.incidence,
        Q ((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := data.incidence)).symm input)
          ∂nonfullFixedRegularJointMeasure schedule presentations epsilon)) := by
  intro H mu state history C kernel integrand
  let historyTest := fun input : Definition73BottomEndPhaseConfiguration d data.incidence ×
      (data.incidence.Atom → Definition73LocalPhaseTimeOutput d) =>
    Q ((definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed presentations).symm input)
  have continuousHistory : Continuous historyTest :=
    continuous_definition73HistoryPullback wf.linePathWellFormed presentations hQ
  have compactHistory : HasCompactSupport historyTest :=
    hasCompactSupport_definition73HistoryPullback wf.linePathWellFormed presentations hcompact
  have hybrid :
      (∀ scale : ℝ, 0 < scale → Integrable (integrand scale) mu) ∧
      Tendsto (fun scale : ℝ => ∫ input : H, integrand scale input ∂mu)
        atTop (𝓝 (∫ bottom : Definition73BottomEndPhaseConfiguration d data.incidence,
          ∫ outputs : data.incidence.Atom → Definition73LocalPhaseTimeOutput d,
            historyTest (bottom, outputs)
              ∂definition73FixedBottomResidualDiracMeasure wf.linePathWellFormed presentations epsilon bottom)) := by
    have result := integrable_and_tendsto_originalTreeProfile
      tree schedule presentations hd hepsilon historyTest
        continuousHistory compactHistory profile hprofile hprofileCompact hprofileOne
    simpa only [historyTest, MeasurableEquiv.symm_apply_apply] using result
  have regularTarget :
      (∫ originalState, Q originalState
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫ bottom : Definition73BottomEndPhaseConfiguration d data.incidence,
        ∫ outputs : data.incidence.Atom → Definition73LocalPhaseTimeOutput d,
          historyTest (bottom, outputs)
            ∂definition73FixedBottomResidualDiracMeasure wf.linePathWellFormed presentations epsilon bottom :=
    integral_definition73ScheduledRegularJointMeasure_compact
      schedule wf.linePathWellFormed presentations epsilon Q hQ hcompact
  have continuousNonfull : Continuous (fun input : Definition73RealAssociatedVariables d data.incidence ×
      Definition73FixedPhaseConfiguration d data.incidence =>
        Q ((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := data.incidence)).symm input)) :=
    hQ.comp continuous_nonfullFixedCoordinateMeasurableEquiv_symm
  have compactNonfull : HasCompactSupport (fun input : Definition73RealAssociatedVariables d data.incidence ×
      Definition73FixedPhaseConfiguration d data.incidence =>
        Q ((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := data.incidence)).symm input)) :=
    hcompact.comp_homeomorph (nonfullFixedCoordinateHomeomorph (d := d) (M := data.incidence)).symm
  have nonfullTarget :
      (∫ input : Definition73RealAssociatedVariables d data.incidence × Definition73FixedPhaseConfiguration d data.incidence,
        Q ((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := data.incidence)).symm input)
          ∂nonfullFixedRegularJointMeasure schedule presentations epsilon) =
      ∫ bottom : Definition73BottomEndPhaseConfiguration d data.incidence,
        ∫ outputs : data.incidence.Atom → Definition73LocalPhaseTimeOutput d,
          historyTest (bottom, outputs)
            ∂definition73FixedBottomResidualDiracMeasure wf.linePathWellFormed presentations epsilon bottom := by
    have result := integral_nonfullFixedRegularJointMeasure_compact
      schedule wf.linePathWellFormed presentations epsilon
      (fun input => Q ((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := data.incidence)).symm input))
      continuousNonfull compactNonfull
    simpa only [MeasurableEquiv.symm_apply_apply] using result
  refine ⟨hybrid.1, ?_, ?_⟩
  · rw [regularTarget]
    exact hybrid.2
  · rw [nonfullTarget]
    exact hybrid.2

end

end Boltzmann.Molecule.OriginalTerminalRegularSourceLimit
