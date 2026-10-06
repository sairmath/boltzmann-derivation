module

public import Boltzmann.Molecule.ActualTerminalPrintedFluxTransport
public import Boltzmann.Molecule.ActualJointTerminalPrintedFluxTransport
public import Boltzmann.Molecule.ActualTerminalResidualSliceLimit

/-!
# Actual complete-tree native profile consumer

The SAME continuous compact original Q and nonnegative compact unit-mass
profile use the exact tree-mask complement, all bottom labels and signed
clocks. Joint printed-flux integrability equivalence transfers proved
joint L1; then Fubini and the original real-scale profile limit apply.
No L1, source, domination or convergence premise is introduced.

This supplies the original-source profile consumer, not rough-indicator
convergence, native terminal kernel alignment or complete P8.18 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNativeTerminalProfileLimit

open Classical MeasureTheory Set Filter
open ActualProfileCutTree ActualTerminalScheduleCoordinates ActualTerminalResidualImage ActualTerminalPrintedFluxTransport
open ActualJointTerminalPrintedFluxTransport
open scoped Topology

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {d : ℕ}

local notation "B" => Definition73BottomEndPhaseConfiguration d data.incidence
local notation "R" => data.incidence.Atom → Definition73LocalPhaseTimeOutput d

/-- Actual decoded-output printed-flux L1, genuine Fubini, and the common
real-scale profile limit use the SAME original Q and complement profile.
The limiting pairing is the existing original-bottom residual-Dirac one. -/
theorem integrable_and_tendsto_native_treeProfile
    (tree : CutTree data wf) (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (Q : B × R → ℝ) (hQ : Continuous Q) (hcompact : HasCompactSupport Q)
    (profile : TreeResidual tree presentations d → ℝ)
    (hprofile : ∀ residual, 0 ≤ profile residual)
    (hprofileCompact : HasCompactSupport profile)
    (hprofileOne : ∫ residual : TreeResidual tree presentations d,
      profile residual ∂volume = 1) :
    let C := TreeResidual tree presentations d
    let kernel := fun (scale : ℝ) (residual : C) =>
      scale ^ Module.finrank ℝ C * profile (scale • residual)
    let integrand := fun (scale : ℝ) (input : B × C) =>
      kernel scale (reducedResidual tree schedule presentations epsilon input.1 input.2) *
        (definition73FixedBottomPrintedFluxProduct wf.linePathWellFormed presentations epsilon input.1
          (decodedOutputs tree schedule presentations input.1 input.2)).toReal *
        Q (input.1, decodedOutputs tree schedule presentations input.1 input.2)
    (∀ scale : ℝ, 0 < scale →
      Integrable (integrand scale) ((volume : Measure B).prod (volume : Measure C)) ∧
      (∀ bottom : B, Integrable (fun coordinates : C => integrand scale (bottom, coordinates))
        (volume : Measure C)) ∧
      Integrable (fun bottom : B => ∫ coordinates : C,
        integrand scale (bottom, coordinates) ∂volume) (volume : Measure B) ∧
      (∫ input : B × C, integrand scale input
        ∂((volume : Measure B).prod (volume : Measure C))) =
          ∫ bottom : B, ∫ coordinates : C, integrand scale (bottom, coordinates) ∂volume) ∧
    Tendsto (fun scale : ℝ =>
      ∫ bottom : B, ∫ coordinates : C, integrand scale (bottom, coordinates) ∂volume)
      atTop (𝓝 (∫ bottom : B, ∫ outputs : R, Q (bottom, outputs)
        ∂definition73FixedBottomResidualDiracMeasure wf.linePathWellFormed presentations epsilon bottom)) ∧
    Tendsto (fun scale : ℝ => ∫ input : B × C, integrand scale input
      ∂((volume : Measure B).prod (volume : Measure C)))
      atTop (𝓝 (∫ bottom : B, ∫ outputs : R, Q (bottom, outputs)
        ∂definition73FixedBottomResidualDiracMeasure wf.linePathWellFormed presentations epsilon bottom)) := by
  intro C kernel integrand
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by infer_instance
  letI : SigmaFinite (volume : Measure B) := by infer_instance
  letI : SigmaFinite (volume : Measure C) := by infer_instance
  let sliceTest := fun (bottom : B) (residual : C) =>
    definition73FixedBottomLiteralResidualCompactTest
      schedule wf.linePathWellFormed presentations epsilon bottom (fun outputs => Q (bottom, outputs))
      (insertConsumedZero tree presentations residual)
  let sliceIntegrand := fun (scale : ℝ) (input : B × C) =>
    kernel scale input.2 * sliceTest input.1 input.2
  have jointTransport (scale : ℝ) :
      (∫ input : B × C, integrand scale input
        ∂((volume : Measure B).prod (volume : Measure C))) =
        (∫ input : B × C, sliceIntegrand scale input
          ∂((volume : Measure B).prod (volume : Measure C))) ∧
      (Integrable (integrand scale) ((volume : Measure B).prod (volume : Measure C)) ↔
        Integrable (sliceIntegrand scale) ((volume : Measure B).prod (volume : Measure C))) :=
    integral_and_integrable_joint_tree_printedFlux
      tree schedule presentations hepsilon Q
      (fun input : B × C => kernel scale input.2)
  have fiberTransport (scale : ℝ) (bottom : B) :
      (∫ coordinates : C, integrand scale (bottom, coordinates) ∂volume) =
        (∫ residual : C, sliceIntegrand scale (bottom, residual) ∂volume) ∧
      (Integrable (fun coordinates : C => integrand scale (bottom, coordinates)) volume ↔
        Integrable (fun residual : C => sliceIntegrand scale (bottom, residual)) volume) :=
    integral_and_integrable_tree_printedFlux tree schedule presentations hepsilon
      bottom (fun outputs => Q (bottom, outputs)) (kernel scale)
  obtain ⟨sliceFacts, sliceIteratedLimit, sliceJointLimit⟩ :=
    ActualTerminalResidualSliceLimit.integrable_and_tendsto_joint_treeResidual
      tree schedule presentations hd hepsilon Q hQ hcompact
        profile hprofile hprofileCompact hprofileOne
  have jointIntegrable (scale : ℝ) (positive : 0 < scale) :
      Integrable (integrand scale) ((volume : Measure B).prod (volume : Measure C)) :=
    (jointTransport scale).2.mpr (sliceFacts scale positive).1
  refine ⟨?_, ?_, ?_⟩
  · intro scale positive
    exact ⟨jointIntegrable scale positive,
      fun bottom => (fiberTransport scale bottom).2.mpr ((sliceFacts scale positive).2.1 bottom),
      (jointIntegrable scale positive).integral_prod_left,
      integral_prod (integrand scale) (jointIntegrable scale positive)⟩
  · have agreement :
        (fun scale : ℝ => ∫ bottom : B, ∫ coordinates : C,
          integrand scale (bottom, coordinates) ∂volume) =ᶠ[atTop]
        (fun scale : ℝ => ∫ bottom : B, ∫ residual : C,
          sliceIntegrand scale (bottom, residual) ∂volume) := by
      apply Filter.Eventually.of_forall
      intro scale
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun bottom => (fiberTransport scale bottom).1
    exact (tendsto_congr' agreement).mpr sliceIteratedLimit
  · have agreement :
        (fun scale : ℝ => ∫ input : B × C, integrand scale input
          ∂((volume : Measure B).prod (volume : Measure C))) =ᶠ[atTop]
        (fun scale : ℝ => ∫ input : B × C, sliceIntegrand scale input
          ∂((volume : Measure B).prod (volume : Measure C))) :=
      Filter.Eventually.of_forall fun scale => (jointTransport scale).1
    exact (tendsto_congr' agreement).mpr sliceJointLimit

end

end Boltzmann.Molecule.ActualNativeTerminalProfileLimit
