module

public import Boltzmann.Molecule.ActualNativeTerminalProfileLimit
public import Boltzmann.Molecule.ActualTerminalDecodedSource

/-!
# Common profile limit on the actual complete-tree original source

The independently defined whole original chain source, ALL original fixed
phases and signed clocks use the literal original all-edge reader. Its
exact tree-complement profile, original printed flux and SAME compact Q
have genuine positive-scale joint L1 and the original residual-Dirac limit.

Source transport and own-source decoder recovery are proved producers,
not hypotheses. Integral transport uses the proved native test L1. No
every-fixed conditional law, rough-indicator limit, terminal canonical
source identity or full legal-operation/P8.18 closure is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalTerminalProfileLimit

open Classical MeasureTheory Filter
open ActualProfileCutTree ActualTerminalResidualImage ActualTerminalScheduleCoordinates
open ActualNativeTerminalProfileLimit ActualTerminalDecodedSource ActualTerminalClassStarSource
open ActualTerminalSourceRecovery ActualTerminalRetainedTransport
open scoped Topology

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {d : ℕ}

local notation "B" => Definition73BottomEndPhaseConfiguration d data.incidence
local notation "R" => data.incidence.Atom → Definition73LocalPhaseTimeOutput d

/-- The SAME normalized profile and original history test have positive-scale
L1 on the genuine original complete-tree source and the common residual-Dirac limit.
Source transport, readback and native L1 are proved producers, not inputs. -/
theorem integrable_and_tendsto_originalTreeProfile
    (tree : CutTree data wf) (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (Q : B × R → ℝ) (hQ : Continuous Q) (hcompact : HasCompactSupport Q)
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
    let history := fun input : H =>
      definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed presentations
        (allEdgeReader tree d input.1.2 input.1.1, input.2)
    let U := TreeResidual tree presentations d
    let kernel := fun (scale : ℝ) (residual : U) =>
      scale ^ Module.finrank ℝ U * profile (scale • residual)
    let integrand := fun (scale : ℝ) (input : H) =>
      kernel scale (projectResidual tree presentations
        (definition73FixedBottomLiteralPrintedResidual wf.linePathWellFormed presentations epsilon
          (history input).1 (history input).2)) *
        (definition73FixedBottomPrintedFluxProduct wf.linePathWellFormed presentations epsilon
          (history input).1 (history input).2).toReal * Q (history input)
    (∀ scale : ℝ, 0 < scale → Integrable (integrand scale) mu) ∧
    Tendsto (fun scale : ℝ => ∫ input : H, integrand scale input ∂mu)
      atTop (𝓝 (∫ bottom : B, ∫ outputs : R, Q (bottom, outputs)
        ∂definition73FixedBottomResidualDiracMeasure wf.linePathWellFormed presentations epsilon bottom)) := by
  intro H mu history U kernel integrand
  let reader : H → B × U :=
    originalHybridCoordinates tree presentations d
  let nativeIntegrand := fun (scale : ℝ) (input : B × U) =>
    kernel scale (reducedResidual tree schedule presentations epsilon input.1 input.2) *
      (definition73FixedBottomPrintedFluxProduct wf.linePathWellFormed presentations epsilon input.1
        (decodedOutputs tree schedule presentations input.1 input.2)).toReal *
      Q (input.1, decodedOutputs tree schedule presentations input.1 input.2)
  have preserving : MeasurePreserving reader mu
      ((volume : Measure B).prod (volume : Measure U)) :=
    measurePreserving_originalHybridCoordinates tree presentations d
  let good := fun block : PhaseBlocks tree d =>
    ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence) (times : Definition73RealAtomTimes data.incidence),
      let originalHistory := definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed presentations
        (allEdgeReader tree d fixed block, times)
      let coordinates := originalHybridCoordinates tree presentations d
        ((block, fixed), times)
      ActualMaskHistoryPacking.decodedHistory schedule wf.linePathWellFormed presentations
        (treeBranchesAtIndex tree schedule presentations) coordinates.1
        (scheduleMeasurableEquiv tree schedule presentations d coordinates.2) =
          originalHistory
  have blockReadback : ∀ᵐ block ∂blockMeasure tree d, good block := by
    filter_upwards [ae_originalBlock_decodedHistory tree schedule presentations d] with block readback
    intro fixed times
    exact (readback fixed times).1
  have jointReadback : ∀ᵐ input ∂mu, good input.1.1 :=
    (Measure.quasiMeasurePreserving_fst
      (μ := (blockMeasure tree d).prod
        (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)))
      (ν := (volume : Measure (Definition73RealAtomTimes data.incidence)))).ae
        ((Measure.quasiMeasurePreserving_fst
          (μ := blockMeasure tree d)
          (ν := (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)))).ae blockReadback)
  have agreement (scale : ℝ) :
      (fun input : H => nativeIntegrand scale (reader input)) =ᵐ[mu] integrand scale := by
    filter_upwards [jointReadback] with input readback
    have historyEquality := readback input.1.2 input.2
    have sameOutputs := congrArg (fun point : B × R => point.2) historyEquality
    change decodedOutputs tree schedule presentations
      (reader input).1 (reader input).2 = (history input).2 at sameOutputs
    have literalHistory : ((reader input).1,
        decodedOutputs tree schedule presentations (reader input).1 (reader input).2) =
          history input := by
      apply Prod.ext
      · rfl
      · exact sameOutputs
    have testEquality := congrArg (fun outputHistory : B × R =>
      kernel scale (projectResidual tree presentations
        (definition73FixedBottomLiteralPrintedResidual wf.linePathWellFormed presentations epsilon
          outputHistory.1 outputHistory.2)) *
        (definition73FixedBottomPrintedFluxProduct wf.linePathWellFormed presentations epsilon
          outputHistory.1 outputHistory.2).toReal * Q outputHistory) literalHistory
    change nativeIntegrand scale (reader input) = integrand scale input at testEquality
    exact testEquality
  obtain ⟨nativeFacts, _nativeIteratedLimit, nativeLimit⟩ :=
    integrable_and_tendsto_native_treeProfile tree schedule presentations
      hd hepsilon Q hQ hcompact profile hprofile hprofileCompact hprofileOne
  have nativeIntegrable (scale : ℝ) (positive : 0 < scale) :
      Integrable (nativeIntegrand scale) ((volume : Measure B).prod (volume : Measure U)) :=
    (nativeFacts scale positive).1
  have originalIntegrable (scale : ℝ) (positive : 0 < scale) :
      Integrable (integrand scale) mu :=
    (preserving.integrable_comp_of_integrable (nativeIntegrable scale positive)).congr
      (agreement scale)
  have integralEquality (scale : ℝ) (positive : 0 < scale) :
      (∫ input : H, integrand scale input ∂mu) =
        ∫ input : B × U, nativeIntegrand scale input
          ∂((volume : Measure B).prod (volume : Measure U)) := by
    have measurableNative : AEStronglyMeasurable (nativeIntegrand scale) (Measure.map reader mu) := by
      rw [preserving.map_eq]
      exact (nativeIntegrable scale positive).aestronglyMeasurable
    have mapped := integral_map preserving.measurable.aemeasurable measurableNative
    rw [preserving.map_eq] at mapped
    exact (integral_congr_ae (agreement scale)).symm.trans mapped.symm
  refine ⟨originalIntegrable, ?_⟩
  have eventuallyEqual :
      (fun scale : ℝ => ∫ input : H, integrand scale input ∂mu) =ᶠ[atTop]
      (fun scale : ℝ => ∫ input : B × U, nativeIntegrand scale input
        ∂((volume : Measure B).prod (volume : Measure U))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with scale positive
    exact integralEquality scale positive
  exact (tendsto_congr' eventuallyEqual).mpr nativeLimit

end

end Boltzmann.Molecule.OriginalTerminalProfileLimit
