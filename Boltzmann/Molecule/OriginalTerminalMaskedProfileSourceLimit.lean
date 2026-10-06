module

public import Boltzmann.Molecule.OriginalTerminalRegularSourceLimit
public import Boltzmann.Molecule.ActualTerminalProductProfile

/-!
# Actual tree-masked local profiles target the original regular joint source

Locked paper: Definition 7.3 / Proposition 7.5, pp. 64--67, and
Proposition 8.14 / Remark 8.15 / Proposition 8.18, pp. 72--74.
The public integrand is the literal original profile-flux product masked
by the ACTUAL complete-tree consumed coordinates. Every unconsumed vector
profile has its exact phase-dimensional real dilation; every original
radial profile remains once, with one-dimensional dilation.

The SAME original all-edge compact Q is evaluated on the genuine whole
original chain/fixed/clock source. The constructed native tensor profile
derives nonnegativity, compact support and unit mass from LOCAL profiles.
Its proved pointwise factor identity then identifies the literal masked
integrand, without any source, contact or diagonal hypothesis.

C1976 supplies positive-scale L1 and both original scheduled regular-joint
and nonfull retained-fixed joint targets. No local profile measurability
or continuity premise, independent fixed-end conditional measure, omitted
empty component, unsigned clock replacement or rough-test limit is added.
Associated-epsilon normalization and full P8.18 domination are separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalTerminalMaskedProfileSourceLimit

open Classical MeasureTheory Filter
open ActualProfileCutTree ActualTreeConsumedMasks ActualTerminalResidualImage
open ActualMaskedBranchRemainder
open ActualTerminalProductProfile
open OriginalTerminalRegularSourceLimit NonfullFixedCoordinateTransfer
open MaskedVectorRemainder
open ActualTerminalClassStarSource ActualTerminalScheduleCoordinates
open scoped Topology

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {d : ℕ}

/-- Positive-scale L1 and the common real-atTop limit for the literal
original scaled masked profile-flux product times the SAME compact Q.
All global profile data are derived from the local profile hypotheses. -/
theorem integrable_and_tendsto_originalTreeMaskedProfile_regularSource
    (tree : CutTree data wf) (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Continuous Q) (hcompact : HasCompactSupport Q)
    (vectorProfiles : data.incidence.Atom → Bool → PhasePoint d → ℝ)
    (radialProfiles : data.incidence.Atom → ℝ → ℝ)
    (vectorNonnegative : ∀ atom branch point, 0 ≤ vectorProfiles atom branch point)
    (radialNonnegative : ∀ atom radius, 0 ≤ radialProfiles atom radius)
    (vectorCompact : ∀ atom branch, HasCompactSupport (vectorProfiles atom branch))
    (radialCompact : ∀ atom, HasCompactSupport (radialProfiles atom))
    (vectorMass : ∀ atom branch, ∫ point : PhasePoint d, vectorProfiles atom branch point = 1)
    (radialMass : ∀ atom, ∫ radius : ℝ, radialProfiles atom radius = 1) :
    let H := (PhaseBlocks tree d ×
      Definition73FixedPhaseConfiguration d data.incidence) × Definition73RealAtomTimes data.incidence
    let mu : Measure H := ((blockMeasure tree d).prod
      (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))).prod
        (volume : Measure (Definition73RealAtomTimes data.incidence))
    let state := fun input : H =>
      (allEdgeReader tree d input.1.2 input.1.1, input.2)
    let integrand := fun (scale : ℝ) (input : H) =>
      (definition73AllEdgeProfileFluxProduct presentations epsilon
        (maskedResidualProfiles (treeConsumedMask tree presentations)
          (fun atom branch point => ENNReal.ofReal
            (scale ^ Module.finrank ℝ (PhasePoint d) * vectorProfiles atom branch (scale • point)))
          (fun atom radius => ENNReal.ofReal (scale * radialProfiles atom (scale * radius))))
        (state input)).toReal * Q (state input)
    (∀ scale : ℝ, 0 < scale → Integrable (integrand scale) mu) ∧
    Tendsto (fun scale : ℝ => ∫ input : H, integrand scale input ∂mu)
      atTop (𝓝 (∫ originalState, Q originalState
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon)) ∧
    Tendsto (fun scale : ℝ => ∫ input : H, integrand scale input ∂mu)
      atTop (𝓝 (∫ input : Definition73RealAssociatedVariables d data.incidence ×
          Definition73FixedPhaseConfiguration d data.incidence,
        Q ((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := data.incidence)).symm input)
          ∂nonfullFixedRegularJointMeasure schedule presentations epsilon)) := by
  intro H mu state integrand
  let U := {coordinate : data.incidence.Atom × Bool //
    coordinate ∉ treeConsumedMask tree presentations}
  let C := TreeResidual tree presentations d
  let vectors : U → PhasePoint d → ℝ := fun coordinate =>
    vectorProfiles coordinate.val.1 coordinate.val.2
  let profile : C → ℝ := productProfile tree presentations vectors radialProfiles
  have profileNonnegative : ∀ residual, 0 ≤ profile residual :=
    productProfile_nonneg tree presentations vectors radialProfiles
      (fun coordinate point => vectorNonnegative coordinate.val.1 coordinate.val.2 point)
      radialNonnegative
  have profileCompact : HasCompactSupport profile :=
    hasCompactSupport_productProfile tree presentations vectors radialProfiles
      (fun coordinate => vectorCompact coordinate.val.1 coordinate.val.2) radialCompact
  have profileMass : ∫ residual : C, profile residual ∂volume = 1 :=
    integral_productProfile_eq_one tree presentations vectors radialProfiles
      (fun coordinate => vectorMass coordinate.val.1 coordinate.val.2) radialMass
  let history := fun input : H =>
    definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed presentations (state input)
  let nativeIntegrand := fun (scale : ℝ) (input : H) =>
    (scale ^ Module.finrank ℝ C * profile (scale • projectResidual tree presentations
      (definition73FixedBottomLiteralPrintedResidual wf.linePathWellFormed presentations epsilon
        (history input).1 (history input).2))) *
      (definition73FixedBottomPrintedFluxProduct wf.linePathWellFormed presentations epsilon
        (history input).1 (history input).2).toReal * Q (state input)
  obtain ⟨nativeIntegrable, regularLimit, nonfullLimit⟩ :=
    integrable_and_tendsto_originalTree_regularSource tree schedule presentations
      hd hepsilon Q hQ hcompact profile profileNonnegative profileCompact profileMass
  have agreement (scale : ℝ) (positive : 0 < scale) :
      integrand scale = nativeIntegrand scale := by
    funext input
    change (definition73AllEdgeProfileFluxProduct presentations epsilon
      (maskedResidualProfiles (treeConsumedMask tree presentations)
        (fun atom branch point => ENNReal.ofReal
          (scale ^ Module.finrank ℝ (PhasePoint d) * vectorProfiles atom branch (scale • point)))
        (fun atom radius => ENNReal.ofReal (scale * radialProfiles atom (scale * radius))))
      (state input)).toReal * Q (state input) =
      (scale ^ Module.finrank ℝ C * profile (scale • projectResidual tree presentations
        (definition73FixedBottomLiteralPrintedResidual wf.linePathWellFormed presentations epsilon
          (definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed presentations (state input)).1
          (definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed presentations (state input)).2))) *
        (definition73FixedBottomPrintedFluxProduct wf.linePathWellFormed presentations epsilon
          (definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed presentations (state input)).1
          (definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed presentations (state input)).2).toReal *
          Q (state input)
    rw [scaled_maskedProfileFlux_eq_productProfile tree presentations
      vectorProfiles radialProfiles vectorNonnegative radialNonnegative scale positive epsilon,
      definition73FixedBottomLiteralPrintedResidual_history_eq,
      definition73FixedBottomPrintedFluxProduct_history_eq]
  have eventuallyEqual :
      (fun scale : ℝ => ∫ input : H, integrand scale input ∂mu) =ᶠ[atTop]
      (fun scale : ℝ => ∫ input : H, nativeIntegrand scale input ∂mu) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with scale positive
    rw [agreement scale positive]
  refine ⟨?_, (tendsto_congr' eventuallyEqual).mpr regularLimit,
    (tendsto_congr' eventuallyEqual).mpr nonfullLimit⟩
  intro scale positive
  rw [agreement scale positive]
  exact nativeIntegrable scale positive

end

end Boltzmann.Molecule.OriginalTerminalMaskedProfileSourceLimit
