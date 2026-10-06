module

public import Boltzmann.Molecule.ActualComplementPrintedFluxTransport
public import Boltzmann.Molecule.ActualJointComplementPrintedFluxTransport
public import Boltzmann.Molecule.ActualResidualSliceJointLimit

/-!
# Native complementary profile approximation with the original printed flux

Locked source: Definition 7.3, Remark 7.4 and Proposition 7.5, printed
pp.64--67; Proposition 8.14 and Remark 8.15, printed pp.72--74.

The SAME continuous compact Q and SAME nonnegative compact unit-mass
profile are used on the actual complementary carrier. The scaled profile
is evaluated at the literal reduced residual of the actual decoded output;
the original printed flux and all original signed clocks remain intact.

The proved joint printed-flux integrability equivalence transfers genuine
joint L1 from the inverse-slice approximation. The separate fixed-bottom
equivalence supplies EVERY-bottom L1. Fubini is then applied to the actual
joint L1 function, not inferred from an equality of iterated integrals.
Both real-atTop limits follow from exact same-profile transport.

No profile measurability, input L1, inverse continuity, source transport or
domination premise is added. Positive dimension and epsilon are exactly
the existing approximation scope. Empty components and every bottom tuple
are retained. The conclusion concerns native complementary coordinates,
not the original hybrid vector reader, a physical Q or a full Delta law.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNativeComplementProfileLimit

open Classical MeasureTheory Set Filter
open ActualConsumedResidualSlice ActualComplementHistoryCoordinates
open ActualComplementResidualImage ActualComplementPrintedFluxTransport
open ActualJointComplementPrintedFluxTransport
open scoped Topology

noncomputable section

variable {M : RawIncidence} {d : ℕ}

local notation "B" => Definition73BottomEndPhaseConfiguration d M
local notation "R" => M.Atom → Definition73LocalPhaseTimeOutput d

/-- Actual decoded-output printed-flux L1, genuine Fubini, and the common
real-scale profile limit use the SAME original Q and complement profile.
The limiting pairing is the existing original-bottom residual-Dirac one. -/
theorem integrable_and_tendsto_native_complementProfile
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (Q : B × R → ℝ) (hQ : Continuous Q) (hcompact : HasCompactSupport Q)
    (profile : ComplementResidual hpath presentations selection d → ℝ)
    (hprofile : ∀ residual, 0 ≤ profile residual)
    (hprofileCompact : HasCompactSupport profile)
    (hprofileOne : ∫ residual : ComplementResidual hpath presentations selection d,
      profile residual ∂volume = 1) :
    let C := ComplementResidual hpath presentations selection d
    let kernel := fun (scale : ℝ) (residual : C) =>
      scale ^ Module.finrank ℝ C * profile (scale • residual)
    let integrand := fun (scale : ℝ) (input : B × C) =>
      kernel scale (reducedResidual schedule hpath presentations selection epsilon input.1 input.2) *
        (definition73FixedBottomPrintedFluxProduct hpath presentations epsilon input.1
          (decodedOutputs schedule hpath presentations selection input.1 input.2)).toReal *
        Q (input.1, decodedOutputs schedule hpath presentations selection input.1 input.2)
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
        ∂definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom)) ∧
    Tendsto (fun scale : ℝ => ∫ input : B × C, integrand scale input
      ∂((volume : Measure B).prod (volume : Measure C)))
      atTop (𝓝 (∫ bottom : B, ∫ outputs : R, Q (bottom, outputs)
        ∂definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom)) := by
  intro C kernel integrand
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by infer_instance
  letI : SigmaFinite (volume : Measure B) := by infer_instance
  letI : SigmaFinite (volume : Measure C) := by infer_instance
  let sliceTest := fun (bottom : B) (residual : C) =>
    definition73FixedBottomLiteralResidualCompactTest
      schedule hpath presentations epsilon bottom (fun outputs => Q (bottom, outputs))
      (insertConsumedZero hpath presentations selection residual)
  let sliceIntegrand := fun (scale : ℝ) (input : B × C) =>
    kernel scale input.2 * sliceTest input.1 input.2
  have jointTransport (scale : ℝ) :
      (∫ input : B × C, integrand scale input
        ∂((volume : Measure B).prod (volume : Measure C))) =
        (∫ input : B × C, sliceIntegrand scale input
          ∂((volume : Measure B).prod (volume : Measure C))) ∧
      (Integrable (integrand scale) ((volume : Measure B).prod (volume : Measure C)) ↔
        Integrable (sliceIntegrand scale) ((volume : Measure B).prod (volume : Measure C))) :=
    integral_and_integrable_joint_complement_printedFlux
      schedule hpath presentations selection hepsilon Q
      (fun input : B × C => kernel scale input.2)
  have fiberTransport (scale : ℝ) (bottom : B) :
      (∫ coordinates : C, integrand scale (bottom, coordinates) ∂volume) =
        (∫ residual : C, sliceIntegrand scale (bottom, residual) ∂volume) ∧
      (Integrable (fun coordinates : C => integrand scale (bottom, coordinates)) volume ↔
        Integrable (fun residual : C => sliceIntegrand scale (bottom, residual)) volume) :=
    integral_and_integrable_complement_printedFlux schedule hpath presentations selection hepsilon
      bottom (fun outputs => Q (bottom, outputs)) (kernel scale)
  obtain ⟨sliceFacts, sliceIteratedLimit, sliceJointLimit⟩ :=
    ActualResidualSliceJointLimit.integrable_and_tendsto_joint_complementResidual
      schedule hpath presentations selection hd hepsilon Q hQ hcompact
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

end Boltzmann.Molecule.ActualNativeComplementProfileLimit
