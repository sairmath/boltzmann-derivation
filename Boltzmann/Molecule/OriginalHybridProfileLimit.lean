module

public import Boltzmann.Molecule.ActualNativeComplementProfileLimit
public import Boltzmann.Molecule.OriginalHybridDecodedReader

/-!
# Same-profile limit on the original joint hybrid vector/clock source

Locked source: Definition 7.3 and Proposition 7.5, printed pp.64--67;
Proposition 8.14 / Remark 8.15, printed pp.72--74.

The integrand is stated on the original vector-chain blocks, ALL original
fixed phases, and ALL signed atom clocks. Its history is read literally
from originalVectorAllEdgeReader and the unchanged clock tuple. The profile
is evaluated at the projection of that history's full literal residual,
with the original printed flux and SAME continuous compact Q.

The original vector source's own full-measure readback identifies this
literal integrand with the native complementary integrand. The normalized
native reader then transfers positive-scale L1 and the signed integral,
using the native integrable test's actual AE strong measurability. It is
not treated as an injective chart for arbitrary nonmeasurable real tests.

The profile retains precisely the existing nonnegative, compact, unit-mass
hypotheses; no Borel or continuity premise is added. Every original fixed
phase is integrated jointly, not conditioned to a separate fixed fiber.
Empty components and clocks remain. The target is the existing original-
bottom residual-Dirac Q pairing, not a physical Q or full Delta assertion.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalHybridProfileLimit

open Classical MeasureTheory Filter
open ActualConsumedResidualSlice ActualComplementHistoryCoordinates
open ActualComplementResidualImage ActualNativeComplementProfileLimit
open OriginalHybridDecodedReader
open RawIncidence.OvSegment.OriginalVectorChart
open RawIncidence.OvSegment.OriginalVectorMeasure
open scoped Topology

noncomputable section

variable {M : RawIncidence} {d : ℕ}

local notation "B" => Definition73BottomEndPhaseConfiguration d M
local notation "R" => M.Atom → Definition73LocalPhaseTimeOutput d

/-- The literal original hybrid profile integrand is integrable at each
positive scale and has the SAME real-atTop residual-Dirac limit. Native
L1 and original-source readback are proved producers, not hypotheses. -/
theorem integrable_and_tendsto_originalHybridProfile
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic)
    (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (Q : B × R → ℝ) (hQ : Continuous Q) (hcompact : HasCompactSupport Q)
    (profile : ComplementResidual hpath presentations selection d → ℝ)
    (hprofile : ∀ residual, 0 ≤ profile residual)
    (hprofileCompact : HasCompactSupport profile)
    (hprofileOne : ∫ residual : ComplementResidual hpath presentations selection d,
      profile residual ∂volume = 1) :
    let H := (OriginalVectorPhaseBlocks hpath selection d ×
      Definition73FixedPhaseConfiguration d M) × Definition73RealAtomTimes M
    let mu : Measure H := ((originalVectorBlockMeasure hpath hacyclic selection d).prod
      (volume : Measure (Definition73FixedPhaseConfiguration d M))).prod
        (volume : Measure (Definition73RealAtomTimes M))
    let history := fun input : H =>
      definition73AtomOutputHistoryMeasurableEquiv hpath presentations
        (originalVectorAllEdgeReader hpath selection d input.1.2 input.1.1, input.2)
    let C := ComplementResidual hpath presentations selection d
    let kernel := fun (scale : ℝ) (residual : C) =>
      scale ^ Module.finrank ℝ C * profile (scale • residual)
    let integrand := fun (scale : ℝ) (input : H) =>
      kernel scale (projectResidual hpath presentations selection
        (definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon
          (history input).1 (history input).2)) *
        (definition73FixedBottomPrintedFluxProduct hpath presentations epsilon
          (history input).1 (history input).2).toReal * Q (history input)
    (∀ scale : ℝ, 0 < scale → Integrable (integrand scale) mu) ∧
    Tendsto (fun scale : ℝ => ∫ input : H, integrand scale input ∂mu)
      atTop (𝓝 (∫ bottom : B, ∫ outputs : R, Q (bottom, outputs)
        ∂definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom)) := by
  intro H mu history C kernel integrand
  let reader : H → B × C := fun input =>
    ((history input).1, projectResidual hpath presentations selection (history input).2)
  let nativeIntegrand := fun (scale : ℝ) (input : B × C) =>
    kernel scale (reducedResidual schedule hpath presentations selection epsilon input.1 input.2) *
      (definition73FixedBottomPrintedFluxProduct hpath presentations epsilon input.1
        (decodedOutputs schedule hpath presentations selection input.1 input.2)).toReal *
      Q (input.1, decodedOutputs schedule hpath presentations selection input.1 input.2)
  have preserving : MeasurePreserving reader mu
      ((volume : Measure B).prod (volume : Measure C)) :=
    measurePreserving_originalHybridCoordinates hpath hacyclic presentations selection d
  let good := fun block : OriginalVectorPhaseBlocks hpath selection d =>
    ∀ (fixed : Definition73FixedPhaseConfiguration d M) (times : Definition73RealAtomTimes M),
      let originalHistory := definition73AtomOutputHistoryMeasurableEquiv hpath presentations
        (originalVectorAllEdgeReader hpath selection d fixed block, times)
      (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
        (decodedHistory schedule hpath presentations selection originalHistory.1
          (projectResidual hpath presentations selection originalHistory.2)) =
        (originalVectorAllEdgeReader hpath selection d fixed block, times)
  have blockReadback : ∀ᵐ block ∂originalVectorBlockMeasure hpath hacyclic selection d,
      good block :=
    ae_originalVectorBlock_decodedState schedule hpath hacyclic presentations selection
  have jointReadback : ∀ᵐ input ∂mu, good input.1.1 :=
    (Measure.quasiMeasurePreserving_fst
      (μ := (originalVectorBlockMeasure hpath hacyclic selection d).prod
        (volume : Measure (Definition73FixedPhaseConfiguration d M)))
      (ν := (volume : Measure (Definition73RealAtomTimes M)))).ae
        ((Measure.quasiMeasurePreserving_fst
          (μ := originalVectorBlockMeasure hpath hacyclic selection d)
          (ν := (volume : Measure (Definition73FixedPhaseConfiguration d M)))).ae blockReadback)
  have agreement (scale : ℝ) :
      (fun input : H => nativeIntegrand scale (reader input)) =ᵐ[mu] integrand scale := by
    filter_upwards [jointReadback] with input readback
    have stateEquality := readback input.1.2 input.2
    have historyEquality : decodedHistory schedule hpath presentations selection
        (reader input).1 (reader input).2 = history input := by
      have same := congrArg (definition73AtomOutputHistoryMeasurableEquiv hpath presentations)
        stateEquality
      simpa only [MeasurableEquiv.apply_symm_apply] using same
    have sameOutputs := congrArg (fun point : B × R => point.2) historyEquality
    change decodedOutputs schedule hpath presentations selection
      (reader input).1 (reader input).2 = (history input).2 at sameOutputs
    have literalHistory : ((reader input).1,
        decodedOutputs schedule hpath presentations selection (reader input).1 (reader input).2) =
          history input := by
      apply Prod.ext
      · rfl
      · exact sameOutputs
    have testEquality := congrArg (fun outputHistory : B × R =>
      kernel scale (projectResidual hpath presentations selection
        (definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon
          outputHistory.1 outputHistory.2)) *
        (definition73FixedBottomPrintedFluxProduct hpath presentations epsilon
          outputHistory.1 outputHistory.2).toReal * Q outputHistory) literalHistory
    change nativeIntegrand scale (reader input) = integrand scale input at testEquality
    exact testEquality
  obtain ⟨nativeFacts, _nativeIteratedLimit, nativeLimit⟩ :=
    integrable_and_tendsto_native_complementProfile schedule hpath presentations selection
      hd hepsilon Q hQ hcompact profile hprofile hprofileCompact hprofileOne
  have nativeIntegrable (scale : ℝ) (positive : 0 < scale) :
      Integrable (nativeIntegrand scale) ((volume : Measure B).prod (volume : Measure C)) :=
    (nativeFacts scale positive).1
  have originalIntegrable (scale : ℝ) (positive : 0 < scale) :
      Integrable (integrand scale) mu :=
    (preserving.integrable_comp_of_integrable (nativeIntegrable scale positive)).congr
      (agreement scale)
  have integralEquality (scale : ℝ) (positive : 0 < scale) :
      (∫ input : H, integrand scale input ∂mu) =
        ∫ input : B × C, nativeIntegrand scale input
          ∂((volume : Measure B).prod (volume : Measure C)) := by
    have measurableNative : AEStronglyMeasurable (nativeIntegrand scale) (Measure.map reader mu) := by
      rw [preserving.map_eq]
      exact (nativeIntegrable scale positive).aestronglyMeasurable
    have mapped := integral_map preserving.measurable.aemeasurable measurableNative
    rw [preserving.map_eq] at mapped
    exact (integral_congr_ae (agreement scale)).symm.trans mapped.symm
  refine ⟨originalIntegrable, ?_⟩
  have eventuallyEqual :
      (fun scale : ℝ => ∫ input : H, integrand scale input ∂mu) =ᶠ[atTop]
      (fun scale : ℝ => ∫ input : B × C, nativeIntegrand scale input
        ∂((volume : Measure B).prod (volume : Measure C))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with scale positive
    exact integralEquality scale positive
  exact (tendsto_congr' eventuallyEqual).mpr nativeLimit

end

end Boltzmann.Molecule.OriginalHybridProfileLimit
