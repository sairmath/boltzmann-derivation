module

public import Boltzmann.Molecule.ActualNativeUnionProfileLimit
public import Boltzmann.Molecule.ActualUnionDecodedSource

/-!
# Common-profile limit on the genuine original UNION source


Locked source: Definition 7.3 and Proposition 7.5, printed pp.64--67;
Proposition 8.14 / Remark 8.15, printed pp.72--74.

The literal original all-edge reader, ALL original fixed phases and ALL
signed clocks determine the source integrand. Its profile is evaluated on
the projection of the original full residual outside mask(first) UNION
mask(second), not outside the mask of the union of atom selections.
The original printed flux and SAME compact continuous joint Q remain.

C1871 proves scalar-one transport of the genuine union-chain blocks times
all-fixed and clock volume to native bottom/complement volume. Its OWN
block-AE decoded-history identity holds before every fixed and clock tuple.
These two proved statements identify the actual source integrand with
C1882's native one and transfer its positive-scale L1 and common real-atTop
limit. The map is not assumed injective: signed integral transport uses the
proved native L1 test's AE strong measurability, not an arbitrary-test rule.

Only nonnegative compact unit-mass profiles are requested; no Borel,
continuity, compatibility, source-law, L1 or acceptance premise is added.
Every original fixed label, empty end and signed scalar is retained.
ALL fixed phases are integrated jointly, and no independently fixed-bottom
conditional law is inferred. The target remains the actual original-bottom
residual-Dirac pairing. A nested output disintegration, actual physical Q,
mixed-fixed operator composition and unrestricted Delta remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalUnionProfileLimit

open Classical MeasureTheory Filter
open ActualUnionResidualImage UnionScheduleCoordinates ActualNativeUnionProfileLimit
open ActualUnionDecodedSource OriginalUnionStarSource
open ActualUnionSourcePrefixRecovery
open scoped Topology

noncomputable section

variable {M : RawIncidence} {d : ℕ}

local notation "B" => Definition73BottomEndPhaseConfiguration d M
local notation "R" => M.Atom → Definition73LocalPhaseTimeOutput d

/-- The SAME normalized profile and original history test have positive-scale
L1 on the genuine original union source and the common residual-Dirac limit.
Source transport, readback and native L1 are proved producers, not inputs. -/
theorem integrable_and_tendsto_originalUnionProfile
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic)
    (presentations : M.Definition73AtomBranchPresentationFamily) (first second : Finset M.Atom)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (Q : B × R → ℝ) (hQ : Continuous Q) (hcompact : HasCompactSupport Q)
    (profile : UnionResidual hpath presentations first second d → ℝ)
    (hprofile : ∀ residual, 0 ≤ profile residual)
    (hprofileCompact : HasCompactSupport profile)
    (hprofileOne : ∫ residual : UnionResidual hpath presentations first second d,
      profile residual ∂volume = 1) :
    let H := (UnionPhaseBlocks hpath first second d ×
      Definition73FixedPhaseConfiguration d M) × Definition73RealAtomTimes M
    let mu : Measure H := ((blockMeasure hpath first second hacyclic d).prod
      (volume : Measure (Definition73FixedPhaseConfiguration d M))).prod
        (volume : Measure (Definition73RealAtomTimes M))
    let history := fun input : H =>
      definition73AtomOutputHistoryMeasurableEquiv hpath presentations
        (allEdgeReader hpath first second d input.1.2 input.1.1, input.2)
    let U := UnionResidual hpath presentations first second d
    let kernel := fun (scale : ℝ) (residual : U) =>
      scale ^ Module.finrank ℝ U * profile (scale • residual)
    let integrand := fun (scale : ℝ) (input : H) =>
      kernel scale (projectResidual hpath presentations first second
        (definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon
          (history input).1 (history input).2)) *
        (definition73FixedBottomPrintedFluxProduct hpath presentations epsilon
          (history input).1 (history input).2).toReal * Q (history input)
    (∀ scale : ℝ, 0 < scale → Integrable (integrand scale) mu) ∧
    Tendsto (fun scale : ℝ => ∫ input : H, integrand scale input ∂mu)
      atTop (𝓝 (∫ bottom : B, ∫ outputs : R, Q (bottom, outputs)
        ∂definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom)) := by
  intro H mu history U kernel integrand
  let reader : H → B × U :=
    originalHybridCoordinates hpath presentations first second d
  let nativeIntegrand := fun (scale : ℝ) (input : B × U) =>
    kernel scale (reducedResidual schedule hpath presentations first second epsilon input.1 input.2) *
      (definition73FixedBottomPrintedFluxProduct hpath presentations epsilon input.1
        (decodedOutputs schedule hpath presentations first second input.1 input.2)).toReal *
      Q (input.1, decodedOutputs schedule hpath presentations first second input.1 input.2)
  have preserving : MeasurePreserving reader mu
      ((volume : Measure B).prod (volume : Measure U)) :=
    measurePreserving_originalHybridCoordinates hpath hacyclic presentations first second d
  let good := fun block : UnionPhaseBlocks hpath first second d =>
    ∀ (fixed : Definition73FixedPhaseConfiguration d M) (times : Definition73RealAtomTimes M),
      let originalHistory := definition73AtomOutputHistoryMeasurableEquiv hpath presentations
        (allEdgeReader hpath first second d fixed block, times)
      let coordinates := originalHybridCoordinates hpath presentations first second d
        ((block, fixed), times)
      ActualMaskHistoryPacking.decodedHistory schedule hpath presentations
        (unionBranchesAtIndex schedule hpath presentations first second) coordinates.1
        (scheduleMeasurableEquiv schedule hpath presentations first second d coordinates.2) =
          originalHistory
  have blockReadback : ∀ᵐ block ∂blockMeasure hpath first second hacyclic d, good block := by
    filter_upwards [ae_originalUnionBlock_decodedHistory
      schedule hpath hacyclic presentations first second d] with block readback
    intro fixed times
    exact (readback fixed times).1
  have jointReadback : ∀ᵐ input ∂mu, good input.1.1 :=
    (Measure.quasiMeasurePreserving_fst
      (μ := (blockMeasure hpath first second hacyclic d).prod
        (volume : Measure (Definition73FixedPhaseConfiguration d M)))
      (ν := (volume : Measure (Definition73RealAtomTimes M)))).ae
        ((Measure.quasiMeasurePreserving_fst
          (μ := blockMeasure hpath first second hacyclic d)
          (ν := (volume : Measure (Definition73FixedPhaseConfiguration d M)))).ae blockReadback)
  have agreement (scale : ℝ) :
      (fun input : H => nativeIntegrand scale (reader input)) =ᵐ[mu] integrand scale := by
    filter_upwards [jointReadback] with input readback
    have historyEquality := readback input.1.2 input.2
    have sameOutputs := congrArg (fun point : B × R => point.2) historyEquality
    change decodedOutputs schedule hpath presentations first second
      (reader input).1 (reader input).2 = (history input).2 at sameOutputs
    have literalHistory : ((reader input).1,
        decodedOutputs schedule hpath presentations first second (reader input).1 (reader input).2) =
          history input := by
      apply Prod.ext
      · rfl
      · exact sameOutputs
    have testEquality := congrArg (fun outputHistory : B × R =>
      kernel scale (projectResidual hpath presentations first second
        (definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon
          outputHistory.1 outputHistory.2)) *
        (definition73FixedBottomPrintedFluxProduct hpath presentations epsilon
          outputHistory.1 outputHistory.2).toReal * Q outputHistory) literalHistory
    change nativeIntegrand scale (reader input) = integrand scale input at testEquality
    exact testEquality
  obtain ⟨nativeFacts, _nativeIteratedLimit, nativeLimit⟩ :=
    integrable_and_tendsto_native_unionProfile schedule hpath presentations first second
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

end Boltzmann.Molecule.OriginalUnionProfileLimit
