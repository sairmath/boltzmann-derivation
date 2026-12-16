module

public import Boltzmann.Molecule.OriginalUnionRegularSourceLimit
public import Boltzmann.Molecule.ActualUnionProductProfile

/-!
# Original union-masked local profiles converge to the regular joint source

Locked source: Definition 7.3, Proposition 7.5 and Proposition 8.14 /
Remark 8.15, printed pp.64--67 and 72--74.

The public integrand is the literal original masked profile-flux product:
each unconsumed original vector profile is dilated in its phase dimension,
every radial profile is dilated in dimension one, and exactly the actual
consumed O-vector factors are replaced by one. The SAME original all-edge
compact Q is evaluated on the original vector/fixed/clock reader.

The constructed native union tensor profile supplies nonnegativity, compact
support and unit mass. The proved pointwise factor identity identifies
its positive-scale kernel with these literal masked factors, without any
source, contact or diagonal premise. The established original union limit then
gives L1 and both original regular-joint coordinate descriptions.

Local profiles need no Borel or continuity assumption. All radial factors,
original fixed parameters, empty components and signed clocks remain.
The nonfull target is the actual joint pushforward, not an independently
conditioned fixed-end fiber. No full mixed-fixed operator claim is made.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalUnionMaskedProfileSourceLimit

open Classical MeasureTheory Filter
open ActualUnionResidualImage ActualMaskedBranchRemainder
open ActualUnionProductProfile
open OriginalUnionRegularSourceLimit NonfullFixedCoordinateTransfer
open MaskedVectorRemainder
open OriginalUnionStarSource UnionScheduleCoordinates
open scoped Topology

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- Positive-scale L1 and the common real-atTop limit for the literal
original scaled masked profile-flux product times the SAME compact Q.
All global profile data are derived from the local profile hypotheses. -/
theorem integrable_and_tendsto_originalUnionMaskedProfile_regularSource
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic)
    (presentations : M.Definition73AtomBranchPresentationFamily) (first second : Finset M.Atom)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (hQ : Continuous Q) (hcompact : HasCompactSupport Q)
    (vectorProfiles : M.Atom → Bool → PhasePoint d → ℝ)
    (radialProfiles : M.Atom → ℝ → ℝ)
    (vectorNonnegative : ∀ atom branch point, 0 ≤ vectorProfiles atom branch point)
    (radialNonnegative : ∀ atom radius, 0 ≤ radialProfiles atom radius)
    (vectorCompact : ∀ atom branch, HasCompactSupport (vectorProfiles atom branch))
    (radialCompact : ∀ atom, HasCompactSupport (radialProfiles atom))
    (vectorMass : ∀ atom branch, ∫ point : PhasePoint d, vectorProfiles atom branch point = 1)
    (radialMass : ∀ atom, ∫ radius : ℝ, radialProfiles atom radius = 1) :
    let H := (UnionPhaseBlocks hpath first second d ×
      Definition73FixedPhaseConfiguration d M) × Definition73RealAtomTimes M
    let mu : Measure H := ((blockMeasure hpath first second hacyclic d).prod
      (volume : Measure (Definition73FixedPhaseConfiguration d M))).prod
        (volume : Measure (Definition73RealAtomTimes M))
    let state := fun input : H =>
      (allEdgeReader hpath first second d input.1.2 input.1.1, input.2)
    let integrand := fun (scale : ℝ) (input : H) =>
      (definition73AllEdgeProfileFluxProduct presentations epsilon
        (maskedResidualProfiles (actualConsumedMask hpath presentations first ∪
            actualConsumedMask hpath presentations second)
          (fun atom branch point => ENNReal.ofReal
            (scale ^ Module.finrank ℝ (PhasePoint d) * vectorProfiles atom branch (scale • point)))
          (fun atom radius => ENNReal.ofReal (scale * radialProfiles atom (scale * radius))))
        (state input)).toReal * Q (state input)
    (∀ scale : ℝ, 0 < scale → Integrable (integrand scale) mu) ∧
    Tendsto (fun scale : ℝ => ∫ input : H, integrand scale input ∂mu)
      atTop (𝓝 (∫ originalState, Q originalState
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon)) ∧
    Tendsto (fun scale : ℝ => ∫ input : H, integrand scale input ∂mu)
      atTop (𝓝 (∫ input : Definition73RealAssociatedVariables d M ×
          Definition73FixedPhaseConfiguration d M,
        Q ((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)).symm input)
          ∂nonfullFixedRegularJointMeasure schedule presentations epsilon)) := by
  intro H mu state integrand
  let U := {coordinate : M.Atom × Bool //
    coordinate ∉ actualConsumedMask hpath presentations first ∪
      actualConsumedMask hpath presentations second}
  let C := UnionResidual hpath presentations first second d
  let vectors : U → PhasePoint d → ℝ := fun coordinate =>
    vectorProfiles coordinate.val.1 coordinate.val.2
  let profile : C → ℝ := productProfile hpath presentations first second vectors radialProfiles
  have profileNonnegative : ∀ residual, 0 ≤ profile residual :=
    productProfile_nonneg hpath presentations first second vectors radialProfiles
      (fun coordinate point => vectorNonnegative coordinate.val.1 coordinate.val.2 point)
      radialNonnegative
  have profileCompact : HasCompactSupport profile :=
    hasCompactSupport_productProfile hpath presentations first second vectors radialProfiles
      (fun coordinate => vectorCompact coordinate.val.1 coordinate.val.2) radialCompact
  have profileMass : ∫ residual : C, profile residual ∂volume = 1 :=
    integral_productProfile_eq_one hpath presentations first second vectors radialProfiles
      (fun coordinate => vectorMass coordinate.val.1 coordinate.val.2) radialMass
  let history := fun input : H =>
    definition73AtomOutputHistoryMeasurableEquiv hpath presentations (state input)
  let nativeIntegrand := fun (scale : ℝ) (input : H) =>
    (scale ^ Module.finrank ℝ C * profile (scale • projectResidual hpath presentations first second
      (definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon
        (history input).1 (history input).2))) *
      (definition73FixedBottomPrintedFluxProduct hpath presentations epsilon
        (history input).1 (history input).2).toReal * Q (state input)
  obtain ⟨nativeIntegrable, regularLimit, nonfullLimit⟩ :=
    integrable_and_tendsto_originalUnion_regularSource schedule hpath hacyclic presentations
      first second hd hepsilon Q hQ hcompact profile profileNonnegative profileCompact profileMass
  have agreement (scale : ℝ) (positive : 0 < scale) :
      integrand scale = nativeIntegrand scale := by
    funext input
    change (definition73AllEdgeProfileFluxProduct presentations epsilon
      (maskedResidualProfiles (actualConsumedMask hpath presentations first ∪
          actualConsumedMask hpath presentations second)
        (fun atom branch point => ENNReal.ofReal
          (scale ^ Module.finrank ℝ (PhasePoint d) * vectorProfiles atom branch (scale • point)))
        (fun atom radius => ENNReal.ofReal (scale * radialProfiles atom (scale * radius))))
      (state input)).toReal * Q (state input) =
      (scale ^ Module.finrank ℝ C * profile (scale • projectResidual hpath presentations first second
        (definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon
          (definition73AtomOutputHistoryMeasurableEquiv hpath presentations (state input)).1
          (definition73AtomOutputHistoryMeasurableEquiv hpath presentations (state input)).2))) *
        (definition73FixedBottomPrintedFluxProduct hpath presentations epsilon
          (definition73AtomOutputHistoryMeasurableEquiv hpath presentations (state input)).1
          (definition73AtomOutputHistoryMeasurableEquiv hpath presentations (state input)).2).toReal *
          Q (state input)
    rw [scaled_maskedProfileFlux_eq_productProfile hpath presentations first second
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

end Boltzmann.Molecule.OriginalUnionMaskedProfileSourceLimit
