module

public import Boltzmann.Molecule.OriginalTerminalMaskedProfileSourceLimit
public import Boltzmann.Molecule.ActualTerminalSourceFactors

/-!
# The actual complete terminal product has the original joint limit

For Proposition 8.18, use the proved whole-tree factor identity on its OWN
original chain source. The SAME compact signed Q multiplies the literal
terminal states, inherited local profiles and original printed fluxes.
Joint L1 and both original regular-source limits are supplied by the
constructed tree-complement profile, not assumed from terminal factors.
All fixed phases, original signed clocks and isolated components remain.

This discharges the original-L1/common-limit input to ordered pairing.
It does not identify every canonical terminal conditional kernel or close
deletion/splitting and the full Section 9 operation-sequence consumer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalProfileSourceLimit

open Classical MeasureTheory Filter
open ActualProfileCutTree ActualTerminalClassStarSource ActualTerminalSourceFactors
open OriginalTerminalMaskedProfileSourceLimit ActualTreeConsumedMasks
open ActualMaskedBranchRemainder MaskedVectorRemainder NonfullFixedCoordinateTransfer
open scoped Topology ENNReal

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {d : ℕ}

/-- Joint L1 and both original joint limits for all actual terminal factors.
The factor equality and the source approximation are proved producers. -/
theorem integrable_and_tendsto_terminalOutput_regularSource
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
    let H := (PhaseBlocks tree d × Definition73FixedPhaseConfiguration d data.incidence) ×
      Definition73RealAtomTimes data.incidence
    let mu : Measure H := ((blockMeasure tree d).prod
      (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))).prod
        (volume : Measure (Definition73RealAtomTimes data.incidence))
    let state := fun input : H =>
      (allEdgeReader tree d input.1.2 input.1.1, input.2)
    let scaledVectors := fun (scale : ℝ) atom branch point => ENNReal.ofReal
      (scale ^ Module.finrank ℝ (PhasePoint d) * vectorProfiles atom branch (scale • point))
    let scaledRadial := fun (scale : ℝ) atom radius => ENNReal.ofReal
      (scale * radialProfiles atom (scale * radius))
    let integrand := fun (scale : ℝ) (input : H) =>
      (terminalOutputProduct tree d presentations epsilon (scaledVectors scale) (scaledRadial scale)
        input.1.2 (starReader tree d input.1.1, input.2)).toReal * Q (state input)
    (∀ scale : ℝ, 0 < scale → Integrable (integrand scale) mu) ∧
    Tendsto (fun scale : ℝ => ∫ input : H, integrand scale input ∂mu)
      atTop (𝓝 (∫ originalState, Q originalState
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon)) ∧
    Tendsto (fun scale : ℝ => ∫ input : H, integrand scale input ∂mu)
      atTop (𝓝 (∫ input : Definition73RealAssociatedVariables d data.incidence ×
          Definition73FixedPhaseConfiguration d data.incidence,
        Q ((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := data.incidence)).symm input)
          ∂nonfullFixedRegularJointMeasure schedule presentations epsilon)) := by
  intro H mu state scaledVectors scaledRadial integrand
  let originalIntegrand := fun (scale : ℝ) (input : H) =>
    (definition73AllEdgeProfileFluxProduct presentations epsilon
      (maskedResidualProfiles (treeConsumedMask tree presentations)
        (scaledVectors scale) (scaledRadial scale)) (state input)).toReal * Q (state input)
  have blockFactors := ae_blockMeasure_terminal_output_factors tree d presentations
  have jointFactors :=
    (Measure.quasiMeasurePreserving_fst
      (μ := (blockMeasure tree d).prod
        (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)))
      (ν := (volume : Measure (Definition73RealAtomTimes data.incidence)))).ae
        ((Measure.quasiMeasurePreserving_fst
          (μ := blockMeasure tree d)
          (ν := (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)))).ae
            blockFactors)
  have agreement (scale : ℝ) : integrand scale =ᵐ[mu] originalIntegrand scale := by
    filter_upwards [jointFactors] with input factor
    have equal := factor input.1.2 epsilon input.2 (scaledVectors scale) (scaledRadial scale)
      (fun _ : Definition73AllEdgeRealAssociatedVariables d data.incidence => (1 : ℝ≥0∞))
    simp only [maskedRemainderDensity, one_mul] at equal
    exact congrArg (fun value : ℝ => value * Q (state input)) (congrArg ENNReal.toReal equal)
  obtain ⟨originalL1, regularLimit, nonfullLimit⟩ :=
    integrable_and_tendsto_originalTreeMaskedProfile_regularSource
      tree schedule presentations hd hepsilon Q hQ hcompact vectorProfiles radialProfiles
      vectorNonnegative radialNonnegative vectorCompact radialCompact vectorMass radialMass
  have eventuallyEqual :
      (fun scale : ℝ => ∫ input : H, integrand scale input ∂mu) =ᶠ[atTop]
      (fun scale : ℝ => ∫ input : H, originalIntegrand scale input ∂mu) :=
    Filter.Eventually.of_forall fun scale => integral_congr_ae (agreement scale)
  exact ⟨fun scale positive => (originalL1 scale positive).congr (agreement scale).symm,
    (tendsto_congr' eventuallyEqual).mpr regularLimit,
    (tendsto_congr' eventuallyEqual).mpr nonfullLimit⟩

end

end Boltzmann.Molecule.ActualTerminalProfileSourceLimit
