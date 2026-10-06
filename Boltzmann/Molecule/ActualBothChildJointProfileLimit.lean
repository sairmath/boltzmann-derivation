module

public import Boltzmann.Molecule.ActualBothChildSourceFactors
public import Boltzmann.Molecule.OriginalUnionMaskedProfileSourceLimit

/-!
# Actual either-child output factors in the original joint source limit

Proposition 8.14 (8.5)--(8.6), Remark 8.15 and the two branches of the
Proposition 8.18 induction. The chosen child may be free OR fixed. The
literal three output factors use the actual inherited states and ordered
O branches. Their own union-source AE equality gives positive-scale L1
and the common compact-test limit, with ALL original fixed coordinates
and signed clocks retained in one joint test.

This is the actual joint profile consumer of the two-sided saturation
and literal-factor theorems. No source identity, L1, convergence or
every-fixed conditional-kernel premise is supplied. The same original
regular/nonfull joint targets are retained; the separate independent
child-chain product and chronological source insertion are not asserted
by this native union-source statement. It is not full P8.18 by itself.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualBothChildJointProfileLimit

open Classical MeasureTheory Filter
open ActualMaskedBranchRemainder MaskedVectorRemainder
open ActualBothChildConsumedUnion ActualBothChildSourceFactors
open OriginalUnionMaskedProfileSourceLimit OriginalUnionStarSource
open NonfullFixedCoordinateTransfer
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOutputCarriers
open scoped Topology ENNReal

noncomputable section

variable {d : ℕ} (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom) (side : Bool)

/-- The actual three-output profile product for either chosen child has
proved positive-scale joint L1 and both original joint distributional
limits. The signed test is unchanged and need not factor across outputs. -/
theorem integrable_and_tendsto_bothChildOutput_regularSource
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (childSelection : Finset (generalCutOutputData data wf selection side).incidence.Atom)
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
    let childName := fun atom => (generalCutOutputAtomEquiv data wf selection side atom).val
    let second := childSelection.image childName
    let H := (UnionPhaseBlocks wf.linePathWellFormed selection second d ×
      Definition73FixedPhaseConfiguration d data.incidence) ×
        Definition73RealAtomTimes data.incidence
    let mu : Measure H := ((blockMeasure wf.linePathWellFormed selection second
      wf.parentAcyclic d).prod
        (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))).prod
          (volume : Measure (Definition73RealAtomTimes data.incidence))
    let state := fun input : H =>
      (allEdgeReader wf.linePathWellFormed selection second d input.1.2 input.1.1, input.2)
    let scaledVectors := fun (scale : ℝ) atom branch point => ENNReal.ofReal
      (scale ^ Module.finrank ℝ (PhasePoint d) * vectorProfiles atom branch (scale • point))
    let scaledRadial := fun (scale : ℝ) atom radius => ENNReal.ofReal
      (scale * radialProfiles atom (scale * radius))
    let integrand := fun (scale : ℝ) (input : H) =>
      (bothChildOutputProduct data wf selection side presentations childSelection epsilon
        (scaledVectors scale) (scaledRadial scale) (state input)).toReal * Q (state input)
    (∀ scale : ℝ, 0 < scale → Integrable (integrand scale) mu) ∧
    Tendsto (fun scale : ℝ => ∫ input : H, integrand scale input ∂mu)
      atTop (𝓝 (∫ originalState, Q originalState
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon)) ∧
    Tendsto (fun scale : ℝ => ∫ input : H, integrand scale input ∂mu)
      atTop (𝓝 (∫ input : Definition73RealAssociatedVariables d data.incidence ×
          Definition73FixedPhaseConfiguration d data.incidence,
        Q ((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := data.incidence)).symm input)
          ∂nonfullFixedRegularJointMeasure schedule presentations epsilon)) := by
  intro childName second H mu state scaledVectors scaledRadial integrand
  let whole := generalCutOriginalBranchPresentationFamily
    wf.linePathWellFormed wf.parentAcyclic selection presentations
  let chosen := generalCutOutputBranchPresentationFamily data wf selection side whole
  let parentMask := actualConsumedMask wf.linePathWellFormed presentations selection
  let childMask := actualConsumedMask
    (generalCutOutputData_wellFormed data wf selection side).linePathWellFormed
    chosen childSelection
  let unionIntegrand := fun (scale : ℝ) (input : H) =>
    (definition73AllEdgeProfileFluxProduct presentations epsilon
      (maskedResidualProfiles (parentMask ∪ actualConsumedMask
        wf.linePathWellFormed presentations second)
        (scaledVectors scale) (scaledRadial scale)) (state input)).toReal * Q (state input)
  have maskEquality : parentMask ∪ childMask.image
      (fun coordinate => (childName coordinate.1, coordinate.2)) =
      parentMask ∪ actualConsumedMask wf.linePathWellFormed presentations second :=
    actual_both_child_consumedMask_union data wf selection side presentations childSelection
  have blockFactors := ae_originalUnionSource_both_child_output_factors
    data wf selection side d presentations childSelection
  dsimp only at blockFactors
  have jointFactors :=
    (Measure.quasiMeasurePreserving_fst
      (μ := (blockMeasure wf.linePathWellFormed selection second wf.parentAcyclic d).prod
        (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)))
      (ν := (volume : Measure (Definition73RealAtomTimes data.incidence)))).ae
        ((Measure.quasiMeasurePreserving_fst
          (μ := blockMeasure wf.linePathWellFormed selection second wf.parentAcyclic d)
          (ν := (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)))).ae
            blockFactors)
  have agreement (scale : ℝ) : integrand scale =ᵐ[mu] unionIntegrand scale := by
    filter_upwards [jointFactors] with input factor
    have factorEquality := factor input.1.2 epsilon input.2
      (scaledVectors scale) (scaledRadial scale)
      (fun _ : Definition73AllEdgeRealAssociatedVariables d data.incidence => (1 : ℝ≥0∞))
    simp only [maskedRemainderDensity, one_mul] at factorEquality
    change bothChildOutputProduct data wf selection side presentations childSelection epsilon
        (scaledVectors scale) (scaledRadial scale) (state input) =
      definition73AllEdgeProfileFluxProduct presentations epsilon
        (maskedResidualProfiles
          (parentMask ∪ childMask.image (fun coordinate => (childName coordinate.1, coordinate.2)))
          (scaledVectors scale) (scaledRadial scale)) (state input) at factorEquality
    rw [maskEquality] at factorEquality
    exact congrArg (fun value : ℝ => value * Q (state input))
      (congrArg ENNReal.toReal factorEquality)
  obtain ⟨unionIntegrable, regularLimit, nonfullLimit⟩ :=
    integrable_and_tendsto_originalUnionMaskedProfile_regularSource schedule
      wf.linePathWellFormed wf.parentAcyclic presentations selection second hd hepsilon
      Q hQ hcompact vectorProfiles radialProfiles vectorNonnegative radialNonnegative
      vectorCompact radialCompact vectorMass radialMass
  have eventuallyEqual :
      (fun scale : ℝ => ∫ input : H, integrand scale input ∂mu) =ᶠ[atTop]
      (fun scale : ℝ => ∫ input : H, unionIntegrand scale input ∂mu) :=
    Filter.Eventually.of_forall fun scale => integral_congr_ae (agreement scale)
  exact ⟨fun scale positive => (unionIntegrable scale positive).congr (agreement scale).symm,
    (tendsto_congr' eventuallyEqual).mpr regularLimit,
    (tendsto_congr' eventuallyEqual).mpr nonfullLimit⟩

end

end Boltzmann.Molecule.ActualBothChildJointProfileLimit
