module

public import Boltzmann.Molecule.OriginalTerminalMaskedProfileSourceLimit

/-!
# The original compact common limit on the actual ROOT source

This is the lower-integral consumer needed after integrating the C2057
positive-profile identity over ALL original fixed phases. The actual
rootBlockReader product map retains those phases and ALL signed clocks.
Existing original joint L1 supplies AE measurability, so no measurability
assumption on the local real profiles is added. Finite real local factors
identify the lower density pointwise with ofReal of the existing real
integrand. The one original common-scale limit is then transported, not
reproved or replaced by separate coordinate limits.

The conclusion is for the bare original source, with no normalization
factor removed or changed. A later normalized consumer multiplies BOTH
sides by the same original associated epsilon factor. No singular native
composition, discontinuous-test convergence or full P8.18 is asserted.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualRootMaskedCompactLimit

open Classical MeasureTheory Filter
open ActualProfileCutTree ActualTerminalClassStarSource ActualTreeConsumedMasks
open ActualTerminalAtomPartition
open MaskedVectorRemainder OriginalTerminalMaskedProfileSourceLimit
open scoped Topology ENNReal

noncomputable section

private theorem finite_maskedDensity_eq_ofReal
    {M : RawIncidence} {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (mask : Finset (M.Atom × Bool))
    (vectors : M.Atom → Bool → PhasePoint d → ℝ)
    (radial : M.Atom → ℝ → ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (nonnegativeQ : ∀ state, 0 ≤ Q state)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    maskedRemainderDensity presentations epsilon mask
        (fun atom branch point => ENNReal.ofReal (vectors atom branch point))
        (fun atom radius => ENNReal.ofReal (radial atom radius))
        (fun input => ENNReal.ofReal (Q input)) state =
      ENNReal.ofReal
        ((definition73AllEdgeProfileFluxProduct presentations epsilon
          (maskedResidualProfiles mask
            (fun atom branch point => ENNReal.ofReal (vectors atom branch point))
            (fun atom radius => ENNReal.ofReal (radial atom radius))) state).toReal *
          Q state) := by
  classical
  have vectorFinite (atom : M.Atom) (branch : Bool) (point : PhasePoint d) :
      maskedVectorCoordinateProfile mask
        (fun atom branch point => ENNReal.ofReal (vectors atom branch point))
        atom branch point ≠ ⊤ := by
    unfold maskedVectorCoordinateProfile
    split
    · exact ENNReal.one_ne_top
    · exact ENNReal.ofReal_ne_top
  have productFinite :
      definition73AllEdgeProfileFluxProduct presentations epsilon
        (maskedResidualProfiles mask
          (fun atom branch point => ENNReal.ofReal (vectors atom branch point))
          (fun atom radius => ENNReal.ofReal (radial atom radius))) state ≠ ⊤ := by
    unfold definition73AllEdgeProfileFluxProduct
    apply ENNReal.prod_ne_top
    intro atom _
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (vectorFinite atom false _) (vectorFinite atom true _))
        ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top
  rw [maskedRemainderDensity, ENNReal.ofReal_mul' (nonnegativeQ state),
    ENNReal.ofReal_toReal productFinite]
  exact mul_comm _ _

/-- The complete actual ROOT/fixed/clock lower integral is finite at each
positive real scale and tends to the SAME original scheduled regular source.
Only the existing local nonnegative compact unit-mass profile assumptions
are used; joint L1 and the source map identity are proved producers. -/
theorem finite_and_tendsto_actualRootMaskedProfile_regularSource
    {data : MoleculeData} {wf : data.WellFormed} {d : ℕ}
    (tree : CutTree data wf) (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Continuous Q) (hcompact : HasCompactSupport Q)
    (nonnegativeQ : ∀ state, 0 ≤ Q state)
    (vectorProfiles : data.incidence.Atom → Bool → PhasePoint d → ℝ)
    (radialProfiles : data.incidence.Atom → ℝ → ℝ)
    (vectorNonnegative : ∀ atom branch point, 0 ≤ vectorProfiles atom branch point)
    (radialNonnegative : ∀ atom radius, 0 ≤ radialProfiles atom radius)
    (vectorCompact : ∀ atom branch, HasCompactSupport (vectorProfiles atom branch))
    (radialCompact : ∀ atom, HasCompactSupport (radialProfiles atom))
    (vectorMass : ∀ atom branch, ∫ point : PhasePoint d, vectorProfiles atom branch point = 1)
    (radialMass : ∀ atom, ∫ radius : ℝ, radialProfiles atom radius = 1) :
    let scaledVectors := fun (scale : ℝ) atom branch point => ENNReal.ofReal
      (scale ^ Module.finrank ℝ (PhasePoint d) * vectorProfiles atom branch (scale • point))
    let scaledRadial := fun (scale : ℝ) atom radius => ENNReal.ofReal
      (scale * radialProfiles atom (scale * radius))
    let pairing := fun scale : ℝ =>
      ∫⁻ fixed : Definition73FixedPhaseConfiguration d data.incidence,
        ∫⁻ roots : RootBlocks tree d,
          ∫⁻ times : Definition73RealAtomTimes data.incidence,
            maskedRemainderDensity presentations epsilon (treeConsumedMask tree presentations)
              (scaledVectors scale) (scaledRadial scale) (fun state => ENNReal.ofReal (Q state))
              (allEdgeReader tree d fixed (rootBlockReader tree d roots), times)
          ∂(volume : Measure (Definition73RealAtomTimes data.incidence))
        ∂rootBlockMeasure tree d
      ∂(volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
    (∀ scale : ℝ, 0 < scale → pairing scale < ⊤) ∧
    Tendsto pairing atTop
      (𝓝 (∫⁻ state, ENNReal.ofReal (Q state)
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon)) := by
  intro scaledVectors scaledRadial pairing
  let K := Definition73FixedPhaseConfiguration d data.incidence
  let T := Definition73RealAtomTimes data.incidence
  let H := (PhaseBlocks tree d × K) × T
  let R := (RootBlocks tree d × K) × T
  let muH : Measure H := ((blockMeasure tree d).prod
    (volume : Measure K)).prod (volume : Measure T)
  let muR : Measure R := ((rootBlockMeasure tree d).prod
    (volume : Measure K)).prod (volume : Measure T)
  let state := fun input : H => (allEdgeReader tree d input.1.2 input.1.1, input.2)
  let reader : R → H := fun input =>
    ((rootBlockReader tree d input.1.1, input.1.2), input.2)
  let realDensity := fun (scale : ℝ) (input : H) =>
    (definition73AllEdgeProfileFluxProduct presentations epsilon
      (maskedResidualProfiles (treeConsumedMask tree presentations)
        (scaledVectors scale) (scaledRadial scale)) (state input)).toReal * Q (state input)
  let rootDensity := fun (scale : ℝ) (input : R) =>
    maskedRemainderDensity presentations epsilon (treeConsumedMask tree presentations)
      (scaledVectors scale) (scaledRadial scale) (fun value => ENNReal.ofReal (Q value))
      (state (reader input))
  obtain ⟨originalL1, originalLimit, _⟩ :=
    integrable_and_tendsto_originalTreeMaskedProfile_regularSource
      tree schedule presentations hd hepsilon Q hQ hcompact vectorProfiles radialProfiles
      vectorNonnegative radialNonnegative vectorCompact radialCompact vectorMass radialMass
  have sourceL1 (scale : ℝ) (positive : 0 < scale) : Integrable (realDensity scale) muH :=
    originalL1 scale positive
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure (UntouchedStar tree → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure (OriginalSplitClass tree → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (rootBlockMeasure tree d) := by
    unfold rootBlockMeasure
    infer_instance
  letI : SigmaFinite (volume : Measure K) := by
    dsimp only [K]
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure T) := by
    dsimp only [T]
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have preserving : MeasurePreserving reader muR muH :=
    ((measurePreserving_rootBlockReader tree d).prod
      (MeasurePreserving.id (volume : Measure K))).prod
        (MeasurePreserving.id (volume : Measure T))
  have rootL1 (scale : ℝ) (positive : 0 < scale) :
      Integrable (fun input : R => realDensity scale (reader input)) muR :=
    preserving.integrable_comp_of_integrable (sourceL1 scale positive)
  have density_eq (scale : ℝ) :
      rootDensity scale = fun input : R => ENNReal.ofReal (realDensity scale (reader input)) := by
    funext input
    exact finite_maskedDensity_eq_ofReal presentations epsilon (treeConsumedMask tree presentations)
      (fun atom branch point =>
        scale ^ Module.finrank ℝ (PhasePoint d) * vectorProfiles atom branch (scale • point))
      (fun atom radius => scale * radialProfiles atom (scale * radius))
      Q nonnegativeQ (state (reader input))
  have rootMeasurable (scale : ℝ) (positive : 0 < scale) :
      AEMeasurable (rootDensity scale) muR := by
    rw [density_eq]
    exact (rootL1 scale positive).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have pairing_eq (scale : ℝ) (positive : 0 < scale) :
      pairing scale = ENNReal.ofReal (∫ input : H, realDensity scale input ∂muH) := by
    have nonnegative : ∀ input : R, 0 ≤ realDensity scale (reader input) := fun input =>
      mul_nonneg ENNReal.toReal_nonneg (nonnegativeQ (state (reader input)))
    have integral_eq :
        (∫ input : R, realDensity scale (reader input) ∂muR) =
          ∫ input : H, realDensity scale input ∂muH := by
      rw [← preserving.map_eq]
      exact (integral_map preserving.measurable.aemeasurable
        (by rw [preserving.map_eq]; exact (sourceL1 scale positive).aestronglyMeasurable)).symm
    have ordered_eq :
        (∫⁻ input : R, rootDensity scale input ∂muR) = pairing scale := by
      calc
        (∫⁻ input : R, rootDensity scale input ∂muR) =
            ∫⁻ pair : RootBlocks tree d × K,
              ∫⁻ times : T, rootDensity scale (pair, times) ∂(volume : Measure T)
            ∂(rootBlockMeasure tree d).prod (volume : Measure K) :=
          lintegral_prod _ (rootMeasurable scale positive)
        _ = ∫⁻ fixed : K, ∫⁻ roots : RootBlocks tree d,
              ∫⁻ times : T, rootDensity scale ((roots, fixed), times) ∂(volume : Measure T)
            ∂rootBlockMeasure tree d ∂(volume : Measure K) :=
          lintegral_prod_symm _ (rootMeasurable scale positive).lintegral_prod_right'
        _ = pairing scale := rfl
    rw [← ordered_eq, density_eq,
      ← ofReal_integral_eq_lintegral_ofReal (rootL1 scale positive)
        (Filter.Eventually.of_forall nonnegative), integral_eq]
  have targetL1 := integrable_definition73ScheduledRegularJointMeasure_compact
    schedule wf.linePathWellFormed presentations epsilon Q hQ hcompact
  refine ⟨fun scale positive => ?_, ?_⟩
  · rw [pairing_eq scale positive]
    exact ENNReal.ofReal_lt_top
  · rw [← ofReal_integral_eq_lintegral_ofReal targetL1
      (Filter.Eventually.of_forall nonnegativeQ)]
    apply (ENNReal.tendsto_ofReal originalLimit).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with scale positive
    exact (pairing_eq scale positive).symm

end

end Boltzmann.Molecule.ActualRootMaskedCompactLimit
