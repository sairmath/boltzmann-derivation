module

public import Boltzmann.Molecule.OriginalMaskedProfileSourceLimit
public import Boltzmann.Molecule.ActualMaskedVectorClockSignedIntegral

/-!
# Actual masked ordered cut integrals converge jointly

Proposition 8.14 and Remark 8.15, printed pp.72--74. The SAME compact
joint test in original star/time and ALL original fixed coordinates is
pulled back through the actual nonfull coordinate homeomorphism. The
original masked-profile limit supplies positive-scale joint L1 without
an all-C assumption. A scalar-one permutation of the genuine original
vector/fixed/clock measures then supplies almost-everywhere fixed-slice
L1, allowing the signed actual cut formula at precisely those slices.

The result is a limit of the WHOLE ordered integral. Its fixed vector
fiber and anchored fixed parameters depend on the SAME outer free block;
no limit is exchanged with that inner integral. Every original radial
factor, signed clock, fixed parameter and empty carrier is retained.
Measurability of local profiles is used only for signed finite-scale
gluing; no additional continuity of the profiles is required.

The target is the actual nonfull regular JOINT measure, not an arbitrary
fixed-fiber conditional law or a complete physical-Q operator theorem.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMaskedOrderedJointLimit

open Classical MeasureTheory Filter
open NonfullFixedCoordinateTransfer OriginalMaskedProfileSourceLimit
open ActualMaskedVectorClockSignedIntegral ActualMaskedBranchRemainder MaskedVectorRemainder
open RawIncidence.OvSegment.OriginalVectorChart
open RawIncidence.OvSegment.OriginalVectorMeasure
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open ActualCutStarVectorSplit ActualStarVectorMeasureGluing
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputCarriers
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutOutputVolume
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral
open scoped Topology

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "M" => data.incidence
local notation "hp" => wellFormed.linePathWellFormed
local notation "ha" => wellFormed.parentAcyclic
local notation "Free" => MoleculeData.incidence
  (generalCutOutputData data wellFormed selection true)
local notation "Fixed" => MoleculeData.incidence
  (generalCutOutputData data wellFormed selection false)

/-- The actual mixed C/O masked-profile ordered integral, jointly tested
in ALL original fixed parameters, has the original nonfull source limit.
There is no supplied source L1, diagonal, output law or all-C premise. -/
theorem tendsto_actualMasked_generalCut_scaledProfiles_nonfull_joint_compact
    {d : ℕ} (schedule : (M).Definition73AtomLinearization)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (Q : Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
    (vectorProfiles : (M).Atom → Bool → PhasePoint d → ℝ)
    (radialProfiles : (M).Atom → ℝ → ℝ)
    (vectorNonnegative : ∀ atom branch point, 0 ≤ vectorProfiles atom branch point)
    (radialNonnegative : ∀ atom radius, 0 ≤ radialProfiles atom radius)
    (vectorCompact : ∀ atom branch, HasCompactSupport (vectorProfiles atom branch))
    (radialCompact : ∀ atom, HasCompactSupport (radialProfiles atom))
    (vectorMass : ∀ atom branch, ∫ point : PhasePoint d, vectorProfiles atom branch point = 1)
    (radialMass : ∀ atom, ∫ radius : ℝ, radialProfiles atom radius = 1)
    (measurableVector : ∀ atom branch, Measurable (vectorProfiles atom branch))
    (measurableRadial : ∀ atom, Measurable (radialProfiles atom)) :
    let profiles := fun scale : ℝ => maskedResidualProfiles
      (actualConsumedMask hp presentations selection)
      (fun atom branch point => ENNReal.ofReal
        (scale ^ Module.finrank ℝ (PhasePoint d) * vectorProfiles atom branch (scale • point)))
      (fun atom radius => ENNReal.ofReal (scale * radialProfiles atom (scale * radius)))
    let original := generalCutOriginalBranchPresentationFamily hp ha selection presentations
    let free := generalCutOutputBranchPresentationFamily data wellFormed selection true original
    let fixed := generalCutOutputBranchPresentationFamily data wellFormed selection false original
    let freeProfiles := fun scale atom =>
      profiles scale (generalCutOutputAtomEquiv data wellFormed selection true atom).val
    let fixedProfiles := fun scale atom =>
      profiles scale (generalCutOutputAtomEquiv data wellFormed selection false atom).val
    let parameters := generalCutAnchoredParameters data wellFormed selection d
    let chart := generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d
    let freeInput := fun outer : VectorPhaseBlocksOnSide data wellFormed selection d true ×
        Definition73RealAtomTimes Free =>
      (vectorStarReader data wellFormed selection d true outer.1, outer.2)
    let fixedInput := fun inner : VectorPhaseBlocksOnSide data wellFormed selection d false ×
        Definition73RealAtomTimes Fixed =>
      (vectorStarReader data wellFormed selection d false inner.1, inner.2)
    Tendsto (fun scale : ℝ =>
      ∫ originalFixed : Definition73FixedPhaseConfiguration d M,
        ∫ outer : VectorPhaseBlocksOnSide data wellFormed selection d true ×
            Definition73RealAtomTimes Free,
          (definition73AllEdgeProfileFluxProduct free epsilon (freeProfiles scale)
            (generalCutOutputParameterizedState data wellFormed selection d true
              (parameters originalFixed (freeInput outer)) (freeInput outer))).toReal *
          ∫ inner : VectorPhaseBlocksOnSide data wellFormed selection d false ×
              Definition73RealAtomTimes Fixed,
            Q (chart.symm (freeInput outer, fixedInput inner), originalFixed) *
              (definition73AllEdgeProfileFluxProduct fixed epsilon (fixedProfiles scale)
                (generalCutOutputParameterizedState data wellFormed selection d false
                  (parameters originalFixed (freeInput outer)) (fixedInput inner))).toReal
            ∂(fixedVectorBlockFiber data wellFormed selection d outer.1).prod
              (volume : Measure (Definition73RealAtomTimes Fixed))
          ∂(freeVectorBlockMeasure data wellFormed selection d).prod
            (volume : Measure (Definition73RealAtomTimes Free)))
      atTop (𝓝 (∫ input, Q input
        ∂nonfullFixedRegularJointMeasure schedule presentations epsilon)) := by
  intro profiles original free fixed freeProfiles fixedProfiles parameters chart freeInput fixedInput
  let B := OriginalVectorPhaseBlocks hp selection d
  let K := Definition73FixedPhaseConfiguration d M
  let T := Definition73RealAtomTimes M
  let H := (B × K) × T
  let muB := originalVectorBlockMeasure hp ha selection d
  let mu : Measure H := (muB.prod (volume : Measure K)).prod (volume : Measure T)
  let allEdgeQ : Definition73AllEdgeRealAssociatedVariables d M → ℝ :=
    fun state => Q (nonfullFixedCoordinateMeasurableEquiv state)
  let state := fun input : H =>
    (originalVectorAllEdgeReader hp selection d input.1.2 input.1.1, input.2)
  let density := fun (scale : ℝ) (input : H) =>
    (definition73AllEdgeProfileFluxProduct presentations epsilon (profiles scale)
      (state input)).toReal * allEdgeQ (state input)
  have source := integrable_and_tendsto_originalMaskedProfile_regularSource
    schedule hp ha presentations selection hd hepsilon allEdgeQ
    (continuousQ.comp continuous_nonfullFixedCoordinateMeasurableEquiv)
    (hasCompactSupport_nonfullFixedCoordinatePullback compactQ)
    vectorProfiles radialProfiles vectorNonnegative radialNonnegative
    vectorCompact radialCompact vectorMass radialMass
  have sourceL1 (scale : ℝ) (positive : 0 < scale) : Integrable (density scale) mu :=
    source.1 scale positive
  have sourceLimit : Tendsto (fun scale : ℝ => ∫ input : H, density scale input ∂mu)
      atTop (𝓝 (∫ input, Q input
        ∂nonfullFixedRegularJointMeasure schedule presentations epsilon)) := by
    simpa only [allEdgeQ, MeasurableEquiv.apply_symm_apply] using source.2.2
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure (OriginalUntouchedStar hp selection → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (affectedOriginalVectorChainProduct hp ha selection d) := by
    unfold affectedOriginalVectorChainProduct
    infer_instance
  letI : SigmaFinite muB := by
    change SigmaFinite (originalVectorBlockMeasure hp ha selection d)
    unfold originalVectorBlockMeasure
    infer_instance
  letI : SigmaFinite (volume : Measure K) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure T) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  let reorder : H ≃ᵐ K × (B × T) :=
    (MeasurableEquiv.prodCongr (MeasurableEquiv.prodComm : B × K ≃ᵐ K × B)
      (MeasurableEquiv.refl T)).trans MeasurableEquiv.prodAssoc
  have preserving : MeasurePreserving reorder mu
      ((volume : Measure K).prod (muB.prod (volume : Measure T))) := by
    have swap : MeasurePreserving (MeasurableEquiv.prodComm : B × K ≃ᵐ K × B)
        (muB.prod (volume : Measure K)) ((volume : Measure K).prod muB) :=
      Measure.measurePreserving_swap
    exact (measurePreserving_prodAssoc (volume : Measure K) muB (volume : Measure T)).comp
      (swap.prod (MeasurePreserving.id (volume : Measure T)))
  let slice := fun (scale : ℝ) (originalFixed : K) (point : B × T) =>
    Q ((originalVectorStarReader hp selection d point.1, point.2), originalFixed) *
      (definition73AllEdgeProfileFluxProduct presentations epsilon (profiles scale)
        (originalVectorAllEdgeReader hp selection d originalFixed point.1, point.2)).toReal
  have coordinateRead (originalFixed : K) (block : B) (times : T) :
      nonfullFixedCoordinateMeasurableEquiv
        (originalVectorAllEdgeReader hp selection d originalFixed block, times) =
      ((originalVectorStarReader hp selection d block, times), originalFixed) := by
    change nonfullFixedCoordinateMeasurableEquiv
      ((@nonfullFixedCoordinateMeasurableEquiv data.incidence d).symm
        ((originalVectorStarReader hp selection d block, times), originalFixed)) = _
    exact MeasurableEquiv.apply_symm_apply _ _
  have agreement (scale : ℝ) :
      (fun input : H => slice scale (reorder input).1 (reorder input).2) = density scale := by
    funext input
    change Q ((originalVectorStarReader hp selection d input.1.1, input.2), input.1.2) *
      (definition73AllEdgeProfileFluxProduct presentations epsilon (profiles scale)
        (originalVectorAllEdgeReader hp selection d input.1.2 input.1.1, input.2)).toReal =
      (definition73AllEdgeProfileFluxProduct presentations epsilon (profiles scale)
        (originalVectorAllEdgeReader hp selection d input.1.2 input.1.1, input.2)).toReal *
      Q (nonfullFixedCoordinateMeasurableEquiv
        (originalVectorAllEdgeReader hp selection d input.1.2 input.1.1, input.2))
    rw [coordinateRead]
    exact mul_comm _ _
  apply sourceLimit.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with scale positive
  have reorderedL1 : Integrable (fun pair : K × (B × T) => slice scale pair.1 pair.2)
      ((volume : Measure K).prod (muB.prod (volume : Measure T))) := by
    apply (preserving.integrable_comp_emb reorder.measurableEmbedding).mp
    change Integrable (fun input : H => slice scale (reorder input).1 (reorder input).2) mu
    rw [agreement]
    exact sourceL1 scale positive
  have vectorMeasurable (atom : (M).Atom) (branch : Bool) :
      Measurable (fun point : PhasePoint d => ENNReal.ofReal
        (scale ^ Module.finrank ℝ (PhasePoint d) * vectorProfiles atom branch (scale • point))) :=
    (measurable_const.mul ((measurableVector atom branch).comp
      (measurable_id.const_smul scale))).ennreal_ofReal
  have radialMeasurable (atom : (M).Atom) :
      Measurable (fun radius : ℝ => ENNReal.ofReal
        (scale * radialProfiles atom (scale * radius))) :=
    (measurable_const.mul ((measurableRadial atom).comp
      (measurable_const.mul measurable_id))).ennreal_ofReal
  calc
    (∫ input : H, density scale input ∂mu) =
        ∫ input : H, slice scale (reorder input).1 (reorder input).2 ∂mu := by
      rw [agreement]
    _ = ∫ pair : K × (B × T), slice scale pair.1 pair.2
        ∂(volume : Measure K).prod (muB.prod (volume : Measure T)) :=
      preserving.integral_comp reorder.measurableEmbedding
        (fun pair : K × (B × T) => slice scale pair.1 pair.2)
    _ = ∫ originalFixed : K, ∫ point : B × T, slice scale originalFixed point
        ∂muB.prod (volume : Measure T) := integral_prod _ reorderedL1
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [reorderedL1.prod_right_ae] with originalFixed sliceL1
      exact (integrable_and_integral_masked_originalVectorClock_actualOutputs
        data wellFormed selection d originalFixed presentations epsilon
        (fun atom branch point => ENNReal.ofReal
          (scale ^ Module.finrank ℝ (PhasePoint d) * vectorProfiles atom branch (scale • point)))
        (fun atom radius => ENNReal.ofReal (scale * radialProfiles atom (scale * radius)))
        vectorMeasurable radialMeasurable (fun input => Q (input, originalFixed))
        (continuousQ.measurable.comp measurable_prodMk_right) sliceL1).2.2

end

end Boltzmann.Molecule.ActualMaskedOrderedJointLimit
