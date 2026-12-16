module

public import Boltzmann.Molecule.ActualMaskedCanonicalOrderedLimit
public import Boltzmann.Molecule.Definition73WholeDomainInnerCutoff

/-!
# Mixed masked cut limits on the original whole strict domain

Definition 7.3, Proposition 8.14 and Remark 8.15, printed pp.64--74.
The existing continuous inner cutoffs retain the ORIGINAL layer windows
and every original parent inequality. They multiply the SAME compact
joint test of original star/time variables and ALL original fixed labels.

For each cutoff, the whole normalized mixed C/O ordered cut integral
converges by the actual masked-profile theorem. Only afterwards does
the cutoff index tend to infinity. Compact-test L1 on the actual nonfull
regular JOINT source supplies the dominating function for this second
limit. No boundary-nullity, source-law or integrability premise is added.

The two genuine output integer epsilon factors, dependent fixed-vector
fiber, original radial factors, anchored fixed parameters and empty
carriers remain explicit. This is an ordered two-stage distributional
limit, not a limit exchange, sharp-domain single-scale result, arbitrary
fixed-fiber law or identification with a physical event observable.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMaskedWholeDomainLimit

open Classical MeasureTheory Set Filter
open NonfullFixedCoordinateTransfer ActualMaskedCanonicalOrderedLimit
open ActualMaskedBranchRemainder MaskedVectorRemainder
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

/-- First take the real profile scale limit of the whole ordered cut
integral for each original inner cutoff. Then remove that cutoff on the
actual nonfull joint source, with the SAME Q and ALL fixed labels. -/
theorem exists_actualMasked_generalCut_canonical_wholeDomain_iteratedLimit_nonfull_joint_compact
    {d : ℕ} (schedule : (M).Definition73AtomLinearization)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (Q : Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q) :
    let vectorProfile := (⟨1, 2, zero_lt_one, one_lt_two⟩ :
      ContDiffBump (0 : PhasePoint d)).normed volume
    let radialProfile := (⟨1, 2, zero_lt_one, one_lt_two⟩ :
      ContDiffBump (0 : ℝ)).normed volume
    let profiles := fun scale : ℝ => maskedResidualProfiles
      (actualConsumedMask hp presentations selection)
      (fun _ _ point => ENNReal.ofReal
        (scale ^ Module.finrank ℝ (PhasePoint d) * vectorProfile (scale • point)))
      (fun _ radius => ENNReal.ofReal (scale * radialProfile (scale * radius)))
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
    ∃ values : ℕ → ℝ,
      (∀ n, Tendsto (fun scale : ℝ =>
        definition73AssociatedEpsilonFactor d Free epsilon *
          definition73AssociatedEpsilonFactor d Fixed epsilon *
          ∫ originalFixed : Definition73FixedPhaseConfiguration d M,
            ∫ outer : VectorPhaseBlocksOnSide data wellFormed selection d true ×
                Definition73RealAtomTimes Free,
              (definition73AllEdgeProfileFluxProduct free epsilon (freeProfiles scale)
                (generalCutOutputParameterizedState data wellFormed selection d true
                  (parameters originalFixed (freeInput outer)) (freeInput outer))).toReal *
              ∫ inner : VectorPhaseBlocksOnSide data wellFormed selection d false ×
                  Definition73RealAtomTimes Fixed,
                (definition73WholeRealDomainCutoff data.layers tau n
                    (chart.symm (freeInput outer, fixedInput inner)).2 *
                  Q (chart.symm (freeInput outer, fixedInput inner), originalFixed)) *
                  (definition73AllEdgeProfileFluxProduct fixed epsilon (fixedProfiles scale)
                    (generalCutOutputParameterizedState data wellFormed selection d false
                      (parameters originalFixed (freeInput outer)) (fixedInput inner))).toReal
                ∂(fixedVectorBlockFiber data wellFormed selection d outer.1).prod
                  (volume : Measure (Definition73RealAtomTimes Fixed))
              ∂(freeVectorBlockMeasure data wellFormed selection d).prod
                (volume : Measure (Definition73RealAtomTimes Free)))
        atTop (𝓝 (values n))) ∧
      Tendsto values atTop (𝓝 (definition73AssociatedEpsilonFactor d M epsilon *
        ∫ input : Definition73RealAssociatedVariables d M ×
            Definition73FixedPhaseConfiguration d M,
          ((fun point : Definition73RealAssociatedVariables d M ×
              Definition73FixedPhaseConfiguration d M => point.1.2) ⁻¹'
            definition73RealAssociatedTimeDomain data.layers tau).indicator Q input
          ∂nonfullFixedRegularJointMeasure schedule presentations epsilon)) := by
  intro vectorProfile radialProfile profiles original free fixed freeProfiles fixedProfiles
    parameters chart freeInput fixedInput
  let joint : Measure (Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M) :=
    nonfullFixedRegularJointMeasure schedule presentations epsilon
  let cutoffTest := fun (n : ℕ) (input : Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M) =>
    definition73WholeRealDomainCutoff data.layers tau n input.1.2 * Q input
  have cutoffContinuous (n : ℕ) : Continuous (cutoffTest n) :=
    ((continuous_definition73WholeRealDomainCutoff data.layers tau n).comp
      (continuous_snd.comp continuous_fst)).mul continuousQ
  have cutoffCompact (n : ℕ) : HasCompactSupport (cutoffTest n) := compactQ.mul_left
  refine ⟨fun n => definition73AssociatedEpsilonFactor d M epsilon *
    ∫ input, cutoffTest n input ∂joint, ?_, ?_⟩
  · intro n
    exact tendsto_actualMasked_generalCut_canonical_normalized_nonfull_joint_compact
      data wellFormed selection schedule presentations hd hepsilon
      (cutoffTest n) (cutoffContinuous n) (cutoffCompact n)
  · have sourceL1 := integrable_nonfullFixedRegularJointMeasure_compact
      schedule hp presentations epsilon Q continuousQ compactQ
    have cutoffLimit : Tendsto (fun n => ∫ input, cutoffTest n input ∂joint)
        atTop (𝓝 (∫ input : Definition73RealAssociatedVariables d M ×
            Definition73FixedPhaseConfiguration d M,
          ((fun point : Definition73RealAssociatedVariables d M ×
              Definition73FixedPhaseConfiguration d M => point.1.2) ⁻¹'
            definition73RealAssociatedTimeDomain data.layers tau).indicator Q input ∂joint)) := by
      apply tendsto_integral_of_dominated_convergence (fun input => ‖Q input‖)
      · intro n
        exact (cutoffContinuous n).aestronglyMeasurable
      · exact sourceL1.norm
      · intro n
        exact Filter.Eventually.of_forall fun input => by
          have bounds := definition73WholeRealDomainCutoff_mem_Icc data.layers tau n input.1.2
          change ‖definition73WholeRealDomainCutoff data.layers tau n input.1.2 * Q input‖ ≤ _
          rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg bounds.1]
          exact mul_le_of_le_one_left (norm_nonneg _) bounds.2
      · exact Filter.Eventually.of_forall fun input => by
          have pointwise := (tendsto_definition73WholeRealDomainCutoff
            data.layers tau input.1.2).mul_const (Q input)
          convert pointwise using 1
          by_cases member : input.1.2 ∈ definition73RealAssociatedTimeDomain data.layers tau <;>
            simp [Set.indicator, member]
    exact cutoffLimit.const_mul (definition73AssociatedEpsilonFactor d M epsilon)

end

end Boltzmann.Molecule.ActualMaskedWholeDomainLimit
