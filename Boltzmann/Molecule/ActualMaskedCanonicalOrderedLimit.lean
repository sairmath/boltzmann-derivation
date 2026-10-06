module

public import Boltzmann.Molecule.ActualMaskedOrderedJointLimit
public import Boltzmann.Molecule.Definition812GeneralCutOutputNormalization
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Canonical normalized mixed C/O one-cut joint limit


Proposition 8.14 and Remark 8.15, printed pp. 72--74. A normalized bump
on the original phase space and a separate normalized real radial bump
construct the local profiles. Their nonnegativity, continuity, compact
support and unit mass are proved properties of these concrete profiles,
not additional caller hypotheses. The existing actual mask removes only
the consumed original O-vector factors; every radial factor remains once.

Both output INTEGER epsilon factors are retained in free/fixed order.
Their proved product is the original normalization, including inherited
fixed ends and empty carriers. The ordered integral is exactly ALL
original fixed parameters, then the free vector/clock block, then its
dependent fixed-vector fiber and clocks, with the SAME joint compact Q
and the SAME outer-dependent anchors. No inner limit is exchanged.

This is a normalized distributional ONE-cut endpoint against continuous
compact joint tests. No all-C, fullness, supplied source law, separate L1,
or pointwise mixed-fixed-fiber hypothesis is used. It is not a recursive
cut-tree theorem, an extension to physical Q, or full Proposition 8.18.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMaskedCanonicalOrderedLimit

open Classical MeasureTheory Filter
open NonfullFixedCoordinateTransfer ActualMaskedOrderedJointLimit
open ActualMaskedBranchRemainder MaskedVectorRemainder
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open ActualCutStarVectorSplit ActualStarVectorMeasureGluing
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputCarriers
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutOutputVolume
open MoleculeData.GeneralCutOutputNormalization
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral
open scoped Topology

noncomputable section

private def phaseBump (d : ℕ) : ContDiffBump (0 : PhasePoint d) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

private def radialBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "M" => data.incidence
local notation "hp" => wellFormed.linePathWellFormed
local notation "ha" => wellFormed.parentAcyclic
local notation "Free" => MoleculeData.incidence
  (generalCutOutputData data wellFormed selection true)
local notation "Fixed" => MoleculeData.incidence
  (generalCutOutputData data wellFormed selection false)

/-- Concrete native unit-mass profiles give the normalized actual C/O
ordered compact joint limit, with both original output epsilon factors
and no profile, output-integrability or pointwise fixed-fiber assumption. -/
theorem tendsto_actualMasked_generalCut_canonical_normalized_nonfull_joint_compact
    {d : ℕ} (schedule : (M).Definition73AtomLinearization)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (Q : Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q) :
    let vectorProfile := (phaseBump d).normed volume
    let radialProfile := radialBump.normed volume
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
    Tendsto (fun scale : ℝ =>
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
              Q (chart.symm (freeInput outer, fixedInput inner), originalFixed) *
                (definition73AllEdgeProfileFluxProduct fixed epsilon (fixedProfiles scale)
                  (generalCutOutputParameterizedState data wellFormed selection d false
                    (parameters originalFixed (freeInput outer)) (fixedInput inner))).toReal
              ∂(fixedVectorBlockFiber data wellFormed selection d outer.1).prod
                (volume : Measure (Definition73RealAtomTimes Fixed))
            ∂(freeVectorBlockMeasure data wellFormed selection d).prod
              (volume : Measure (Definition73RealAtomTimes Free)))
      atTop (𝓝 (definition73AssociatedEpsilonFactor d M epsilon *
        ∫ input, Q input ∂nonfullFixedRegularJointMeasure schedule presentations epsilon)) := by
  intro vectorProfile radialProfile profiles original free fixed freeProfiles fixedProfiles
    parameters chart freeInput fixedInput
  have originalLimit := tendsto_actualMasked_generalCut_scaledProfiles_nonfull_joint_compact
    data wellFormed selection schedule presentations hd hepsilon Q continuousQ compactQ
    (fun _ _ => vectorProfile) (fun _ => radialProfile)
    (fun _ _ point => (phaseBump d).nonneg_normed point)
    (fun _ radius => radialBump.nonneg_normed radius)
    (fun _ _ => (phaseBump d).hasCompactSupport_normed)
    (fun _ => radialBump.hasCompactSupport_normed)
    (fun _ _ => (phaseBump d).integral_normed)
    (fun _ => radialBump.integral_normed)
    (fun _ _ => (phaseBump d).continuous_normed.measurable)
    (fun _ => radialBump.continuous_normed.measurable)
  have normalized := originalLimit.const_mul (definition73AssociatedEpsilonFactor d M epsilon)
  simpa only [generalCutOutput_associatedEpsilonFactor_mul
    data wellFormed selection d hepsilon.ne'] using normalized

end

end Boltzmann.Molecule.ActualMaskedCanonicalOrderedLimit
