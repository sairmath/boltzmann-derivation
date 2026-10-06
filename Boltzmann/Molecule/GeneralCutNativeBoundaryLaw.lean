module

public import Boltzmann.Molecule.Definition73RetainedFixedBottomDisintegration
public import Boltzmann.Molecule.Definition814ActualCompressedCutBottomMarginal

/-!
# A native general-cut boundary law at each inherited fixed-bottom tuple

Locked arXiv:2408.07818v3, printed pages 72--74, Definition 8.12 and
Proposition 8.14. The original fixed-bottom tuple is supplied first. Only
its literal complementary bottom phases receive native phase volume.
The actual compressed source then contributes its exact selected-O contact
restriction before the cut-bottom reader is applied. Its correlations,
empty carriers, failed-contact zero fibers and possibly infinite mass remain.

The genuine free/fixed output boundary kernel reconstructs the complete
joint output from this evaluated conditional marginal. A common arbitrary
measurable nonnegative test retains both output states and all signed clocks.
No source-law, contact-support, finiteness, L1 or independence premise is
supplied. Dimensions and radii are unrestricted, as in the source producer.

This conditions on ORIGINAL fixed bottom ends only. Original fixed top
labels remain output coordinates. Identifying the resulting correlated
boundary law with independently assembled mixed-fixed star operators is
still required for general native chronological composition; no such
identity, unrestricted Delta or complete Proposition 8.14 is claimed here.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.GeneralCutNativeBoundaryLaw

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration ActualCompressedCutBottomMarginal
open CompressedPrefixCoordinates CompressedPrefixKernel
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open GeneralCutOutputKernelComposition GeneralCutOutputBoundaryKernels
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction
open scoped ENNReal ProbabilityTheory

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)
  (schedule : data.incidence.Definition73AtomLinearization)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily) {d : ℕ}

local notation "M" => data.incidence
local notation "hp" => wellFormed.linePathWellFormed
local notation "ha" => wellFormed.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wellFormed selection)
local notation "Out" side => MoleculeData.incidence (generalCutOutputData data wellFormed selection side)
local notation "State" X => Definition73AllEdgeRealAssociatedVariables d X
local notation "T" => generalCutTransportedBottom hp ha selection d
local notation "J" => generalCutJointOutputState (d := d) data wellFormed selection
local notation "R" => generalCutOriginalState (d := d) hp ha selection
local notation "W" => generalCutOriginalBranchPresentationFamily hp ha selection presentations
local notation "reader" => compressedCutBottom (d := d)
  data wellFormed selection schedule presentations
local notation "event" epsilon => compressedSelectedContactSet (d := d)
  data wellFormed selection schedule presentations epsilon
local notation "compressed" => (fun epsilon : ℝ => compressedPrefixKernel (d := d)
  schedule hp presentations selection epsilon (RawIncidence.atomCount data.incidence) le_rfl)

/-- The retained tuple's seed law is the actual complementary native volume,
not a conditional-measure assumption or a normalized boundary fiber. -/
private theorem retained_seed_bind (epsilon : ℝ) (fixed : FixedBottomPhase d M) :
    retainedFixedBottomKernel schedule presentations epsilon fixed =
      (volume : Measure (ComplementBottomPhase d M)).bind
        (fun other => schedule.definition73RawBottomBoundaryKernel presentations epsilon
          ((bottomSplit d M).symm (fixed, other))) := by
  have measurableSeed : Measurable (fun other : ComplementBottomPhase d M =>
      (bottomSplit d M).symm (fixed, other)) :=
    (bottomSplit d M).symm.measurable.comp (measurable_const.prodMk measurable_id)
  apply Measure.ext_of_lintegral _
  intro Q hQ
  rw [lintegral_retainedFixedBottomKernel schedule presentations epsilon fixed hQ]
  exact (Measure.lintegral_bind
      ((schedule.definition73RawBottomBoundaryKernel presentations epsilon).measurable.comp
        measurableSeed).aemeasurable hQ.aemeasurable).symm

/-- The explicit restricted-compressed boundary law is measurably parameterized
by the original bottom tuple, proved from its actual raw-source identity. -/
private theorem measurable_compressed_boundary (epsilon : ℝ) :
    Measurable (fun bottom : Definition73BottomEndPhaseConfiguration d M =>
      ((compressed epsilon bottom).restrict (event epsilon)).map reader) := by
  let kernel := (schedule.definition73RawBottomBoundaryKernel
    (d := d) presentations epsilon).map T
  have same : (fun bottom : Definition73BottomEndPhaseConfiguration d M =>
      ((compressed epsilon bottom).restrict (event epsilon)).map reader) = kernel := by
    funext bottom
    dsimp only [kernel]
    rw [Kernel.map_apply _ (measurable_generalCutTransportedBottom hp ha selection d)]
    exact (map_rawBottomBoundary_transportedBottom_eq_restrict_compressed
      data wellFormed selection schedule presentations epsilon bottom).symm
  rw [same]
  exact kernel.measurable

/-- The transported cut-bottom marginal is explicitly evaluated at EVERY
original fixed-bottom tuple. Only its native complement is integrated; the
selected original O-clock contact restriction is not dropped. -/
theorem map_retainedFixedBottom_transportedBottom_eq_restrict_compressed
    (epsilon : ℝ) (fixed : FixedBottomPhase d M) :
    (retainedFixedBottomKernel schedule presentations epsilon fixed).map T =
      (volume : Measure (ComplementBottomPhase d M)).bind
        (fun other =>
          ((compressed epsilon ((bottomSplit d M).symm (fixed, other))).restrict
            (event epsilon)).map reader) := by
  have measurableSeed : Measurable (fun other : ComplementBottomPhase d M =>
      (bottomSplit d M).symm (fixed, other)) :=
    (bottomSplit d M).symm.measurable.comp (measurable_const.prodMk measurable_id)
  have measurableBoundary := (measurable_compressed_boundary
    data wellFormed selection schedule presentations (d := d) epsilon).comp measurableSeed
  change Measurable (fun other : ComplementBottomPhase d M =>
    ((compressed epsilon ((bottomSplit d M).symm (fixed, other))).restrict
      (event epsilon)).map reader) at measurableBoundary
  have measurableRaw : Measurable (fun other : ComplementBottomPhase d M =>
      schedule.definition73RawBottomBoundaryKernel presentations epsilon
        ((bottomSplit d M).symm (fixed, other))) :=
    (schedule.definition73RawBottomBoundaryKernel presentations epsilon).measurable.comp measurableSeed
  apply Measure.ext_of_lintegral _
  intro Q hQ
  erw [lintegral_map hQ (measurable_generalCutTransportedBottom hp ha selection d),
    retained_seed_bind data schedule presentations epsilon fixed,
    Measure.lintegral_bind
      measurableRaw.aemeasurable
      (hQ.comp (measurable_generalCutTransportedBottom hp ha selection d)).aemeasurable,
    Measure.lintegral_bind measurableBoundary.aemeasurable hQ.aemeasurable]
  apply lintegral_congr
  intro other
  have actual := congrArg
    (fun measure : Measure (Definition73BottomEndPhaseConfiguration d Whole) =>
      ∫⁻ bottom, Q bottom ∂measure)
    (map_rawBottomBoundary_transportedBottom_eq_restrict_compressed
      data wellFormed selection schedule presentations epsilon
      ((bottomSplit d M).symm (fixed, other)))
  erw [lintegral_map hQ (measurable_generalCutTransportedBottom hp ha selection d)] at actual
  exact actual

/-- Genuine free/fixed output boundary fibers reconstruct the full joint law
from the explicit conditional marginal above. Inherited original fixed-top
labels are still outputs, and no independent cut-bottom volume is asserted. -/
theorem map_retainedFixedBottom_joint_eq_nativeBoundary_restrict_compressed
    (cutSchedule : (Whole).Definition73AtomLinearization)
    (epsilon : ℝ) (fixed : FixedBottomPhase d M) :
    (retainedFixedBottomKernel schedule presentations epsilon fixed).map (J ∘ R) =
      generalCutRawOutputBottomJointKernel data wellFormed selection cutSchedule W epsilon ∘ₘ
        ((volume : Measure (ComplementBottomPhase d M)).bind
          (fun other =>
            ((compressed epsilon ((bottomSplit d M).symm (fixed, other))).restrict
              (event epsilon)).map reader)) := by
  let kernel := generalCutRawOutputBottomJointKernel (d := d)
    data wellFormed selection cutSchedule W epsilon
  have measurableSeed : Measurable (fun other : ComplementBottomPhase d M =>
      (bottomSplit d M).symm (fixed, other)) :=
    (bottomSplit d M).symm.measurable.comp (measurable_const.prodMk measurable_id)
  have measurableBoundary := (measurable_compressed_boundary
    data wellFormed selection schedule presentations (d := d) epsilon).comp measurableSeed
  change Measurable (fun other : ComplementBottomPhase d M =>
    ((compressed epsilon ((bottomSplit d M).symm (fixed, other))).restrict
      (event epsilon)).map reader) at measurableBoundary
  have measurableJoint : Measurable (J ∘ R) :=
    (measurable_generalCutJointOutputState data wellFormed selection).comp
      (measurable_generalCutOriginalState hp ha selection d)
  apply Measure.ext_of_lintegral _
  intro Q hQ
  have measurableInner : Measurable (fun bottom => ∫⁻ state, Q state ∂kernel bottom) :=
    hQ.lintegral_kernel
  change (∫⁻ state, Q state
      ∂(retainedFixedBottomKernel schedule presentations epsilon fixed).map (J ∘ R)) =
    (∫⁻ state, Q state ∂(kernel ∘ₘ
      ((volume : Measure (ComplementBottomPhase d M)).bind
        (fun other =>
          ((compressed epsilon ((bottomSplit d M).symm (fixed, other))).restrict
            (event epsilon)).map reader))))
  erw [lintegral_map hQ measurableJoint,
    lintegral_retainedFixedBottomKernel schedule presentations epsilon fixed
      (hQ.comp measurableJoint),
    Measure.lintegral_bind kernel.aemeasurable hQ.aemeasurable,
    Measure.lintegral_bind measurableBoundary.aemeasurable measurableInner.aemeasurable]
  apply lintegral_congr
  intro other
  have actual := congrArg
    (fun measure : Measure ((State (Out true)) × (State (Out false))) =>
      ∫⁻ state, Q state ∂measure)
    (map_rawBottomBoundary_joint_eq_nativeBoundary_restrict_compressed
      data wellFormed selection schedule presentations cutSchedule epsilon
      ((bottomSplit d M).symm (fixed, other)))
  erw [lintegral_map hQ measurableJoint,
    Measure.lintegral_bind kernel.aemeasurable hQ.aemeasurable] at actual
  exact actual

/-- SAME-Q conditional integral formula with the exact evaluated boundary
law. The joint kernel contains the genuine free-outer/fixed-inner boundary
fibers; every original signed clock is reconstructed before Q is evaluated. -/
theorem lintegral_retainedFixedBottom_joint_eq_nativeBoundary_restrict_compressed
    (cutSchedule : (Whole).Definition73AtomLinearization)
    (epsilon : ℝ) (fixed : FixedBottomPhase d M)
    {Q : (State (Out true)) × (State (Out false)) → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q (J (R state))
      ∂retainedFixedBottomKernel schedule presentations epsilon fixed) =
      ∫⁻ other, ∫⁻ bottom, ∫⁻ pair, Q pair
        ∂generalCutRawOutputBottomJointKernel data wellFormed selection cutSchedule W epsilon bottom
        ∂(((compressed epsilon ((bottomSplit d M).symm (fixed, other))).restrict
          (event epsilon)).map reader)
        ∂(volume : Measure (ComplementBottomPhase d M)) := by
  let kernel := generalCutRawOutputBottomJointKernel (d := d)
    data wellFormed selection cutSchedule W epsilon
  have measurableJoint : Measurable (J ∘ R) :=
    (measurable_generalCutJointOutputState data wellFormed selection).comp
      (measurable_generalCutOriginalState hp ha selection d)
  have measurableSeed : Measurable (fun other : ComplementBottomPhase d M =>
      (bottomSplit d M).symm (fixed, other)) :=
    (bottomSplit d M).symm.measurable.comp (measurable_const.prodMk measurable_id)
  have measurableBoundary := (measurable_compressed_boundary
    data wellFormed selection schedule presentations (d := d) epsilon).comp measurableSeed
  change Measurable (fun other : ComplementBottomPhase d M =>
    ((compressed epsilon ((bottomSplit d M).symm (fixed, other))).restrict
      (event epsilon)).map reader) at measurableBoundary
  have measurableInner : Measurable (fun bottom => ∫⁻ pair, Q pair ∂kernel bottom) :=
    hQ.lintegral_kernel
  erw [← lintegral_map hQ measurableJoint,
    map_retainedFixedBottom_joint_eq_nativeBoundary_restrict_compressed
      data wellFormed selection schedule presentations cutSchedule epsilon fixed,
    Measure.lintegral_bind kernel.aemeasurable hQ.aemeasurable,
    Measure.lintegral_bind measurableBoundary.aemeasurable measurableInner.aemeasurable]

end

end Boltzmann.Molecule.GeneralCutNativeBoundaryLaw
