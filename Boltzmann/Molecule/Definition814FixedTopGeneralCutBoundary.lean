module

public import Boltzmann.Molecule.Definition73FixedTopContactSupport
public import Boltzmann.Molecule.Definition814GeneralCutOutputBoundaryKernels

/-!
# Actual fixed-top source through genuine general-cut boundary kernels

The source is the independently constructed retainedFixedTopKernel at ONE
supplied tuple of ALL literal original fixed top phases. Its newly proved
EVERY-input contact support discharges the actual source reconstruction
premise. The complete joint component image is then the genuine free/fixed
raw bottom-boundary kernel bound to the EXACT transported bottom law of
that very fixed-top fiber. Correlations in this outer law are unchanged.

The same arbitrary joint observable has the ordered bottom/free/fixed
nonnegative integral formula. No component test factorization, independent
bottom volume, output normalization or positive dimension is introduced.
Positive radius is used for the genuine backward C support. Original fixed
bottom labels remain outputs, not additional conditioned inputs. These are
regular RAW boundary laws, not mixed fixed-end/star operators or full P8.14.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.FixedTopGeneralCutBoundary

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open GeneralCutOutputKernelComposition GeneralCutOutputScheduleAlignment
open GeneralCutSourceComponentJoint GeneralCutOutputBoundaryKernels
open RawIncidence.OvSegment GeneralCutOriginalFactors GeneralCutRegularKernelReconstruction
open RetainedFixedTopDisintegration FixedTopContactSupport
open scoped ENNReal ProbabilityTheory

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom) {d : ℕ}

local notation "M" => data.incidence
local notation "hp" => wellFormed.linePathWellFormed
local notation "ha" => wellFormed.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wellFormed selection)
local notation "Out" side => MoleculeData.incidence (generalCutOutputData data wellFormed selection side)
local notation "State" X => Definition73AllEdgeRealAssociatedVariables d X
local notation "J" => generalCutJointOutputState (d := d) data wellFormed selection
local notation "R" => generalCutOriginalState (d := d) hp ha selection
local notation "T" => generalCutTransportedBottom hp ha selection d
local notation "W" presentations => generalCutOriginalBranchPresentationFamily hp ha selection presentations

/-- Full native component-boundary joint law at EVERY original fixed-top
tuple. Contact support is a proved property of this actual fiber, not an
additional input. The outer transported-bottom measure is kept literally. -/
theorem map_retainedFixedTop_generalCutJoint_eq_nativeBoundary_comp
    (sourceSchedule : RawIncidence.Definition73AtomLinearization M)
    (cutSchedule : RawIncidence.Definition73AtomLinearization Whole)
    (presentations : RawIncidence.Definition73AtomBranchPresentationFamily M)
    {epsilon : ℝ} (he : 0 < epsilon) (fixed : FixedTopPhase d M) :
    (retainedFixedTopKernel sourceSchedule hp presentations epsilon fixed).map (J ∘ R) =
      generalCutRawOutputBottomJointKernel data wellFormed selection cutSchedule
        (W presentations) epsilon ∘ₘ
        ((retainedFixedTopKernel sourceSchedule hp presentations epsilon fixed).map T) := by
  have source := map_generalCutSourceJoint_eq_componentBottom_comp
    data wellFormed selection cutSchedule presentations epsilon
    (retainedFixedTopKernel sourceSchedule hp presentations epsilon fixed)
    (retainedFixedTopKernel_ae_contact sourceSchedule hp presentations he fixed)
  exact source.trans
    (congrArg (fun kernel : Kernel (Definition73BottomEndPhaseConfiguration d Whole)
        ((State (Out true)) × (State (Out false))) =>
      kernel ∘ₘ
        ((retainedFixedTopKernel sourceSchedule hp presentations epsilon fixed).map T))
      (generalCutSourceComponentBottomKernel_eq_rawOutputBottomJointKernel
        data wellFormed selection cutSchedule presentations epsilon))

/-- SAME joint observable, literal original fixed-top input, actual free
boundary integral OUTSIDE actual fixed boundary integral. All outer bottom
correlations and genuine kernel masses remain. -/
theorem lintegral_retainedFixedTop_generalCutJoint_eq_nativeBoundaries
    (sourceSchedule : RawIncidence.Definition73AtomLinearization M)
    (cutSchedule : RawIncidence.Definition73AtomLinearization Whole)
    (presentations : RawIncidence.Definition73AtomBranchPresentationFamily M)
    {epsilon : ℝ} (he : 0 < epsilon) (fixedTop : FixedTopPhase d M)
    {Q : (State (Out true)) × (State (Out false)) → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ state, Q (J (R state))
        ∂retainedFixedTopKernel sourceSchedule hp presentations epsilon fixedTop =
      ∫⁻ bottom, ∫⁻ free, ∫⁻ fixed, Q (free, fixed)
        ∂(generalCutOutputSchedule data wellFormed selection false cutSchedule).definition73RawBottomBoundaryKernel
          (generalCutOutputBranchPresentationFamily data wellFormed selection false (W presentations))
          epsilon (generalCutOutputBottomConfiguration data wellFormed selection false bottom)
        ∂(generalCutOutputSchedule data wellFormed selection true cutSchedule).definition73RawBottomBoundaryKernel
          (generalCutOutputBranchPresentationFamily data wellFormed selection true (W presentations))
          epsilon (generalCutOutputBottomConfiguration data wellFormed selection true bottom)
        ∂((retainedFixedTopKernel sourceSchedule hp presentations epsilon fixedTop).map T) := by
  have hJ := measurable_generalCutJointOutputState (d := d) data wellFormed selection
  have hR := measurable_generalCutOriginalState hp ha selection d
  trans ∫⁻ pair, Q pair
    ∂((retainedFixedTopKernel sourceSchedule hp presentations epsilon fixedTop).map (J ∘ R))
  · exact (MeasureTheory.lintegral_map hQ (hJ.comp hR)).symm
  rw [map_retainedFixedTop_generalCutJoint_eq_nativeBoundary_comp
    data wellFormed selection sourceSchedule cutSchedule presentations he fixedTop]
  trans ∫⁻ bottom, ∫⁻ pair, Q pair
    ∂generalCutRawOutputBottomJointKernel data wellFormed selection cutSchedule
      (W presentations) epsilon bottom
    ∂((retainedFixedTopKernel sourceSchedule hp presentations epsilon fixedTop).map T)
  · exact Measure.lintegral_bind
      (generalCutRawOutputBottomJointKernel data wellFormed selection
        cutSchedule (W presentations) epsilon).aemeasurable hQ.aemeasurable
  apply lintegral_congr
  intro bottom
  have fiber := congrArg
    (fun kernel : Kernel (Definition73BottomEndPhaseConfiguration d Whole)
        ((State (Out true)) × (State (Out false))) => kernel bottom)
    (generalCutRawBottomBoundaryKernel_map_joint data wellFormed selection
      cutSchedule (W presentations) epsilon)
  rw [Kernel.map_apply _ hJ] at fiber
  calc
    _ = ∫⁻ pair, Q pair
        ∂((cutSchedule.definition73RawBottomBoundaryKernel
          (W presentations) epsilon bottom).map J) :=
      congrArg (fun measure : Measure ((State (Out true)) × (State (Out false))) =>
        ∫⁻ pair, Q pair ∂measure) fiber.symm
    _ = ∫⁻ state, Q (J state)
        ∂cutSchedule.definition73RawBottomBoundaryKernel (W presentations) epsilon bottom :=
      MeasureTheory.lintegral_map hQ hJ
    _ = _ := lintegral_generalCutRawBottomBoundaryKernel_joint
      data wellFormed selection cutSchedule (W presentations) epsilon bottom hQ

end

end Boltzmann.Molecule.FixedTopGeneralCutBoundary
