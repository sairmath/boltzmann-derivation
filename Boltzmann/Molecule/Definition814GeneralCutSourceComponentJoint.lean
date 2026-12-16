module

public import Boltzmann.Molecule.Definition814GeneralCutOutputKernelComposition
public import Boltzmann.Molecule.Definition814GeneralCutRegularKernelReconstruction
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Actual regular source and the ordered component-word laws

The native whole-cut bottom kernel is reconstructed from the EXACT
transported bottom marginal of the actual original regular source. The
genuine complete joint component reader then maps this kernel to the two
actual filtered-word kernels. They start from the restrictions of the SAME
literal cut-bottom seed; no independent product initial law is introduced.

Both actual original raw boundary fibers and the existing scheduled regular
joint measure provide every regular-contact premise. The common measurable
nonnegative observable may depend jointly on all output phases and signed
atom times. The transported bottom marginal remains the correlated outer
measure, including its actual zero or infinite mass.

This is a regular-source identity, not the arbitrary-original-fixed-end
operator, an independence theorem for the transported marginal, an
unrestricted Delta construction, or Proposition 8.14 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.GeneralCutSourceComponentJoint

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors GeneralCutOutputKernelComposition
open RawIncidence.OvSegment GeneralCutOriginalFactors GeneralCutRegularKernelReconstruction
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

/-- The two TRUE restricted component kernels, decoded from the SAME
whole-cut schedule. The original presentations are constructed through
the original-to-cut four-port map before restricting to either output. -/
def generalCutSourceComponentWordKernel
    (cutSchedule : RawIncidence.Definition73AtomLinearization Whole)
    (presentations : RawIncidence.Definition73AtomBranchPresentationFamily M)
    (epsilon : ℝ) :
    Kernel ((State (Out true)) × (State (Out false)))
      ((State (Out true)) × (State (Out false))) :=
  generalCutOutputWordKernel data wellFormed selection true (W presentations) epsilon
      (generalCutFreeAtomWord data wellFormed selection (List.ofFn cutSchedule.atomAt)) ∥ₖ
    generalCutOutputWordKernel data wellFormed selection false (W presentations) epsilon
      (generalCutFixedAtomWord data wellFormed selection (List.ofFn cutSchedule.atomAt))

/-- The ordered product word kernel starts from both restrictions of one
actual cut-bottom seed. It does not alter the outer bottom measure. -/
def generalCutSourceComponentBottomKernel
    (cutSchedule : RawIncidence.Definition73AtomLinearization Whole)
    (presentations : RawIncidence.Definition73AtomBranchPresentationFamily M)
    (epsilon : ℝ) :
    Kernel (Definition73BottomEndPhaseConfiguration d Whole)
      ((State (Out true)) × (State (Out false))) :=
  (generalCutSourceComponentWordKernel data wellFormed selection cutSchedule
    presentations epsilon).comap (J ∘ definition73BottomSeed)
      ((measurable_generalCutJointOutputState data wellFormed selection).comp
        measurable_definition73BottomSeed)

/-- A full native whole-cut boundary law, mapped through the COMPLETE
joint reader, is exactly the genuine parallel word law at its same seed. -/
theorem rawBottomBoundaryKernel_map_generalCutJointOutputState
    (cutSchedule : RawIncidence.Definition73AtomLinearization Whole)
    (presentations : RawIncidence.Definition73AtomBranchPresentationFamily M)
    (epsilon : ℝ) :
    (cutSchedule.definition73RawBottomBoundaryKernel (d := d) (W presentations) epsilon).map J =
      generalCutSourceComponentBottomKernel data wellFormed selection cutSchedule
        presentations epsilon := by
  apply Kernel.ext
  intro bottom
  rw [Kernel.map_apply _ (measurable_generalCutJointOutputState data wellFormed selection)]
  have transport := congrArg
    (fun kernel : Kernel (State Whole) ((State (Out true)) × (State (Out false))) =>
      kernel (definition73BottomSeed bottom))
    (generalCutWholeWordKernel_map_joint data wellFormed selection
      (W presentations) epsilon (List.ofFn cutSchedule.atomAt))
  simpa only [Kernel.map_apply _ (measurable_generalCutJointOutputState data wellFormed selection),
    Kernel.comap_apply, RawIncidence.Definition73AtomLinearization.definition73RawBottomBoundaryKernel_apply,
    generalCutWholeWordKernel, generalCutSourceComponentBottomKernel,
    generalCutSourceComponentWordKernel, Function.comp_apply] using transport

/-- Exact source-to-component measure identity. The correlated transported
bottom marginal is retained literally, without finiteness or product-law
assumptions. The regular premise will be discharged for the actual sources. -/
theorem map_generalCutSourceJoint_eq_componentBottom_comp
    (cutSchedule : RawIncidence.Definition73AtomLinearization Whole)
    (presentations : RawIncidence.Definition73AtomBranchPresentationFamily M)
    (epsilon : ℝ) (sourceMeasure : Measure (State M))
    (regular : ∀ᵐ state ∂sourceMeasure, ∀ atom : (M).Atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    sourceMeasure.map (J ∘ R) =
      generalCutSourceComponentBottomKernel data wellFormed selection cutSchedule
        presentations epsilon ∘ₘ (sourceMeasure.map T) := by
  have reconstruction := bind_generalCutTransportedBottom_eq_map hp ha selection d
    cutSchedule presentations epsilon sourceMeasure regular
  calc
    sourceMeasure.map (J ∘ R) = (sourceMeasure.map R).map J :=
      (Measure.map_map (measurable_generalCutJointOutputState data wellFormed selection)
        (measurable_generalCutOriginalState hp ha selection d)).symm
    _ = ((sourceMeasure.map T).bind
        (cutSchedule.definition73RawBottomBoundaryKernel (W presentations) epsilon)).map J :=
      congrArg (fun measure : Measure (State Whole) => measure.map J) reconstruction.symm
    _ = _ :=
      (Measure.map_comp (sourceMeasure.map T)
        (cutSchedule.definition73RawBottomBoundaryKernel (W presentations) epsilon)
        (measurable_generalCutJointOutputState data wellFormed selection)).trans
        (congrArg (fun kernel : Kernel (Definition73BottomEndPhaseConfiguration d Whole)
            ((State (Out true)) × (State (Out false))) => kernel ∘ₘ (sourceMeasure.map T))
          (rawBottomBoundaryKernel_map_generalCutJointOutputState
            data wellFormed selection cutSchedule presentations epsilon))

/-- The actual original raw boundary fiber supplies regularity. Its
original supplied bottom boundary and its complete mass remain unchanged. -/
theorem map_rawBottomBoundary_generalCutSourceJoint_eq_componentBottom_comp
    (sourceSchedule : RawIncidence.Definition73AtomLinearization M)
    (cutSchedule : RawIncidence.Definition73AtomLinearization Whole)
    (presentations : RawIncidence.Definition73AtomBranchPresentationFamily M)
    (epsilon : ℝ) (bottom : Definition73BottomEndPhaseConfiguration d M) :
    (sourceSchedule.definition73RawBottomBoundaryKernel presentations epsilon bottom).map (J ∘ R) =
      generalCutSourceComponentBottomKernel data wellFormed selection cutSchedule
        presentations epsilon ∘ₘ
        ((sourceSchedule.definition73RawBottomBoundaryKernel presentations epsilon bottom).map T) :=
  map_generalCutSourceJoint_eq_componentBottom_comp data wellFormed selection cutSchedule
    presentations epsilon _
    (sourceSchedule.ae_definition73RawBottomBoundaryKernel_contact hp presentations epsilon bottom)

/-- The independently constructed original regular joint measure, not a
substituted product reference law, gives the same exact joint identity. -/
theorem map_regularJoint_generalCutSourceJoint_eq_componentBottom_comp
    (sourceSchedule : RawIncidence.Definition73AtomLinearization M)
    (cutSchedule : RawIncidence.Definition73AtomLinearization Whole)
    (presentations : RawIncidence.Definition73AtomBranchPresentationFamily M)
    (epsilon : ℝ) :
    (sourceSchedule.definition73ScheduledRegularJointMeasure (d := d)
      presentations epsilon).map (J ∘ R) =
      generalCutSourceComponentBottomKernel data wellFormed selection cutSchedule
        presentations epsilon ∘ₘ
        ((sourceSchedule.definition73ScheduledRegularJointMeasure presentations epsilon).map T) :=
  map_generalCutSourceJoint_eq_componentBottom_comp data wellFormed selection cutSchedule
    presentations epsilon _
    (sourceSchedule.ae_definition73ScheduledRegularJointMeasure_contact hp presentations epsilon)

/-- The SAME measurable nonnegative observable of both complete outputs
is integrated with the true free word outside and fixed word inside. The
EXACT correlated source-pushed bottom law remains the outermost measure. -/
theorem lintegral_generalCutSourceJoint_eq_componentWords
    (cutSchedule : RawIncidence.Definition73AtomLinearization Whole)
    (presentations : RawIncidence.Definition73AtomBranchPresentationFamily M)
    (epsilon : ℝ) (sourceMeasure : Measure (State M))
    (regular : ∀ᵐ state ∂sourceMeasure, ∀ atom : (M).Atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    {Q : (State (Out true)) × (State (Out false)) → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ state, Q (J (R state)) ∂sourceMeasure =
      ∫⁻ bottom, ∫⁻ free, ∫⁻ fixed, Q (free, fixed)
        ∂generalCutOutputWordKernel data wellFormed selection false (W presentations) epsilon
          (generalCutFixedAtomWord data wellFormed selection (List.ofFn cutSchedule.atomAt))
          (generalCutOutputState data wellFormed selection false (definition73BottomSeed bottom))
        ∂generalCutOutputWordKernel data wellFormed selection true (W presentations) epsilon
          (generalCutFreeAtomWord data wellFormed selection (List.ofFn cutSchedule.atomAt))
          (generalCutOutputState data wellFormed selection true (definition73BottomSeed bottom))
        ∂(sourceMeasure.map T) := by
  have hJ := measurable_generalCutJointOutputState (d := d) data wellFormed selection
  have reconstruction := bind_generalCutTransportedBottom_eq_map hp ha selection d
    cutSchedule presentations epsilon sourceMeasure regular
  calc
    _ = ∫⁻ state, Q (J state) ∂(sourceMeasure.map R) :=
      (MeasureTheory.lintegral_map (hQ.comp hJ)
        (measurable_generalCutOriginalState hp ha selection d)).symm
    _ = ∫⁻ state, Q (J state) ∂((sourceMeasure.map T).bind
        (cutSchedule.definition73RawBottomBoundaryKernel (W presentations) epsilon)) :=
      congrArg (fun measure : Measure (State Whole) =>
        ∫⁻ state, Q (J state) ∂measure) reconstruction.symm
    _ = ∫⁻ bottom, ∫⁻ state, Q (J state)
        ∂cutSchedule.definition73RawBottomBoundaryKernel (W presentations) epsilon bottom
        ∂(sourceMeasure.map T) :=
      Measure.lintegral_bind
        (cutSchedule.definition73RawBottomBoundaryKernel (W presentations) epsilon).aemeasurable
        (hQ.comp hJ).aemeasurable
    _ = _ := by
      apply MeasureTheory.lintegral_congr
      intro bottom
      exact lintegral_generalCutWholeWordKernel_joint data wellFormed selection
        (W presentations) epsilon (List.ofFn cutSchedule.atomAt) (definition73BottomSeed bottom) hQ

/-- SAME-Q nested formula for every actual original raw boundary fiber,
with no additional regularity, factorization or compatibility hypothesis. -/
theorem lintegral_rawBottomBoundary_generalCutSourceJoint_eq_componentWords
    (sourceSchedule : RawIncidence.Definition73AtomLinearization M)
    (cutSchedule : RawIncidence.Definition73AtomLinearization Whole)
    (presentations : RawIncidence.Definition73AtomBranchPresentationFamily M)
    (epsilon : ℝ) (originalBottom : Definition73BottomEndPhaseConfiguration d M)
    {Q : (State (Out true)) × (State (Out false)) → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ state, Q (J (R state))
        ∂sourceSchedule.definition73RawBottomBoundaryKernel presentations epsilon originalBottom =
      ∫⁻ bottom, ∫⁻ free, ∫⁻ fixed, Q (free, fixed)
        ∂generalCutOutputWordKernel data wellFormed selection false (W presentations) epsilon
          (generalCutFixedAtomWord data wellFormed selection (List.ofFn cutSchedule.atomAt))
          (generalCutOutputState data wellFormed selection false (definition73BottomSeed bottom))
        ∂generalCutOutputWordKernel data wellFormed selection true (W presentations) epsilon
          (generalCutFreeAtomWord data wellFormed selection (List.ofFn cutSchedule.atomAt))
          (generalCutOutputState data wellFormed selection true (definition73BottomSeed bottom))
        ∂((sourceSchedule.definition73RawBottomBoundaryKernel
          presentations epsilon originalBottom).map T) :=
  lintegral_generalCutSourceJoint_eq_componentWords data wellFormed selection cutSchedule
    presentations epsilon _
    (sourceSchedule.ae_definition73RawBottomBoundaryKernel_contact
      hp presentations epsilon originalBottom) hQ

/-- SAME-Q nested formula for the existing actual original regular joint
measure. All bottom correlations survive in its literal transported law. -/
theorem lintegral_regularJoint_generalCutSourceJoint_eq_componentWords
    (sourceSchedule : RawIncidence.Definition73AtomLinearization M)
    (cutSchedule : RawIncidence.Definition73AtomLinearization Whole)
    (presentations : RawIncidence.Definition73AtomBranchPresentationFamily M)
    (epsilon : ℝ)
    {Q : (State (Out true)) × (State (Out false)) → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ state, Q (J (R state))
        ∂sourceSchedule.definition73ScheduledRegularJointMeasure presentations epsilon =
      ∫⁻ bottom, ∫⁻ free, ∫⁻ fixed, Q (free, fixed)
        ∂generalCutOutputWordKernel data wellFormed selection false (W presentations) epsilon
          (generalCutFixedAtomWord data wellFormed selection (List.ofFn cutSchedule.atomAt))
          (generalCutOutputState data wellFormed selection false (definition73BottomSeed bottom))
        ∂generalCutOutputWordKernel data wellFormed selection true (W presentations) epsilon
          (generalCutFreeAtomWord data wellFormed selection (List.ofFn cutSchedule.atomAt))
          (generalCutOutputState data wellFormed selection true (definition73BottomSeed bottom))
        ∂((sourceSchedule.definition73ScheduledRegularJointMeasure presentations epsilon).map T) :=
  lintegral_generalCutSourceJoint_eq_componentWords data wellFormed selection cutSchedule
    presentations epsilon _
    (sourceSchedule.ae_definition73ScheduledRegularJointMeasure_contact hp presentations epsilon) hQ

end

end Boltzmann.Molecule.GeneralCutSourceComponentJoint
