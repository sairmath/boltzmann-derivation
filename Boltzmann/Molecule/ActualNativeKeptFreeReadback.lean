module

public import Boltzmann.Molecule.ActualNativeFreeSpine
public import Boltzmann.Molecule.Definition814GeneralCutRecoveredOutputCoordinates

/-!
# Complete free-state readback through the actual kept native steps

Fullness makes every actual free edge a star. The literal recovered-star
and clock identities therefore give a right inverse on the FREE component
for arbitrary output pairs, including all empty edges and signed clocks.
No corresponding right inverse on arbitrary fixed copies is asserted.

Each existing normal-three, same-side-two and mixed-two native step is the
same recovered id/product kernel. Its free reader consequently returns
the supplied complete free state on each fiber. The existing actual source
laws then retain arbitrary two-variable observations on that SAME joint.
There is no mass-one, free-marginal or general fixed-subtree claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNativeKeptFreeReadback

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOutputVolume
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutPhaseReader
open RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction
open GeneralCutOutputAtomKernel GeneralCutRawStateRecovery
open GeneralCutRecoveredOutputCoordinates ActualGeneralFreeFullness
open ActualNativeFreeSpine
open scoped ENNReal ProbabilityTheory

noncomputable section

section Coordinates

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom) (d : ℕ)

local notation "Free" =>
  MoleculeData.incidence (generalCutOutputData data wf selection true)
local notation "Fixed" =>
  MoleculeData.incidence (generalCutOutputData data wf selection false)

/-- The actual whole-cut phase prescription followed by its literal free
output reader, retaining the complete free edge and signed-clock tuples. -/
def freeReader (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    Definition73AllEdgeRealAssociatedVariables d Free :=
  generalCutOutputState data wf selection true
    (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic selection state)

theorem measurable_freeReader : Measurable (freeReader data wf selection d) :=
  (measurable_generalCutOutputState data wf selection true).comp
    (measurable_generalCutOriginalState wf.linePathWellFormed
      wf.parentAcyclic selection d)

/-- Direct star/time readback for arbitrary actual output pairs. Fullness
is inherited by the free child; no contact or fixed-copy agreement is used. -/
theorem freeReader_recover_of_full (full : data.IsFull)
    (pair : Definition73AllEdgeRealAssociatedVariables d Free ×
      Definition73AllEdgeRealAssociatedVariables d Fixed) :
    freeReader data wf selection d
      (recoverOriginalCutPair data wf selection d pair) = pair.1 := by
  have freeFull := generalCutOutput_free_isFull data wf selection full
  apply Prod.ext
  · funext edge
    let star : Definition73StarEdge Free :=
      (definition73FullStarEdgeEquiv freeFull).symm edge
    have star_val : star.val = edge := rfl
    have read := generalCutPhaseReader_star wf.linePathWellFormed
      wf.parentAcyclic selection d
      (recoverOriginalCutPair data wf selection d pair).1
      (generalCutOutputStarSumEquiv data wf selection (Sum.inl star))
    have recovered := recoverOriginalCutPair_free_star data wf selection pair star
    change (generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic selection d
      (recoverOriginalCutPair data wf selection d pair).1)
        (generalCutOutputEdgeEquiv data wf selection true edge).val = pair.1.1 edge
    have same := read.trans recovered
    simpa only [generalCutOutputStarSumEquiv_inl_val, star_val] using same
  · funext atom
    exact recoverOriginalCutPair_free_time data wf selection pair atom

/-- A private support calculation for the literal id/product/map already
used by all three actual steps. It imposes no law on the supplied kernel. -/
private theorem ae_recovered_freeReader (full : data.IsFull)
    (native : Kernel (Definition73AllEdgeRealAssociatedVariables d Free)
      (Definition73AllEdgeRealAssociatedVariables d Fixed))
    (state : Definition73AllEdgeRealAssociatedVariables d Free) :
    ∀ᵐ output ∂((Kernel.id.prod native).map
        (recoverOriginalCutPair data wf selection d)) state,
      freeReader data wf selection d output = state := by
  by_cases finite : IsSFiniteKernel native
  · letI := finite
    have bad : MeasurableSet {output :
        Definition73AllEdgeRealAssociatedVariables d data.incidence |
        ¬ freeReader data wf selection d output = state} :=
      (measurableSet_eq_fun (measurable_freeReader data wf selection d)
        measurable_const).compl
    rw [ae_iff, Kernel.map_apply' _
      (measurable_recoverOriginalCutPair data wf selection d) state bad,
      Kernel.id_prod_apply' native state
        (bad.preimage (measurable_recoverOriginalCutPair data wf selection d))]
    have empty : (Prod.mk state) ⁻¹'
        ((recoverOriginalCutPair data wf selection d) ⁻¹'
          {output | ¬ freeReader data wf selection d output = state}) = ∅ := by
      ext fixed
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        freeReader_recover_of_full data wf selection d full, not_true_eq_false]
    rw [empty, measure_empty]
  · simp only [Kernel.prod_of_not_isSFiniteKernel_right _ finite,
      Kernel.map_zero, Kernel.zero_apply, ae_zero, Filter.eventually_bot]

end Coordinates

section ActualSteps

variable {source target : MoleculeData} (deletion : ODeletion source target)
  (full : source.IsFull) (d : ℕ) (epsilon : ℝ)

local notation "S" => Finset.univ.erase deletion.site.atom
local notation "A" => MoleculeData.incidence (generalCutOutputData source deletion.sourceWellFormed S true)
local notation "StateA" => Definition73AllEdgeRealAssociatedVariables d A
local notation "State" => Definition73AllEdgeRealAssociatedVariables d source.incidence
local notation "ReadA" => freeReader source deletion.sourceWellFormed S d
local notation "muA" => actualSource
  (generalCutOutputData source deletion.sourceWellFormed S true)
  (generalCutOutputData_wellFormed source deletion.sourceWellFormed S true) d epsilon
local notation "mu" => actualSource source deletion.sourceWellFormed d epsilon

section Normal

variable (shape : (generalCutOutputData source deletion.sourceWellFormed
  (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree Finset.univ Finset.univ)

include shape

/-- Every actual normal-three native fiber retains its supplied free state. -/
theorem ae_normalStepKernel_freeReader (state : StateA) :
    ∀ᵐ output ∂normalStepKernel deletion full shape d epsilon state,
      ReadA output = state := by
  exact ae_recovered_freeReader source deletion.sourceWellFormed S d full _ state

/-- SAME actual parent/free joint observation, not a free marginal identity. -/
theorem lintegral_normalStep_joint_readback
    (F : StateA × State → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ output, F (ReadA output, output) ∂mu) =
      ∫⁻ state, ∫⁻ output, F (state, output)
        ∂normalStepKernel deletion full shape d epsilon state ∂muA := by
  have observed : Measurable (fun output : State => F (ReadA output, output)) :=
    hF.comp ((measurable_freeReader source deletion.sourceWellFormed S d).prodMk
      measurable_id)
  rw [normal_step_source deletion full shape d epsilon,
    Measure.lintegral_bind
      (normalStepKernel deletion full shape d epsilon).measurable.aemeasurable
      observed.aemeasurable]
  apply lintegral_congr
  intro state
  apply lintegral_congr_ae
  filter_upwards [ae_normalStepKernel_freeReader deletion full d epsilon shape state]
    with output readback
  rw [readback]

end Normal

section SameSide

variable (shape : (generalCutOutputData source deletion.sourceWellFormed
  (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsTwo Finset.univ Finset.univ)
  (sameSide :
    (∀ edge : (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) false).incidence.Edge,
      edge ∈ (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) false).incidence.fixedEndEdges ↔
      (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) false).incidence.IsBottomEnd edge) ∨
    (∀ edge : (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) false).incidence.Edge,
      edge ∈ (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) false).incidence.fixedEndEdges ↔
      (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) false).incidence.IsTopEnd edge))

include shape sameSide

/-- The actual same-side-two fiber retains its complete free input. -/
theorem ae_sameSideStepKernel_freeReader (state : StateA) :
    ∀ᵐ output ∂sameSideStepKernel deletion full shape sameSide d epsilon state,
      ReadA output = state := by
  exact ae_recovered_freeReader source deletion.sourceWellFormed S d full _ state

/-- Full two-variable observation through the SAME same-side native source. -/
theorem lintegral_sameSideStep_joint_readback
    (F : StateA × State → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ output, F (ReadA output, output) ∂mu) =
      ∫⁻ state, ∫⁻ output, F (state, output)
        ∂sameSideStepKernel deletion full shape sameSide d epsilon state ∂muA := by
  have observed : Measurable (fun output : State => F (ReadA output, output)) :=
    hF.comp ((measurable_freeReader source deletion.sourceWellFormed S d).prodMk
      measurable_id)
  rw [same_side_step_source deletion full shape sameSide d epsilon,
    Measure.lintegral_bind
      (sameSideStepKernel deletion full shape sameSide d epsilon).measurable.aemeasurable
      observed.aemeasurable]
  apply lintegral_congr
  intro state
  apply lintegral_congr_ae
  filter_upwards [ae_sameSideStepKernel_freeReader
    deletion full d epsilon shape sameSide state] with output readback
  rw [readback]

end SameSide

section Mixed

variable (shape : (generalCutOutputData source deletion.sourceWellFormed
    (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsTwo Finset.univ Finset.univ)
  (upper lower : (generalCutOutputData source deletion.sourceWellFormed
    (Finset.univ.erase deletion.site.atom) false).incidence.Port)
  (upperSide : (generalCutOutputData source deletion.sourceWellFormed
    (Finset.univ.erase deletion.site.atom) false).incidence.portSide upper = .top)
  (lowerSide : (generalCutOutputData source deletion.sourceWellFormed
    (Finset.univ.erase deletion.site.atom) false).incidence.portSide lower = .bottom)
  (upperFixed : (generalCutOutputData source deletion.sourceWellFormed
    (Finset.univ.erase deletion.site.atom) false).incidence.edgeForm
      ((generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) false).incidence.portEdge upper) = .nonemptyEnd .fixed)
  (lowerFixed : (generalCutOutputData source deletion.sourceWellFormed
    (Finset.univ.erase deletion.site.atom) false).incidence.edgeForm
      ((generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) false).incidence.portEdge lower) = .nonemptyEnd .fixed)

include shape upper lower upperSide lowerSide upperFixed lowerFixed

/-- The actual mixed-two fiber retains all free phases and signed times. -/
theorem ae_mixedStepKernel_freeReader (state : StateA) :
    ∀ᵐ output ∂mixedStepKernel deletion full shape upper lower
        upperSide lowerSide upperFixed lowerFixed d epsilon state,
      ReadA output = state := by
  exact ae_recovered_freeReader source deletion.sourceWellFormed S d full _ state

/-- Full two-variable observation through the SAME mixed native source. -/
theorem lintegral_mixedStep_joint_readback
    (F : StateA × State → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ output, F (ReadA output, output) ∂mu) =
      ∫⁻ state, ∫⁻ output, F (state, output)
        ∂mixedStepKernel deletion full shape upper lower upperSide lowerSide
          upperFixed lowerFixed d epsilon state ∂muA := by
  have observed : Measurable (fun output : State => F (ReadA output, output)) :=
    hF.comp ((measurable_freeReader source deletion.sourceWellFormed S d).prodMk
      measurable_id)
  rw [mixed_step_source deletion full shape upper lower
    upperSide lowerSide upperFixed lowerFixed d epsilon,
    Measure.lintegral_bind
      (mixedStepKernel deletion full shape upper lower upperSide lowerSide
        upperFixed lowerFixed d epsilon).measurable.aemeasurable
      observed.aemeasurable]
  apply lintegral_congr
  intro state
  apply lintegral_congr_ae
  filter_upwards [ae_mixedStepKernel_freeReader deletion full d epsilon shape
    upper lower upperSide lowerSide upperFixed lowerFixed state] with output readback
  rw [readback]

end Mixed
end ActualSteps

end

end Boltzmann.Molecule.ActualNativeKeptFreeReadback
