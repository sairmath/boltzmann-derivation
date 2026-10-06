module

public import Boltzmann.Molecule.Definition814GeneralCutOutputScheduleAlignment
public import Boltzmann.Molecule.Definition814GeneralCutSourceComponentJoint

/-!
# Genuine bottom-boundary kernels of the actual general-cut outputs

The actual complete-component realization decodes every output bottom
end to the SAME bottom end of the whole cut, including empty ends. The
whole-cut bottom seed restricted to either output agrees with the decoded
boundary at every literal output bottom end. The existing seed-independence
theorem therefore replaces the restricted initial state by the TRUE output
raw bottom-boundary kernel, with the lawful exact filtered schedule.

Consequently the full joint image of the whole-cut raw boundary fiber is
the product of the two genuine component boundary fibers at the restrictions
of the SAME supplied bottom configuration. This is a fiberwise product,
not an independence assertion for an outer bottom law. All phase and atom
clock coordinates, empty carriers, and actual zero or infinite masses remain.

No independent bottom volume, arbitrary-original-fixed-end operator,
conditioned fixed-top operator, or Proposition 8.14 conclusion is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.GeneralCutOutputBoundaryKernels

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open GeneralCutOutputKernelComposition GeneralCutOutputScheduleAlignment
open GeneralCutSourceComponentJoint
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open scoped ENNReal ProbabilityTheory

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom) {d : ℕ}

local notation "Whole" => MoleculeData.incidence (generalCutData data wellFormed selection)
local notation "Out" side => MoleculeData.incidence (generalCutOutputData data wellFormed selection side)
local notation "State" X => Definition73AllEdgeRealAssociatedVariables d X

/-- Decode an actual output bottom END, rather than choosing a phase by
line rank or replacing its physical label. -/
def generalCutOutputBottomEndDecoder (side : Bool) (edge : (Out side).BottomEnd) :
    (Whole).BottomEnd :=
  ((generalCutOutputRealization data wellFormed selection side).bottomEndEquiv.symm edge).val

/-- The bottom-end decoder and the complete all-edge decoder retain the
same actual whole-cut edge. -/
theorem generalCutOutputBottomEndDecoder_edge (side : Bool) (edge : (Out side).BottomEnd) :
    (generalCutOutputBottomEndDecoder data wellFormed selection side edge).val =
      (generalCutOutputEdgeEquiv data wellFormed selection side edge.val).val := by
  let realization := generalCutOutputRealization data wellFormed selection side
  have named := realization.bottomEndEquiv_edge (realization.bottomEndEquiv.symm edge)
  rw [Equiv.apply_symm_apply] at named
  have decoded := congrArg
    (fun target : (Out side).Edge => (realization.edgeEquiv.symm target).val) named
  rw [Equiv.symm_apply_apply] at decoded
  exact decoded.symm

/-- The literal restriction of one supplied whole-cut bottom configuration
to the actual bottom ends of a complete component output. -/
def generalCutOutputBottomConfiguration (side : Bool)
    (bottom : Definition73BottomEndPhaseConfiguration d Whole) :
    Definition73BottomEndPhaseConfiguration d (Out side) :=
  fun edge => bottom (generalCutOutputBottomEndDecoder data wellFormed selection side edge)

theorem measurable_generalCutOutputBottomConfiguration (side : Bool) :
    Measurable (generalCutOutputBottomConfiguration (d := d) data wellFormed selection side) := by
  apply measurable_pi_lambda
  intro edge
  exact measurable_pi_apply (generalCutOutputBottomEndDecoder data wellFormed selection side edge)

/-- Restricting the actual whole-cut seed retains EVERY component bottom
phase. Nonbottom phases and all clocks need no separate agreement premise. -/
theorem generalCutOutputState_bottomSeed_bottom (side : Bool)
    (bottom : Definition73BottomEndPhaseConfiguration d Whole) (edge : (Out side).BottomEnd) :
    (generalCutOutputState data wellFormed selection side (definition73BottomSeed bottom)).1
        edge.val =
      generalCutOutputBottomConfiguration data wellFormed selection side bottom edge := by
  rw [generalCutOutputState_phase, ← generalCutOutputBottomEndDecoder_edge]
  exact definition73BottomSeed_bottom bottom
    (generalCutOutputBottomEndDecoder data wellFormed selection side edge)

/-- The actual output-word law at the restricted WHOLE seed is its true
bottom-boundary law at the decoded boundary. No artificial nonbottom seed
coordinates remain in the resulting measure. -/
theorem generalCutOutputWordKernel_bottomSeed_eq_rawBottomBoundary (side : Bool)
    (schedule : RawIncidence.Definition73AtomLinearization Whole)
    (presentations : RawIncidence.Definition73AtomBranchPresentationFamily Whole)
    (epsilon : ℝ) (bottom : Definition73BottomEndPhaseConfiguration d Whole) :
    generalCutOutputWordKernel data wellFormed selection side presentations epsilon
        (List.ofFn (generalCutOutputSchedule data wellFormed selection side schedule).atomAt)
        (generalCutOutputState data wellFormed selection side (definition73BottomSeed bottom)) =
      (generalCutOutputSchedule data wellFormed selection side schedule).definition73RawBottomBoundaryKernel
        (generalCutOutputBranchPresentationFamily data wellFormed selection side presentations)
        epsilon (generalCutOutputBottomConfiguration data wellFormed selection side bottom) := by
  exact ((generalCutOutputSchedule data wellFormed selection side schedule).definition73RawBottomBoundaryKernel_apply_eq_of_bottomEndAgreement
      (generalCutOutputData_wellFormed data wellFormed selection side).linePathWellFormed
      (generalCutOutputBranchPresentationFamily data wellFormed selection side presentations)
      epsilon (generalCutOutputBottomConfiguration data wellFormed selection side bottom)
      (generalCutOutputState data wellFormed selection side (definition73BottomSeed bottom))
      (generalCutOutputState_bottomSeed_bottom data wellFormed selection side bottom)).symm

/-- Full JOINT law, not two separate marginal identities: actual whole-cut
raw boundary law becomes the product of true component boundary laws,
using the SAME supplied whole-cut boundary throughout. -/
theorem generalCutRawBottomBoundaryKernel_joint_apply
    (schedule : RawIncidence.Definition73AtomLinearization Whole)
    (presentations : RawIncidence.Definition73AtomBranchPresentationFamily Whole)
    (epsilon : ℝ) (bottom : Definition73BottomEndPhaseConfiguration d Whole) :
    (schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom).map
        (generalCutJointOutputState data wellFormed selection) =
      ((generalCutOutputSchedule data wellFormed selection true schedule).definition73RawBottomBoundaryKernel
        (generalCutOutputBranchPresentationFamily data wellFormed selection true presentations)
        epsilon (generalCutOutputBottomConfiguration data wellFormed selection true bottom)).prod
      ((generalCutOutputSchedule data wellFormed selection false schedule).definition73RawBottomBoundaryKernel
        (generalCutOutputBranchPresentationFamily data wellFormed selection false presentations)
        epsilon (generalCutOutputBottomConfiguration data wellFormed selection false bottom)) := by
  have joint := generalCutWholeScheduleKernel_joint_apply data wellFormed selection schedule
    presentations epsilon (definition73BottomSeed bottom)
  rw [generalCutOutputWordKernel_bottomSeed_eq_rawBottomBoundary,
    generalCutOutputWordKernel_bottomSeed_eq_rawBottomBoundary] at joint
  exact joint

/-- Ordered genuine component boundary kernels, with the pair of input
boundaries decoded from ONE supplied whole-cut bottom configuration. -/
def generalCutRawOutputBottomJointKernel
    (schedule : RawIncidence.Definition73AtomLinearization Whole)
    (presentations : RawIncidence.Definition73AtomBranchPresentationFamily Whole)
    (epsilon : ℝ) :
    Kernel (Definition73BottomEndPhaseConfiguration d Whole)
      ((State (Out true)) × (State (Out false))) :=
  ((generalCutOutputSchedule data wellFormed selection true schedule).definition73RawBottomBoundaryKernel
      (generalCutOutputBranchPresentationFamily data wellFormed selection true presentations) epsilon ∥ₖ
    (generalCutOutputSchedule data wellFormed selection false schedule).definition73RawBottomBoundaryKernel
      (generalCutOutputBranchPresentationFamily data wellFormed selection false presentations) epsilon).comap
        (fun bottom =>
          (generalCutOutputBottomConfiguration data wellFormed selection true bottom,
            generalCutOutputBottomConfiguration data wellFormed selection false bottom))
        ((measurable_generalCutOutputBottomConfiguration data wellFormed selection true).prodMk
          (measurable_generalCutOutputBottomConfiguration data wellFormed selection false))

/-- Exact kernel-level bridge to the genuine output raw boundary laws. -/
theorem generalCutRawBottomBoundaryKernel_map_joint
    (schedule : RawIncidence.Definition73AtomLinearization Whole)
    (presentations : RawIncidence.Definition73AtomBranchPresentationFamily Whole)
    (epsilon : ℝ) :
    (schedule.definition73RawBottomBoundaryKernel (d := d) presentations epsilon).map
        (generalCutJointOutputState data wellFormed selection) =
      generalCutRawOutputBottomJointKernel data wellFormed selection schedule presentations epsilon := by
  letI := (generalCutOutputSchedule data wellFormed selection true schedule).isSFiniteKernel_definition73RawBottomBoundaryKernel (d := d)
      (generalCutOutputBranchPresentationFamily data wellFormed selection true presentations) epsilon
  letI := (generalCutOutputSchedule data wellFormed selection false schedule).isSFiniteKernel_definition73RawBottomBoundaryKernel (d := d)
      (generalCutOutputBranchPresentationFamily data wellFormed selection false presentations) epsilon
  apply Kernel.ext
  intro bottom
  rw [Kernel.map_apply _ (measurable_generalCutJointOutputState data wellFormed selection)]
  simpa only [generalCutRawOutputBottomJointKernel, Kernel.comap_apply,
    Kernel.parallelComp_apply] using
    generalCutRawBottomBoundaryKernel_joint_apply data wellFormed selection schedule
      presentations epsilon bottom

/-- The independently constructed C599 source consumer now uses genuine
component boundary fibers, not a word kernel at an unexplained seed. The
unchanged correlated outer transported-bottom law is still required. -/
theorem generalCutSourceComponentBottomKernel_eq_rawOutputBottomJointKernel
    (schedule : RawIncidence.Definition73AtomLinearization Whole)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    generalCutSourceComponentBottomKernel (d := d) data wellFormed selection schedule
        presentations epsilon =
      generalCutRawOutputBottomJointKernel data wellFormed selection schedule
        (generalCutOriginalBranchPresentationFamily wellFormed.linePathWellFormed
          wellFormed.parentAcyclic selection presentations) epsilon :=
  (rawBottomBoundaryKernel_map_generalCutJointOutputState data wellFormed selection
    schedule presentations epsilon).symm.trans
      (generalCutRawBottomBoundaryKernel_map_joint data wellFormed selection schedule
        (generalCutOriginalBranchPresentationFamily wellFormed.linePathWellFormed
          wellFormed.parentAcyclic selection presentations) epsilon)

/-- SAME arbitrary measurable joint observable, with the true free
boundary fiber outside and fixed boundary fiber inside. Actual masses,
all atom clocks, empty components and arbitrary real diameter are retained. -/
theorem lintegral_generalCutRawBottomBoundaryKernel_joint
    (schedule : RawIncidence.Definition73AtomLinearization Whole)
    (presentations : RawIncidence.Definition73AtomBranchPresentationFamily Whole)
    (epsilon : ℝ) (bottom : Definition73BottomEndPhaseConfiguration d Whole)
    {Q : (State (Out true)) × (State (Out false)) → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ state, Q (generalCutJointOutputState data wellFormed selection state)
        ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom =
      ∫⁻ free, ∫⁻ fixed, Q (free, fixed)
        ∂(generalCutOutputSchedule data wellFormed selection false schedule).definition73RawBottomBoundaryKernel
          (generalCutOutputBranchPresentationFamily data wellFormed selection false presentations)
          epsilon (generalCutOutputBottomConfiguration data wellFormed selection false bottom)
        ∂(generalCutOutputSchedule data wellFormed selection true schedule).definition73RawBottomBoundaryKernel
          (generalCutOutputBranchPresentationFamily data wellFormed selection true presentations)
          epsilon (generalCutOutputBottomConfiguration data wellFormed selection true bottom) := by
  letI := (generalCutOutputSchedule data wellFormed selection true schedule).isSFiniteKernel_definition73RawBottomBoundaryKernel (d := d)
      (generalCutOutputBranchPresentationFamily data wellFormed selection true presentations) epsilon
  letI := (generalCutOutputSchedule data wellFormed selection false schedule).isSFiniteKernel_definition73RawBottomBoundaryKernel (d := d)
      (generalCutOutputBranchPresentationFamily data wellFormed selection false presentations) epsilon
  rw [← MeasureTheory.lintegral_map hQ
    (measurable_generalCutJointOutputState data wellFormed selection),
    generalCutRawBottomBoundaryKernel_joint_apply]
  exact MeasureTheory.lintegral_prod _ hQ.aemeasurable

end

end Boltzmann.Molecule.GeneralCutOutputBoundaryKernels
