module

public import Boltzmann.Molecule.Definition812GeneralCutPhaseEmbedding
public import Boltzmann.Molecule.Definition814GeneralCutOriginalFactors
public import Boltzmann.Molecule.Definition814GeneralCutRegularContactSupport
public import Boltzmann.Molecule.Definition73RawScheduleIndependence

/-!
# Exact reconstruction by the actual cut regular-contact kernel

Locked source: Definition 8.12 and Proposition 8.14, printed pages 71--74
of arXiv:2408.07818v3. The same original ordered ports, original atom kinds,
and signed clocks first transfer every actual strict regular-contact
equation to the constructed whole cut. This includes the original scalar
radial equation and the genuine C serial update, not only vector deltas.

The existing target scheduled bottom kernel is defined independently of
the source measure. Its genuine fixed-point Dirac formula reconstructs
the exact source pushforward from its transported target-bottom marginal.
Thus this is an equality of actual measures, with exact mass obtained from
the proved local radial-Jacobian/flux cancellation and scheduled fixed
points. It is not a uniqueness-of-mass inference from contact support.

The transported bottom marginal is retained literally. It is NOT replaced
by independent bottom volume: the ordinary scheduled joint measure
integrates all bottom ends, including fixed ones, and is not the paper's
arbitrary-fixed-parameter E-star operator. Neither an ordered free/fixed
operator identity nor the printed lowest-C external-bottom prescription
is asserted here. In particular, no target contact, diagonal, fullness,
fixed-end disintegration, or unit-mass premise is added to the actual
source-kernel and source-joint consumers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction

open MeasureTheory ProbabilityTheory
open GeneralCutLinePath GeneralCutPhaseReader GeneralCutOriginalFactors
open GeneralCutRegularContactSupport GeneralCutPhaseEmbedding
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence}
variable (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
  (selection : Finset M.Atom) (d : ℕ)

local notation "Cut" => generalCutIncidence hpath hacyclic selection
local notation "Source" => Definition73AllEdgeRealAssociatedVariables d M
local notation "Target" => Definition73AllEdgeRealAssociatedVariables d Cut
local notation "reader" => generalCutOriginalState hpath hacyclic selection (d := d)

/-- The actual all-edge reader together with the unchanged signed clocks. -/
theorem measurable_generalCutOriginalState : Measurable reader :=
  ((measurable_generalCutPhaseReader hpath hacyclic selection d).comp
    measurable_fst).prodMk measurable_snd

/-- Literal target bottom phases after the actual source-to-cut map. This
includes every actual bottom end, irrespective of its free/fixed status. -/
def generalCutTransportedBottom (state : Source) :
    Definition73BottomEndPhaseConfiguration d Cut :=
  definition73BottomEndPhaseRestriction (reader state).1

theorem measurable_generalCutTransportedBottom :
    Measurable (generalCutTransportedBottom hpath hacyclic selection d) :=
  measurable_definition73BottomEndPhaseRestriction.comp
    (measurable_generalCutOriginalState hpath hacyclic selection d).fst

/-- Every genuine original regular-contact state satisfies the SAME
ordered contact equations on the actual whole cut. The affected-bond
diagonal is derived from the original O equations, not supplied. -/
theorem generalCutOriginalState_regularContact
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Source)
    (regular : ∀ atom : M.Atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    ∀ atom : (Cut).Atom,
      reader state ∈
        (generalCutOriginalBranchPresentationFamily hpath hacyclic selection presentations atom).definition73RegularContactStateSet
          epsilon := by
  intro atom
  have diagonal := originalAffectedBondDiagonal_of_regularContact
    hpath selection d presentations epsilon state regular
  have pairs := generalCutOriginalBranchPresentation_phasePairs
    hpath hacyclic selection (presentations atom) state.1 diagonal
  have sourceContact := regular atom
  simp only [RawIncidence.Definition73AtomBranchPresentation.definition73RegularContactStateSet,
    Set.mem_ofPred_eq] at sourceContact ⊢
  simp only [generalCutOriginalBranchPresentationFamily, generalCutOriginalState]
  rw [pairs.1, pairs.2]
  exact sourceContact

/-- The native target kernel at the transported boundary has the exact
Dirac mass of the transported regular state. This uses the independently
constructed target kernel and its established normalization theorem. -/
theorem generalCutRawBottomKernel_eq_dirac_of_originalRegularContact
    (cutSchedule : (Cut).Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Source)
    (regular : ∀ atom : M.Atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    cutSchedule.definition73RawBottomBoundaryKernel
        (generalCutOriginalBranchPresentationFamily hpath hacyclic selection presentations)
        epsilon (generalCutTransportedBottom hpath hacyclic selection d state) =
      Measure.dirac (reader state) := by
  exact cutSchedule.definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
    (generalCutIncidence_linePathWellFormed hpath hacyclic selection)
    (generalCutOriginalBranchPresentationFamily hpath hacyclic selection presentations)
    epsilon (generalCutTransportedBottom hpath hacyclic selection d state)
    (reader state) rfl
    (generalCutOriginalState_regularContact hpath hacyclic selection d
      presentations epsilon state regular)

/-- Reconstruct the exact source pushforward using the native target raw
kernel and the EXACT transported bottom marginal. No finiteness, volume
replacement, target support premise, or independent-root assumption is
used; the original measure may in particular be zero or infinite. -/
theorem bind_generalCutTransportedBottom_eq_map
    (cutSchedule : (Cut).Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (sourceMeasure : Measure Source)
    (regular : ∀ᵐ state ∂sourceMeasure, ∀ atom : M.Atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    (sourceMeasure.map (generalCutTransportedBottom hpath hacyclic selection d)).bind
        (cutSchedule.definition73RawBottomBoundaryKernel
          (generalCutOriginalBranchPresentationFamily hpath hacyclic selection presentations)
          epsilon) =
      sourceMeasure.map reader := by
  let kernel := cutSchedule.definition73RawBottomBoundaryKernel (d := d)
    (generalCutOriginalBranchPresentationFamily hpath hacyclic selection presentations) epsilon
  calc
    (sourceMeasure.map (generalCutTransportedBottom hpath hacyclic selection d)).bind kernel =
        sourceMeasure.bind
          (fun state => kernel (generalCutTransportedBottom hpath hacyclic selection d state)) := by
      exact congrArg Measure.join
        (Measure.map_map (Kernel.measurable kernel)
          (measurable_generalCutTransportedBottom hpath hacyclic selection d))
    _ = sourceMeasure.bind (fun state => Measure.dirac (reader state)) := by
      apply Measure.bind_congr_right
      filter_upwards [regular] with state contact
      exact generalCutRawBottomKernel_eq_dirac_of_originalRegularContact
        hpath hacyclic selection d cutSchedule presentations epsilon state contact
    _ = sourceMeasure.map reader :=
      Measure.bind_dirac_eq_map sourceMeasure
        (measurable_generalCutOriginalState hpath hacyclic selection d)

/-- An actual original raw boundary fiber supplies every premise of the
reconstruction. Its supplied bottom boundary and its actual mass are kept. -/
theorem bind_rawBottomKernel_generalCutTransportedBottom_eq_map
    (sourceSchedule : M.Definition73AtomLinearization)
    (cutSchedule : (Cut).Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    ((sourceSchedule.definition73RawBottomBoundaryKernel presentations epsilon bottom).map
      (generalCutTransportedBottom hpath hacyclic selection d)).bind
        (cutSchedule.definition73RawBottomBoundaryKernel
          (generalCutOriginalBranchPresentationFamily hpath hacyclic selection presentations)
          epsilon) =
      (sourceSchedule.definition73RawBottomBoundaryKernel presentations epsilon bottom).map
        reader :=
  bind_generalCutTransportedBottom_eq_map hpath hacyclic selection d
    cutSchedule presentations epsilon _
    (sourceSchedule.ae_definition73RawBottomBoundaryKernel_contact
      hpath presentations epsilon bottom)

/-- The independently assembled actual original regular joint measure
also reconstructs exactly. Its transported target boundary is NOT asserted
to be independent volume on all target bottom ends. -/
theorem bind_scheduledRegularJoint_generalCutTransportedBottom_eq_map
    (sourceSchedule : M.Definition73AtomLinearization)
    (cutSchedule : (Cut).Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    ((sourceSchedule.definition73ScheduledRegularJointMeasure (d := d)
        presentations epsilon).map
      (generalCutTransportedBottom hpath hacyclic selection d)).bind
        (cutSchedule.definition73RawBottomBoundaryKernel
          (generalCutOriginalBranchPresentationFamily hpath hacyclic selection presentations)
          epsilon) =
      (sourceSchedule.definition73ScheduledRegularJointMeasure presentations epsilon).map
        reader :=
  bind_generalCutTransportedBottom_eq_map hpath hacyclic selection d
    cutSchedule presentations epsilon _
    (sourceSchedule.ae_definition73ScheduledRegularJointMeasure_contact
      hpath presentations epsilon)

end
end Boltzmann.Molecule.RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction
