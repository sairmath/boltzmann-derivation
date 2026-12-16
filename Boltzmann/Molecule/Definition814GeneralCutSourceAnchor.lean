module

public import Boltzmann.Molecule.Definition73OriginalEdgeAnchor
public import Boltzmann.Molecule.Definition812GeneralCutAnchorFree

/-!
# A genuine free-output anchor for the entire actual regular source

The actual affected-class anchor is an ORIGINAL bond, with its exact
endpoint-complete identity already constructed in the general cut. Its
existing one-edge disintegration therefore applies to the actual regular
source. The existing original-star split identifies this same original
phase with the selected coordinate of the actual standalone FREE output.

The full joint law keeps that genuine free anchor AND every original raw
phase/time coordinate. Every new fixed copy of the same affected class
reads precisely this free coordinate, by the existing fixed-parameter and
whole-cut reader theorems. A single arbitrary joint test can therefore
retain all those copies, the supplied anchor, and the entire raw state.

No new copy receives independent volume. No equality with an external
bottom phase at a lowest C endpoint is used. Fiber masses, all original
bottom labels and all atom times remain intact. This is the existing
ALL-bottom-integrated regular source only, not an arbitrary originally
fixed-parameter formula, a multi-anchor independence assertion, an
independently assembled free/fixed measure identity, or unrestricted Delta.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.GeneralCutSourceAnchor

open Classical MeasureTheory ProbabilityTheory OriginalEdgeAnchor
open RawIncidence.OvSegment
open AffectedSegmentPorts GeneralCutAnchors GeneralCutFixedData GeneralCutPhaseReader
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputVolume MoleculeData.GeneralCutAnchorFree
open scoped ENNReal ProbabilityTheory

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom) {d : ℕ}

local notation "M" => data.incidence
local notation "hp" => wellFormed.linePathWellFormed
local notation "ha" => wellFormed.parentAcyclic
local notation "State" => Definition73AllEdgeRealAssociatedVariables d M
local notation "Whole" => MoleculeData.incidence (generalCutData data wellFormed selection)

/-- The literal actual FREE-output coordinate, read from the established
original-star split of the complete original source state. -/
def generalCutSourceFreeAnchor
    (edgeClass : AffectedOriginalClass hp selection) (state : State) : PhasePoint d :=
  (generalCutOutputPhaseMeasurableEquiv data wellFormed selection d
    (definition73RestrictStarPhase d M state.1)).1
      (generalCutAnchorFreeStar data wellFormed selection edgeClass)

/-- This genuine free-output anchor is the SAME original bond phase,
including the singleton-lowest top-anchor branch of the construction. -/
theorem generalCutSourceFreeAnchor_eq_originalBond
    (edgeClass : AffectedOriginalClass hp selection) (state : State) :
    generalCutSourceFreeAnchor data wellFormed selection edgeClass state =
      state.1 (affectedAnchorBond hp ha selection edgeClass).val.val :=
  generalCutAnchorFreeStar_phase data wellFormed selection d state.1 edgeClass

theorem measurable_generalCutSourceFreeAnchor
    (edgeClass : AffectedOriginalClass hp selection) :
    Measurable (generalCutSourceFreeAnchor (d := d) data wellFormed selection edgeClass) := by
  have reader : generalCutSourceFreeAnchor (d := d) data wellFormed selection edgeClass =
      fun state : State => state.1 (affectedAnchorBond hp ha selection edgeClass).val.val :=
    funext (generalCutSourceFreeAnchor_eq_originalBond data wellFormed selection edgeClass)
  rw [reader]
  fun_prop

/-- The actual one-original-edge kernel specialized to the constructed
affected-class anchor. Its output still contains the ENTIRE original state. -/
def generalCutSourceAnchorKernel
    (schedule : RawIncidence.Definition73AtomLinearization M)
    (presentations : RawIncidence.Definition73AtomBranchPresentationFamily M) (epsilon : ℝ)
    (edgeClass : AffectedOriginalClass hp selection) : Kernel (PhasePoint d) State :=
  originalEdgeAnchoredRawKernel schedule hp presentations epsilon
    (affectedAnchorBond hp ha selection edgeClass).val.val

theorem isSFiniteKernel_generalCutSourceAnchorKernel
    (schedule : RawIncidence.Definition73AtomLinearization M)
    (presentations : RawIncidence.Definition73AtomBranchPresentationFamily M) (epsilon : ℝ)
    (edgeClass : AffectedOriginalClass hp selection) :
    IsSFiniteKernel (generalCutSourceAnchorKernel (d := d)
      data wellFormed selection schedule presentations epsilon edgeClass) :=
  isSFiniteKernel_originalEdgeAnchoredRawKernel schedule hp presentations epsilon _

/-- Full joint identity for the EXISTING regular source, its ACTUAL free
anchor, and EVERY original raw coordinate. No edge marginal is assumed. -/
theorem regularJointMeasure_generalCutSourceFreeAnchor_joint
    (schedule : RawIncidence.Definition73AtomLinearization M)
    (presentations : RawIncidence.Definition73AtomBranchPresentationFamily M)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (edgeClass : AffectedOriginalClass hp selection) :
    (schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon).map
      (fun state : State =>
        (generalCutSourceFreeAnchor data wellFormed selection edgeClass state, state)) =
      (volume : Measure (PhasePoint d)) ⊗ₘ
        generalCutSourceAnchorKernel
          data wellFormed selection schedule presentations epsilon edgeClass := by
  simp_rw [generalCutSourceFreeAnchor_eq_originalBond]
  exact regularJointMeasure_originalEdge_joint schedule hp presentations hd he _

/-- Each ACTUAL new fixed edge of this class reads the SAME genuine free
anchor, as an identity for EVERY source state, without contact hypotheses. -/
theorem generalCutSource_newFixedCopy_eq_freeAnchor
    (edgeClass : AffectedOriginalClass hp selection)
    (copy : AffectedFixedCopy hp ha selection edgeClass) (state : State) :
    generalCutPhaseReader hp ha selection d state.1
      (((generalCutFixedEdgeEquiv hp ha selection).symm
        (Sum.inr ⟨edgeClass, copy⟩)).val) =
      generalCutSourceFreeAnchor data wellFormed selection edgeClass state := by
  let fixed : Definition73FixedEdge Whole :=
    (generalCutFixedEdgeEquiv hp ha selection).symm (Sum.inr ⟨edgeClass, copy⟩)
  calc
    _ = generalCutFixedPhaseFromFree data wellFormed selection d
        (definition73RestrictFixedPhase d M state.1)
        (generalCutOutputPhaseMeasurableEquiv data wellFormed selection d
          (definition73RestrictStarPhase d M state.1)).1 fixed :=
      (generalCutFixedPhaseFromFree_phaseReader
        data wellFormed selection d state.1 fixed).symm
    _ = _ := generalCutFixedPhaseFromFree_new data wellFormed selection d
      (definition73RestrictFixedPhase d M state.1)
      (generalCutOutputPhaseMeasurableEquiv data wellFormed selection d
        (definition73RestrictStarPhase d M state.1)).1 edgeClass copy

/-- The SAME arbitrary joint test of the free anchor and complete source
state has the actual one-anchor fiber formula, with all mass retained. -/
theorem lintegral_regularJointMeasure_generalCutSourceFreeAnchor
    (schedule : RawIncidence.Definition73AtomLinearization M)
    (presentations : RawIncidence.Definition73AtomBranchPresentationFamily M)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (edgeClass : AffectedOriginalClass hp selection)
    {Q : PhasePoint d × State → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q
      (generalCutSourceFreeAnchor data wellFormed selection edgeClass state, state)
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ anchor : PhasePoint d, ∫⁻ state, Q (anchor, state)
        ∂generalCutSourceAnchorKernel
          data wellFormed selection schedule presentations epsilon edgeClass anchor := by
  simp_rw [generalCutSourceFreeAnchor_eq_originalBond]
  exact lintegral_regularJointMeasure_originalEdge schedule hp presentations hd he _ hQ

/-- A SAME test may retain ALL actual same-class new fixed-copy phases
jointly with the supplied anchor and EVERY original raw coordinate. Their
common value is substituted by the proved source/cut reader identity,
not by an independent-copy law or fiber normalization. -/
theorem lintegral_regularJointMeasure_generalCutSource_newFixedCopies
    (schedule : RawIncidence.Definition73AtomLinearization M)
    (presentations : RawIncidence.Definition73AtomBranchPresentationFamily M)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (edgeClass : AffectedOriginalClass hp selection)
    {Q : PhasePoint d × (State ×
      (AffectedFixedCopy hp ha selection edgeClass → PhasePoint d)) → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ state, Q
      (generalCutSourceFreeAnchor data wellFormed selection edgeClass state,
        (state, fun copy => generalCutPhaseReader hp ha selection d state.1
          (((generalCutFixedEdgeEquiv hp ha selection).symm
            (Sum.inr ⟨edgeClass, copy⟩)).val)))
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ anchor : PhasePoint d, ∫⁻ state, Q (anchor, (state, fun _ => anchor))
        ∂generalCutSourceAnchorKernel
          data wellFormed selection schedule presentations epsilon edgeClass anchor := by
  have hreader : Measurable (fun pair : PhasePoint d × State =>
      (pair.1, (pair.2, fun _ : AffectedFixedCopy hp ha selection edgeClass => pair.1))) := by
    fun_prop
  calc
    _ = ∫⁻ state, Q
        (generalCutSourceFreeAnchor data wellFormed selection edgeClass state,
          (state, fun _ : AffectedFixedCopy hp ha selection edgeClass =>
            generalCutSourceFreeAnchor data wellFormed selection edgeClass state))
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
      apply lintegral_congr
      intro state
      have sameCopies :
          (fun copy : AffectedFixedCopy hp ha selection edgeClass =>
            generalCutPhaseReader hp ha selection d state.1
              (((generalCutFixedEdgeEquiv hp ha selection).symm
                (Sum.inr ⟨edgeClass, copy⟩)).val)) =
          fun _ : AffectedFixedCopy hp ha selection edgeClass =>
            generalCutSourceFreeAnchor data wellFormed selection edgeClass state := by
        funext copy
        exact generalCutSource_newFixedCopy_eq_freeAnchor
          data wellFormed selection edgeClass copy state
      rw [sameCopies]
    _ = _ := lintegral_regularJointMeasure_generalCutSourceFreeAnchor
      data wellFormed selection schedule presentations hd he edgeClass (hQ.comp hreader)

end

end Boltzmann.Molecule.GeneralCutSourceAnchor
