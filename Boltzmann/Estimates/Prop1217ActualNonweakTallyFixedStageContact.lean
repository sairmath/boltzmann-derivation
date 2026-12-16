module

public import Boltzmann.Estimates.Prop1217ActualNonweakTallyFixedStage
public import Boltzmann.Molecule.Section14CurrentFreeContact
public import Boltzmann.Molecule.Definition73RegularOvSegmentPhases
public import Boltzmann.Molecule.Definition73ScheduledJointSupport
public import Boltzmann.Molecule.ActualNativeFreeSpine

/-!
# Contact and literal port phases on the SAME historical fixed stage

The stage is calculated from the original tally. Original all-atom regular
contact propagates through each actual false cut. Its incident-port reader
selects the same original maximal O segment as the literal port decoder;
the original regular equations identify those phases pointwise.

The AE result names the independently constructed canonical original
actualSource explicitly. It is support of that measure, not identification
of a transported fixed marginal with native volume or an independent source.
All clocks remain the literal readers of the preceding stage producer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private def contact_follow {original : MoleculeData} {d : ℕ}
    (stage : q164ActualFixedStageData original d)
    (steps : List (Finset original.incidence.Atom × Finset original.incidence.Atom)) :
    q164ActualFixedStageData original d :=
  steps.foldl (fun current entry => current.next entry.2) stage

private theorem next_contact {original : MoleculeData} {d : ℕ}
    (stage : q164ActualFixedStageData original d) (A : Finset original.incidence.Atom)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d original.incidence)
    (contact : ∀ atom : stage.data.incidence.Atom,
      stage.rawReader state ∈
        (stage.wf.definition73AtomBranchPresentationFamily atom).definition73RegularContactStateSet epsilon) :
    ∀ atom : (stage.next A).data.incidence.Atom,
      (stage.next A).rawReader state ∈
        ((stage.next A).wf.definition73AtomBranchPresentationFamily atom).definition73RegularContactStateSet epsilon := by
  let selection : Finset stage.data.incidence.Atom :=
    Finset.univ.filter (fun a => stage.atomMap a ∈ A)
  let child := generalCutOutputData stage.data stage.wf selection false
  let childWf := generalCutOutputData_wellFormed stage.data stage.wf selection false
  have transported := Section14CurrentFreeContact.fixedReader_regularContact
    stage.data stage.wf selection d epsilon (stage.rawReader state)
    stage.wf.definition73AtomBranchPresentationFamily childWf.definition73AtomBranchPresentationFamily contact
  change ∀ atom : child.incidence.Atom,
    q1217ActualOutputState stage.data stage.wf selection false d (stage.rawReader state) ∈
      (childWf.definition73AtomBranchPresentationFamily atom).definition73RegularContactStateSet epsilon at transported
  exact transported

private theorem contact_follow_contact {original : MoleculeData} {d : ℕ}
    (stage : q164ActualFixedStageData original d)
    (steps : List (Finset original.incidence.Atom × Finset original.incidence.Atom))
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d original.incidence)
    (contact : ∀ atom : stage.data.incidence.Atom,
      stage.rawReader state ∈
        (stage.wf.definition73AtomBranchPresentationFamily atom).definition73RegularContactStateSet epsilon) :
    ∀ atom : (contact_follow stage steps).data.incidence.Atom,
      (contact_follow stage steps).rawReader state ∈
        ((contact_follow stage steps).wf.definition73AtomBranchPresentationFamily atom).definition73RegularContactStateSet epsilon := by
  induction steps generalizing stage with
  | nil => exact contact
  | cons entry rest ih =>
      exact ih (stage.next entry.2) (next_contact stage entry.2 epsilon state contact)

/-- The original all-contact state produces canonical contact on every
calculated historical stage of this same tally. No current contact is an input. -/
theorem q164_actual_fixed_stage_contact_on_original_contact {d : ℕ}
    (data : MoleculeData) (wf : data.WellFormed)
    (T : data.incidence.proposition1217Tally) (count : ℕ)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (contact : ∀ atom : data.incidence.Atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    let stage := q164ActualFixedStageOfTally (d := d) data wf T count
    ∀ atom : stage.data.incidence.Atom,
      stage.rawReader state ∈
        (stage.wf.definition73AtomBranchPresentationFamily atom).definition73RegularContactStateSet epsilon := by
  intro stage
  have canonical : ∀ atom : data.incidence.Atom,
      state ∈ (wf.definition73AtomBranchPresentationFamily atom).definition73RegularContactStateSet epsilon := by
    intro atom
    rw [RawIncidence.Definition73AtomBranchPresentation.definition73RegularContactStateSet_eq_of_presentation
      wf.linePathWellFormed (wf.definition73AtomBranchPresentationFamily atom)
        (presentations atom) epsilon]
    exact contact atom
  exact contact_follow_contact (q164ActualFixedStageData.initial data wf d)
    (T.steps.take count) epsilon state canonical

/-- Every incident port of the historical stage reads exactly its decoded
original port phase on original regular contact. This is a supported
pointwise square, stronger than merely matching original segment labels. -/
theorem q164_actual_fixed_stage_port_phase_on_original_contact {d : ℕ}
    (data : MoleculeData) (wf : data.WellFormed)
    (T : data.incidence.proposition1217Tally) (count : ℕ)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (contact : ∀ atom : data.incidence.Atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    let stage := q164ActualFixedStageOfTally (d := d) data wf T count
    ∀ p : stage.data.incidence.Port,
      (stage.rawReader state).1 (stage.data.incidence.portEdge p) =
        state.1 (data.incidence.portEdge (stage.portMap p)) := by
  intro stage p
  exact (stage.rawReader_phase state (stage.data.incidence.portEdge p)).trans
    (wf.linePathWellFormed.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment
      presentations epsilon state contact (stage.edgeRead_port p))

/-- Canonical original actualSource supplies the contact and ALL-port
square on one common original null set; no native/source-law equality is assumed. -/
theorem q164_actual_fixed_stage_source_ae_contact_port_phase {d : ℕ}
    (data : MoleculeData) (wf : data.WellFormed)
    (T : data.incidence.proposition1217Tally) (count : ℕ) (epsilon : ℝ) :
    let stage := q164ActualFixedStageOfTally (d := d) data wf T count
    ∀ᵐ state ∂ActualNativeFreeSpine.actualSource data wf d epsilon,
      (∀ atom : stage.data.incidence.Atom,
        stage.rawReader state ∈
          (stage.wf.definition73AtomBranchPresentationFamily atom).definition73RegularContactStateSet epsilon) ∧
      (∀ p : stage.data.incidence.Port,
        (stage.rawReader state).1 (stage.data.incidence.portEdge p) =
          state.1 (data.incidence.portEdge (stage.portMap p))) := by
  intro stage
  filter_upwards [(ActualNativeFreeSpine.canonicalSchedule wf).ae_definition73ScheduledRegularJointMeasure_contact
    (d := d) wf.linePathWellFormed wf.definition73AtomBranchPresentationFamily epsilon] with state contact
  exact ⟨q164_actual_fixed_stage_contact_on_original_contact data wf T count epsilon state
    wf.definition73AtomBranchPresentationFamily contact,
    q164_actual_fixed_stage_port_phase_on_original_contact data wf T count epsilon state
      wf.definition73AtomBranchPresentationFamily contact⟩

end
end Boltzmann.HardSphere
