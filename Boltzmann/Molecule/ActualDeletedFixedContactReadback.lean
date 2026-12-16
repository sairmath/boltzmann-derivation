module

public import Boltzmann.Molecule.ActualDeletedFixedCopies
public import Boltzmann.Molecule.ActualODeletionZeroExpansion
public import Boltzmann.Molecule.Definition814GeneralCutRegularContactSupport

/-!
# Actual deleted-source fixed-copy pairing

The mapped original anchor need not remain a bond, nor be the target's
chosen anchor. Both actual edges lie in the SAME target maximal O class.
The existing all-edge phase identity on genuine target regular-contact
states therefore compares their values directly, including free ends.
Apply that pointwise result under the OWN scheduled target contact source,
then to an arbitrary joint test retaining its complete state and Q.
No vector-only null set, independent root-volume replacement, source
regularity at the removed reference clock, or anchor-edge equality is used.
This supplies the surviving new-fixed tuple, not the remaining native word.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualDeletedFixedContactReadback

open Classical MeasureTheory RawIncidence.OvSegment
open RawIncidence.OvSegment.AffectedSegmentPorts RawIncidence.OvSegment.GeneralCutAnchors
open RawIncidence.OvSegment.GeneralCutPhaseReader
open ActualDeletedCutAtomPortEquiv ActualDeletedFixedCopies ActualODeletionZeroExpansion
open scoped ENNReal

noncomputable section

private theorem anchor_class (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom)
    (edgeClass : AffectedOriginalClass wf.linePathWellFormed selection) :
    edgeClass.val = data.incidence.maximalOvSegmentOf
      (affectedAnchorBond wf.linePathWellFormed wf.parentAcyclic selection edgeClass).val.val := by
  apply data.incidence.eq_maximalOvSegmentOf_of_mem
  rw [← canonicalOriginalSegment_edges wf.linePathWellFormed edgeClass.val, List.mem_toFinset]
  exact (mem_bondsInSegment _ _).mp
    (affectedAnchorBond wf.linePathWellFormed wf.parentAcyclic selection edgeClass).property

/-- The actual zero-expanded source copy reads the SAME phase as its
surviving target copy on every genuine TARGET regular-contact state. -/
theorem surviving_newFixed_phase_eq_of_regular
    {source target : MoleculeData} {d : ℕ}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (outside : deletion.site.atom ∉ selection)
    (copy : {copy : NewFixedCopies source deletion.sourceWellFormed selection //
      copyOriginalAtom source deletion.sourceWellFormed selection copy ≠ deletion.site.atom})
    (presentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d target.incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    generalCutPhaseReader deletion.sourceWellFormed.linePathWellFormed
      deletion.sourceWellFormed.parentAcyclic selection d (zeroExpansion deletion state).1
      (newFixedEdge source deletion.sourceWellFormed selection copy.val).val =
    generalCutPhaseReader deletion.targetWellFormed.linePathWellFormed
      deletion.targetWellFormed.parentAcyclic (targetSelection deletion selection) d state.1
      (newFixedEdge target deletion.targetWellFormed (targetSelection deletion selection)
        (deletedNewFixedCopyEquiv deletion selection outside copy)).val := by
  rw [generalCutPhaseReader_fixed, newFixedEdge_decode,
    generalCutPhaseReader_fixed, newFixedEdge_decode]
  change state.1 (deletion.edgeMap
      (affectedAnchorBond deletion.sourceWellFormed.linePathWellFormed
        deletion.sourceWellFormed.parentAcyclic selection copy.val.1).val.val) =
    state.1 (affectedAnchorBond deletion.targetWellFormed.linePathWellFormed
      deletion.targetWellFormed.parentAcyclic (targetSelection deletion selection)
      (deletedNewFixedCopyEquiv deletion selection outside copy).1).val.val
  apply deletion.targetWellFormed.linePathWellFormed.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment
    presentations epsilon state regular
  apply (target.incidence.maximalOvSegmentEdges_eq_iff _ _).mp
  change (target.incidence.maximalOvSegmentOf _).val =
    (target.incidence.maximalOvSegmentOf _).val
  apply congrArg (fun edgeClass : target.incidence.CSkeletonEdge => edgeClass.val)
  calc
    _ = deletion.cSkeletonEdgeEquiv copy.val.1.val :=
      (deletion.cSkeletonEdgeEquiv_maximalOvSegmentOf _).symm.trans
        (congrArg deletion.cSkeletonEdgeEquiv
          (anchor_class source deletion.sourceWellFormed selection copy.val.1).symm)
    _ = (deletedNewFixedCopyEquiv deletion selection outside copy).1.val :=
      (deletedNewFixedCopyEquiv_class deletion selection outside copy).symm
    _ = _ := anchor_class target deletion.targetWellFormed
      (targetSelection deletion selection) _

/-- One OWN target contact-source null set supplies all surviving copies;
no null set is imported from a vector-only or ambient measure. -/
theorem ae_joint_surviving_newFixed_phase
    {source target : MoleculeData} {d : ℕ}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (outside : deletion.site.atom ∉ selection)
    (schedule : target.incidence.Definition73AtomLinearization)
    (presentations : target.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    ∀ᵐ state ∂schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon,
      ∀ copy : {copy : NewFixedCopies source deletion.sourceWellFormed selection //
        copyOriginalAtom source deletion.sourceWellFormed selection copy ≠ deletion.site.atom},
      generalCutPhaseReader deletion.sourceWellFormed.linePathWellFormed
        deletion.sourceWellFormed.parentAcyclic selection d (zeroExpansion deletion state).1
        (newFixedEdge source deletion.sourceWellFormed selection copy.val).val =
      generalCutPhaseReader deletion.targetWellFormed.linePathWellFormed
        deletion.targetWellFormed.parentAcyclic (targetSelection deletion selection) d state.1
        (newFixedEdge target deletion.targetWellFormed (targetSelection deletion selection)
          (deletedNewFixedCopyEquiv deletion selection outside copy)).val := by
  filter_upwards [schedule.ae_definition73ScheduledRegularJointMeasure_contact
    deletion.targetWellFormed.linePathWellFormed presentations epsilon] with state regular
  exact fun copy => surviving_newFixed_phase_eq_of_regular
    deletion selection outside copy presentations epsilon state regular

/-- Actual joint integral substitution for the complete surviving fixed
tuple. The test retains the SAME target state, hence any complete restored
Q and all signed clocks; no marginal/source equality is a premise. -/
theorem lintegral_joint_surviving_newFixed_phase
    {source target : MoleculeData} {d : ℕ}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (outside : deletion.site.atom ∉ selection)
    (schedule : target.incidence.Definition73AtomLinearization)
    (presentations : target.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (F : Definition73AllEdgeRealAssociatedVariables d target.incidence →
      ({copy : NewFixedCopies source deletion.sourceWellFormed selection //
        copyOriginalAtom source deletion.sourceWellFormed selection copy ≠ deletion.site.atom} →
        PhasePoint d) → ℝ≥0∞) :
    (∫⁻ state, F state (fun copy =>
      generalCutPhaseReader deletion.sourceWellFormed.linePathWellFormed
        deletion.sourceWellFormed.parentAcyclic selection d (zeroExpansion deletion state).1
        (newFixedEdge source deletion.sourceWellFormed selection copy.val).val)
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
    ∫⁻ state, F state (fun copy =>
      generalCutPhaseReader deletion.targetWellFormed.linePathWellFormed
        deletion.targetWellFormed.parentAcyclic (targetSelection deletion selection) d state.1
        (newFixedEdge target deletion.targetWellFormed (targetSelection deletion selection)
          (deletedNewFixedCopyEquiv deletion selection outside copy)).val)
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
  apply lintegral_congr_ae
  filter_upwards [ae_joint_surviving_newFixed_phase
    deletion selection outside schedule presentations epsilon] with state same
  exact congrArg (F state) (funext same)

end

end Boltzmann.Molecule.ActualDeletedFixedContactReadback
