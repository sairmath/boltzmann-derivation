module

public import Boltzmann.Molecule.ActualDeletedFreePhaseReadback
public import Boltzmann.Molecule.ActualDeletedComplementSource
public import Boltzmann.Molecule.ActualDeletedRegularExtensions
public import Boltzmann.Molecule.Definition814GeneralCutOutputKernelComposition
public import Boltzmann.Molecule.Definition73ScheduledJointSupport

/-!
# Actual complement-source free-state readback

The same actual all-selected chart transfers regular contact from the free
output to the deleted molecule. C2171 then identifies every free phase,
including old empty edges; the actual retained atom equivalence identifies
every signed clock. The AE statement uses the OWN scheduled free source.

No source-law, phase-alignment, fullness, {2} shape or no-extra conclusion is
assumed. Every genuine extra tuple is allowed, with one own-source AE set
working simultaneously for all extra tuples. The zero-extra APIs remain
available for the mixed-{2} consumer. This does not normalize any source.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ReviewerP814MixedTwoFreeReadback

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open ActualDeletedCutAtomPortEquiv ActualDeletedFullSelection
open ActualDeletedFreeState ActualDeletedRegularExtensions ActualAllSelectedState
open ActualDeletedComplementSource ActualDeletedFreePhaseReadback ActualODeletionZeroExpansion
open GeneralCutOutputKernelComposition

noncomputable section
attribute [local instance] Classical.propDecidable

-- Expose only the cast used by C2189, with the same equality-elimination
-- definition; these lemmas introduce no new coordinate or source choice.
private def stateOfEq (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (same : selection = Finset.univ) (d : ℕ) :
    Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wf selection true).incidence ≃ᵐ
      Definition73AllEdgeRealAssociatedVariables d data.incidence := by
  subst selection
  exact allSelectedFreeStateEquiv data wf d

private theorem stateOfEq_regular (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (same : selection = Finset.univ) {d : ℕ}
    (pA : (generalCutOutputData data wf selection true).incidence.Definition73AtomBranchPresentationFamily)
    (pM : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf selection true).incidence) :
    (∀ atom, stateOfEq data wf selection same d state ∈
      (pM atom).definition73RegularContactStateSet epsilon) ↔
    (∀ atom, state ∈ (pA atom).definition73RegularContactStateSet epsilon) := by
  subst selection
  exact all_regularContact_allSelectedFreeState_iff data wf pA pM epsilon state

private theorem stateOfEq_reader (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (same : selection = Finset.univ) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf selection true).incidence) :
    generalCutOutputState data wf selection true
      (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic selection
        (stateOfEq data wf selection same d state)) = state := by
  subst selection
  have inverse := allSelectedFreeStateEquiv_symm data wf
    (allSelectedFreeStateEquiv data wf d state)
  rw [MeasurableEquiv.symm_apply_apply] at inverse
  exact inverse.symm

private theorem stateOfEq_time (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (same : selection = Finset.univ) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf selection true).incidence)
    (atom : (generalCutOutputData data wf selection true).incidence.Atom) :
    (stateOfEq data wf selection same d state).2
      (generalCutOutputAtomEquiv data wf selection true atom).val = state.2 atom := by
  subst selection
  exact allSelectedFreeStateEquiv_time data wf state atom

variable {source target : MoleculeData} {d : ℕ} (deletion : ODeletion source target)

local notation "S" => Finset.univ.erase deletion.site.atom
local notation "A" => MoleculeData.incidence
  (generalCutOutputData source deletion.sourceWellFormed S true)
local notation "Extra" => {edge : target.incidence.Edge //
  (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
    target.incidence.edgeForm edge = EdgeForm.emptyEnd}

/-- Genuine contact support transfers to the same whole deleted state; the
target presentation may be any genuine family and the actual extra-empty
phases may be arbitrary, without an alignment premise. -/
theorem target_regular_of_free_regular_extra
    (pA : (A).Definition73AtomBranchPresentationFamily)
    (pTarget : target.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d A)
    (extra : Extra → PhasePoint d)
    (regular : ∀ atom, state ∈ (pA atom).definition73RegularContactStateSet epsilon) :
    ∀ atom, deletedWholeStateEquiv deletion d (state, extra) ∈
      (pTarget atom).definition73RegularContactStateSet epsilon := by
  let wfB := generalCutOutputData_wellFormed target deletion.targetWellFormed
    (targetSelection deletion S) true
  let pB := wfB.definition73AtomBranchPresentationFamily
  let stateB := deletedFreeStateEquiv deletion S (Finset.notMem_erase _ _) d (state, extra)
  have regularB : ∀ atom, stateB ∈ (pB atom).definition73RegularContactStateSet epsilon :=
    (all_regularContact_deletedFreeState_iff deletion S (Finset.notMem_erase _ _)
      pA pB epsilon state extra).mpr regular
  exact (stateOfEq_regular target deletion.targetWellFormed (targetSelection deletion S)
    (targetSelection_erase_site_eq_univ deletion) pB pTarget epsilon stateB).mpr regularB

/-- The original zero-extra contact API is the literal specialization of
the arbitrary-extra transport; no empty-carrier premise is needed. -/
theorem target_regular_of_free_regular
    (pA : (A).Definition73AtomBranchPresentationFamily)
    (pTarget : target.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d A)
    (regular : ∀ atom, state ∈ (pA atom).definition73RegularContactStateSet epsilon) :
    ∀ atom, deletedWholeStateEquiv deletion d (state, fun _ => 0) ∈
      (pTarget atom).definition73RegularContactStateSet epsilon :=
  target_regular_of_free_regular_extra deletion pA pTarget epsilon state (fun _ => 0) regular

/-- On the actual free contact support, reading the zero-expanded deleted
state through the ORIGINAL cut reproduces the complete supplied free state,
for every genuine extra-empty phase tuple. -/
theorem free_readback_of_regular_extra
    (pA : (A).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d A)
    (extra : Extra → PhasePoint d)
    (regular : ∀ atom, state ∈ (pA atom).definition73RegularContactStateSet epsilon) :
    (generalCutJointOutputState source deletion.sourceWellFormed S
      (generalCutOriginalState deletion.sourceWellFormed.linePathWellFormed
        deletion.sourceWellFormed.parentAcyclic S
        (zeroExpansion deletion (deletedWholeStateEquiv deletion d (state, extra))))).1 =
      state := by
  let stateB := deletedFreeStateEquiv deletion S (Finset.notMem_erase _ _) d (state, extra)
  let whole := deletedWholeStateEquiv deletion d (state, extra)
  let pTarget := deletion.targetWellFormed.definition73AtomBranchPresentationFamily
  have regularTarget := target_regular_of_free_regular_extra deletion pA pTarget epsilon state extra regular
  have targetRead := stateOfEq_reader target deletion.targetWellFormed
    (targetSelection deletion S) (targetSelection_erase_site_eq_univ deletion) stateB
  change generalCutOutputState target deletion.targetWellFormed (targetSelection deletion S) true
    (generalCutOriginalState deletion.targetWellFormed.linePathWellFormed
      deletion.targetWellFormed.parentAcyclic (targetSelection deletion S) whole) = stateB at targetRead
  change generalCutOutputState source deletion.sourceWellFormed S true
    (generalCutOriginalState deletion.sourceWellFormed.linePathWellFormed
      deletion.sourceWellFormed.parentAcyclic S (zeroExpansion deletion whole)) = state
  apply Prod.ext
  · funext edge
    have same := free_phase_eq_of_regular deletion S (Finset.notMem_erase _ _)
      pTarget epsilon whole regularTarget (Sum.inl edge)
    change (generalCutOutputState target deletion.targetWellFormed (targetSelection deletion S) true
        (generalCutOriginalState deletion.targetWellFormed.linePathWellFormed
          deletion.targetWellFormed.parentAcyclic (targetSelection deletion S) whole)).1
        (ActualDeletedFreeEdgeEquiv.deletedFreeCutEdgeEquiv deletion S
          (Finset.notMem_erase _ _) (Sum.inl edge)) =
      (generalCutOutputState source deletion.sourceWellFormed S true
        (generalCutOriginalState deletion.sourceWellFormed.linePathWellFormed
          deletion.sourceWellFormed.parentAcyclic S (zeroExpansion deletion whole))).1 edge at same
    rw [targetRead] at same
    exact same.symm.trans (deletedFreeStateEquiv_phase_old deletion S
      (Finset.notMem_erase _ _) state extra edge)
  · funext atom
    let original := (generalCutOutputAtomEquiv source deletion.sourceWellFormed S true atom).val
    have retained : original ≠ deletion.site.atom := by
      exact (Finset.mem_erase.mp (of_decide_eq_true
        (generalCutOutputAtomEquiv source deletion.sourceWellFormed S true atom).property)).1
    change (if h : original = deletion.site.atom then (0 : ℝ)
      else whole.2 (deletion.atomEquiv ⟨original, h⟩)) = state.2 atom
    rw [dite_eq_right retained]
    have decoded := cutRetainedAtomEquiv_decode deletion S true ⟨atom, retained⟩
    change (generalCutOutputAtomEquiv target deletion.targetWellFormed
      (targetSelection deletion S) true (freeCutAtomEquiv deletion S
        (Finset.notMem_erase _ _) atom)).val = deletion.atomEquiv ⟨original, retained⟩ at decoded
    rw [← decoded]
    have timeRead := stateOfEq_time target deletion.targetWellFormed
      (targetSelection deletion S) (targetSelection_erase_site_eq_univ deletion) stateB
      (freeCutAtomEquiv deletion S (Finset.notMem_erase _ _) atom)
    exact timeRead.trans (deletedFreeStateEquiv_time deletion S
      (Finset.notMem_erase _ _) state extra atom)

/-- The original zero-extra complete-state readback API remains unchanged. -/
theorem free_readback_of_regular
    (pA : (A).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d A)
    (regular : ∀ atom, state ∈ (pA atom).definition73RegularContactStateSet epsilon) :
    (generalCutJointOutputState source deletion.sourceWellFormed S
      (generalCutOriginalState deletion.sourceWellFormed.linePathWellFormed
        deletion.sourceWellFormed.parentAcyclic S
        (zeroExpansion deletion (deletedWholeStateEquiv deletion d (state, fun _ => 0))))).1 =
      state :=
  free_readback_of_regular_extra deletion pA epsilon state (fun _ => 0) regular

/-- One actual FREE-source contact event supplies the complete readback for
ALL extra tuples simultaneously. No fixed-extra null set is traced onto a
correlated parameter, and no source is normalized. -/
theorem ae_free_readback_all_extra
    (scheduleA : (A).Definition73AtomLinearization)
    (pA : (A).Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    ∀ᵐ state ∂scheduleA.definition73ScheduledRegularJointMeasure (d := d) pA epsilon,
      ∀ extra : Extra → PhasePoint d,
      (generalCutJointOutputState source deletion.sourceWellFormed S
        (generalCutOriginalState deletion.sourceWellFormed.linePathWellFormed
          deletion.sourceWellFormed.parentAcyclic S
          (zeroExpansion deletion (deletedWholeStateEquiv deletion d (state, extra))))).1 =
        state := by
  filter_upwards [scheduleA.ae_definition73ScheduledRegularJointMeasure_contact
    (generalCutOutputData_wellFormed source deletion.sourceWellFormed S true).linePathWellFormed
    pA epsilon] with state regular
  exact fun extra => free_readback_of_regular_extra deletion pA epsilon state extra regular

/-- The zero-extra AE API is a specialization on that SAME actual free-source
event, without transferring an ambient fixed-volume null set. -/
theorem ae_free_readback
    (scheduleA : (A).Definition73AtomLinearization)
    (pA : (A).Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    ∀ᵐ state ∂scheduleA.definition73ScheduledRegularJointMeasure (d := d) pA epsilon,
      (generalCutJointOutputState source deletion.sourceWellFormed S
        (generalCutOriginalState deletion.sourceWellFormed.linePathWellFormed
          deletion.sourceWellFormed.parentAcyclic S
          (zeroExpansion deletion (deletedWholeStateEquiv deletion d (state, fun _ => 0))))).1 =
        state := by
  filter_upwards [ae_free_readback_all_extra deletion scheduleA pA epsilon] with state read
  exact read (fun _ => 0)

end

end Boltzmann.Molecule.ReviewerP814MixedTwoFreeReadback
