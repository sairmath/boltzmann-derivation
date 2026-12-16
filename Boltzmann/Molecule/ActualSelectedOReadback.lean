module

public import Boltzmann.Molecule.ActualNativeKeptFreeReadback
public import Boltzmann.Molecule.ActualNormalThreeAngularChart
public import Boltzmann.Molecule.ActualComplementCopiedFixed

/-!
# Pointwise selected-O readback from the restored ORIGINAL graph

Original all-atom regularity of the literal restore implies regularity
of its SAME deleted whole state. The existing actual
all-selected and old-plus-empty charts then imply regularity of the supplied
free input. The original arbitrary-extra free reader therefore returns that
input, unchanged by restoration of the one deleted signed clock.

No own-source AE event is transferred, no free-input regularity is assumed,
and no source, shape, fullness, positive epsilon, incoming orientation or
matching-family premise is added. The actual old edge, extra phase and theta
are unchanged. This is a pointwise coordinate lemma, not a selected trace,
integrated angular, finite-mass or sharp (9.77) estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSelectedOReadback

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualDeletedCutAtomPortEquiv ActualDeletedFullSelection ActualAllSelectedState
open ActualDeletedFreeState ActualDeletedRegularExtensions ActualDeletedComplementSource
open ActualODeletionZeroExpansion ActualNormalThreeAngularChart ActualNativeKeptFreeReadback
open ActualComplementCopiedFixed ReviewerP814MixedTwoFreeReadback

noncomputable section

-- The SAME equality-elimination cast as the actual whole-deleted chart.
-- No private production identifier is accessed or new chart law assumed.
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

variable {source target : MoleculeData} (deletion : ODeletion source target)

local notation "S" => Finset.univ.erase deletion.site.atom
local notation "A" => MoleculeData.incidence
  (generalCutOutputData source deletion.sourceWellFormed S true)
local notation "Extra" => {edge : target.incidence.Edge //
  (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
    target.incidence.edgeForm edge = EdgeForm.emptyEnd}

private theorem free_regular_of_target_regular_extra {d : ℕ}
    (pA : (A).Definition73AtomBranchPresentationFamily)
    (pTarget : target.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d A)
    (extra : Extra → PhasePoint d)
    (regular : ∀ atom, deletedWholeStateEquiv deletion d (state, extra) ∈
      (pTarget atom).definition73RegularContactStateSet epsilon) :
    ∀ atom, state ∈ (pA atom).definition73RegularContactStateSet epsilon := by
  let wfB := generalCutOutputData_wellFormed target deletion.targetWellFormed
    (targetSelection deletion S) true
  let pB := wfB.definition73AtomBranchPresentationFamily
  let stateB := deletedFreeStateEquiv deletion S (Finset.notMem_erase _ _) d (state, extra)
  have regularB : ∀ atom, stateB ∈ (pB atom).definition73RegularContactStateSet epsilon :=
    (stateOfEq_regular target deletion.targetWellFormed (targetSelection deletion S)
      (targetSelection_erase_site_eq_univ deletion) pB pTarget epsilon stateB).mp regular
  exact (all_regularContact_deletedFreeState_iff deletion S (Finset.notMem_erase _ _)
    pA pB epsilon state extra).mp regularB

private theorem stateTransport_update_deleted_clock {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) (time : ℝ) :
    deletion.definition73RealAssociatedStateTransport
        (state.1, Function.update state.2 deletion.site.atom time) =
      deletion.definition73RealAssociatedStateTransport state := by
  apply Prod.ext
  · rfl
  · funext atom
    change Function.update state.2 deletion.site.atom time
      (deletion.atomEquiv.symm atom).val = state.2 (deletion.atomEquiv.symm atom).val
    exact Function.update_of_ne (deletion.atomEquiv.symm atom).property time state.2

/-- If the actual restored ORIGINAL state lies in its genuine all-regular
graph, the complete actual free reader returns the SAME supplied input.
Regularity of that input is derived, not a premise. Every old edge, signed
angular clock, collision normal, velocity, dimension and real epsilon is kept. -/
theorem freeReader_restore_of_original_regular {d : ℕ}
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (old : (A).Edge) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d A)
    (theta : AngularVariables d)
    (regular : ∀ atom, restore deletion old epsilon state theta ∈
      (presentations atom).definition73RegularContactStateSet epsilon) :
    freeReader source deletion.sourceWellFormed S d
      (restore deletion old epsilon state theta) = state := by
  let phase : PhasePoint d :=
    ((state.1 old).1 + theta.1 • ((state.1 old).2 - theta.2.2) -
      epsilon • (theta.2.1 : Velocity d), theta.2.2)
  let whole := deletedWholeStateEquiv deletion d (state, fun _ => phase)
  let expanded := zeroExpansion deletion whole
  let pTarget := deletion.targetWellFormed.definition73AtomBranchPresentationFamily
  let wfA := generalCutOutputData_wellFormed source deletion.sourceWellFormed S true
  let pA := wfA.definition73AtomBranchPresentationFamily
  have transported : deletion.definition73RealAssociatedStateTransport
      (restore deletion old epsilon state theta) = whole :=
    (stateTransport_update_deleted_clock deletion expanded theta.1).trans
      (stateTransport_zeroExpansion deletion whole)
  have targetRegular := deletion.all_mem_regularContactStateSet_upperRepresentativePhaseTransport
    presentations pTarget epsilon (restore deletion old epsilon state theta) regular
  change ∀ atom, deletion.definition73RealAssociatedStateTransport
    (restore deletion old epsilon state theta) ∈
      (pTarget atom).definition73RegularContactStateSet epsilon at targetRegular
  rw [transported] at targetRegular
  have inputRegular := free_regular_of_target_regular_extra deletion pA pTarget epsilon
    state (fun _ => phase) targetRegular
  have read := free_readback_of_regular_extra deletion pA epsilon state
    (fun _ => phase) inputRegular
  have unchanged := free_reader_and_fixed_phase_update_deleted_clock deletion expanded theta.1
  exact unchanged.1.trans read

end

end Boltzmann.Molecule.ActualSelectedOReadback
