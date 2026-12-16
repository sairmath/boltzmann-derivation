module

public import Boltzmann.Molecule.ActualNativeKeptFreeReadback
public import Boltzmann.Molecule.ActualNormalThreeAngularChart
public import Boltzmann.Molecule.ActualComplementCopiedFixed

/-!
# The selected angular step retains its actual free-state observation

The common own-free-source readback event holds for all angular variables
simultaneously. It is not a pointwise statement for arbitrary free states.
The complete two-variable source formula retains the selected flux, original
surface factor, and the SAME old-edge/incoming-order witness. Together with
the kept native joint formulas this supplies the local observation step of
the finite actual selected-spine trace; it asserts no unweighted marginal.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSelectedAngularFreeReadback

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualDeletedComplementSource ActualODeletionZeroExpansion
open ActualNativeKeptFreeReadback ActualNormalThreeAngularChart
open ActualComplementCopiedFixed ReviewerP814MixedTwoFreeReadback
open scoped ENNReal

noncomputable section

variable {source target : MoleculeData} (deletion : ODeletion source target)

local notation "S" => Finset.univ.erase deletion.site.atom
local notation "A" => MoleculeData.incidence
  (generalCutOutputData source deletion.sourceWellFormed S true)

/-- One common contact event on the actual free source supplies readback
for every old edge and every angular variable, including its signed clock. -/
theorem ae_freeReader_restore {d : ℕ}
    (scheduleA : (A).Definition73AtomLinearization)
    (pA : (A).Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    ∀ᵐ state ∂scheduleA.definition73ScheduledRegularJointMeasure (d := d) pA epsilon,
      ∀ (old : (A).Edge) (theta : AngularVariables d),
        freeReader source deletion.sourceWellFormed S d
          (restore deletion old epsilon state theta) = state := by
  filter_upwards [ae_free_readback_all_extra deletion scheduleA pA epsilon]
    with state read
  intro old theta
  let phase : PhasePoint d :=
    ((state.1 old).1 + theta.1 • ((state.1 old).2 - theta.2.2) -
      epsilon • (theta.2.1 : Velocity d), theta.2.2)
  let expanded := zeroExpansion deletion
    (deletedWholeStateEquiv deletion d (state, fun _ => phase))
  have unchanged :=
    free_reader_and_fixed_phase_update_deleted_clock deletion expanded theta.1
  exact unchanged.1.trans (read (fun _ => phase))

/-- Actual selected one-step source law with the SAME complete free-state
observation on both sides. Only its own source event is used; the angular
flux is retained and no probability, division or ambient AE premise occurs.
The old edge and incoming orientation precede d, epsilon and the test. -/
theorem exists_lintegral_original_eq_angular_joint
    (shape : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
        Finset.univ Finset.univ)
    (schedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (scheduleA : (A).Definition73AtomLinearization)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (pA : (A).Definition73AtomBranchPresentationFamily) :
    ∃ (old : (A).Edge) (swapped : Bool),
      (∀ (d : ℕ) (epsilon : ℝ)
        (state : Definition73AllEdgeRealAssociatedVariables d A)
        (theta : AngularVariables d),
        let phase : PhasePoint d :=
          ((state.1 old).1 + theta.1 • ((state.1 old).2 - theta.2.2) -
            epsilon • (theta.2.1 : Velocity d), theta.2.2)
        (presentations deletion.site.atom).incomingPhasePair
          (restore deletion old epsilon state theta).1 =
          if swapped then (phase, state.1 old) else (state.1 old, phase)) ∧
      ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ F : (Definition73AllEdgeRealAssociatedVariables d A ×
        Definition73AllEdgeRealAssociatedVariables d source.incidence) → ℝ≥0∞,
      Measurable F →
      (∫⁻ output,
        F (freeReader source deletion.sourceWellFormed S d output, output)
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
        ENNReal.ofReal (epsilon ^ (d - 1)) *
          ∫⁻ state, ∫⁻ theta,
            flux deletion old state theta *
              F (state, restore deletion old epsilon state theta)
            ∂angularMeasure d
          ∂scheduleA.definition73ScheduledRegularJointMeasure pA epsilon := by
  obtain ⟨old, swapped, _, incoming, law⟩ :=
    exists_lintegral_original_eq_angular_product_with_incoming deletion shape
      schedule targetSchedule scheduleA presentations targetPresentations pA
  refine ⟨old, swapped, incoming, ?_⟩
  intro d hd epsilon he F hF
  have observed : Measurable (fun output :
      Definition73AllEdgeRealAssociatedVariables d source.incidence =>
      F (freeReader source deletion.sourceWellFormed S d output, output)) :=
    hF.comp ((measurable_freeReader source deletion.sourceWellFormed S d).prodMk
      measurable_id)
  rw [law d hd epsilon he _ observed]
  apply congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (epsilon ^ (d - 1)) * value)
  apply lintegral_congr_ae
  filter_upwards [ae_freeReader_restore deletion scheduleA pA epsilon]
    with state read
  apply lintegral_congr
  intro theta
  rw [read old theta]

end

end Boltzmann.Molecule.ActualSelectedAngularFreeReadback
