module

public import Boltzmann.Molecule.ActualNormalThreeClockSource
public import Boltzmann.Molecule.ActualNormalThreeIncomingPair
public import Boltzmann.Molecule.ActualPartnerClockAngular

/-!
# The actual normal-three source with its original angular clock restored

For THIS singleton-complement normal-three cut, the genuine complement-free
scheduled source and the literal partner phase come from the original source
law. Actual incoming-pair readback chooses an old-edge anchor independently
of the test. Tonelli and the genuine overlap-clock sphere formula then give
the full original-state angular pairing. Both branch orders are handled by
the actual clock's simultaneous-swap law, not a slot-alignment premise.
Every old phase, signed clock, original event and future dependence remains.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNormalThreeAngularSource

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualDeletedComplementSource ActualODeletionZeroExpansion
open ActualNormalThreeClockSource ActualNormalThreeIncomingPair ActualPartnerClockAngular
open OverlapClockKernel
open scoped ENNReal InnerProductSpace ProbabilityTheory

noncomputable section

private theorem phase_source_clock_angular {X : Type*} [MeasurableSpace X]
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (mu : Measure X) [SFinite mu] (anchor : X → PhasePoint d)
    (ha : Measurable anchor) (F : (PhasePoint d × X) × ℝ → ℝ≥0∞)
    (hF : Measurable F) :
    (∫⁻ phase : PhasePoint d, ∫⁻ state, ∫⁻ time,
      F ((phase, state), time)
        ∂overlapClockKernel d (epsilon, (anchor state, phase)) ∂mu ∂volume) =
    ENNReal.ofReal (epsilon ^ (d - 1)) *
      ∫⁻ state, ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
        ∫⁻ velocity : Velocity d,
          ENNReal.ofReal (-min (⟪(anchor state).2 - velocity,
            (omega : Velocity d)⟫_ℝ) 0) *
            F ((((anchor state).1 + time • ((anchor state).2 - velocity) -
              epsilon • (omega : Velocity d), velocity), state), time)
          ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume ∂mu := by
  let K : Kernel (PhasePoint d × X) ℝ := (overlapClockKernel d).comap
    (fun input => (epsilon, (anchor input.2, input.1)))
    (measurable_const.prodMk ((ha.comp measurable_snd).prodMk measurable_fst))
  letI := isSFiniteKernel_overlapClockKernel d
  letI : IsSFiniteKernel K := by dsimp only [K]; infer_instance
  have hi : Measurable (fun input : PhasePoint d × X =>
      ∫⁻ time, F (input, time)
        ∂overlapClockKernel d (epsilon, (anchor input.2, input.1))) := by
    simpa only [K, Kernel.comap_apply] using
      hF.lintegral_kernel_prod_right' (κ := K)
  calc
    _ = ∫⁻ state, ∫⁻ phase : PhasePoint d, ∫⁻ time, F ((phase, state), time)
        ∂overlapClockKernel d (epsilon, (anchor state, phase)) ∂volume ∂mu :=
      lintegral_lintegral_swap hi.aemeasurable
    _ = ∫⁻ state, ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
          ∫⁻ velocity : Velocity d,
            ENNReal.ofReal (-min (⟪(anchor state).2 - velocity,
              (omega : Velocity d)⟫_ℝ) 0) *
              F ((((anchor state).1 + time • ((anchor state).2 - velocity) -
                epsilon • (omega : Velocity d), velocity), state), time)
            ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume ∂mu := by
      apply lintegral_congr
      intro state
      have insertState : Measurable (fun input : PhasePoint d × ℝ =>
          ((input.1, state), input.2)) :=
        (measurable_fst.prodMk measurable_const).prodMk measurable_snd
      exact lintegral_phase_clock_fixedFirst_angular hd he (anchor state)
        (hF.comp insertState)
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private theorem measurable_expanded {source target : MoleculeData} {d : ℕ}
    (deletion : ODeletion source target) :
    Measurable (fun input : PhasePoint d × Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true).incidence =>
      zeroExpansion deletion
        (deletedWholeStateEquiv deletion d (input.2, fun _ => input.1))) := by
  have copies : Measurable (fun input : PhasePoint d ×
      Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true).incidence =>
      fun _ : {edge : target.incidence.Edge //
        (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
          target.incidence.edgeForm edge = .emptyEnd} => input.1) :=
    measurable_pi_lambda _ fun _ => measurable_fst
  exact (measurable_zeroExpansion deletion).comp
    ((deletedWholeStateEquiv deletion d).measurable.comp
      (measurable_snd.prodMk copies))

private theorem measurable_restored {source target : MoleculeData} {d : ℕ}
    (deletion : ODeletion source target) :
    Measurable (fun input :
      (PhasePoint d × Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true).incidence) × ℝ =>
      let expanded := zeroExpansion deletion
        (deletedWholeStateEquiv deletion d (input.1.2, fun _ => input.1.1))
      (expanded.1, Function.update expanded.2 deletion.site.atom input.2)) := by
  have expanded : Measurable (fun input :
      (PhasePoint d × Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true).incidence) × ℝ =>
      zeroExpansion deletion
        (deletedWholeStateEquiv deletion d (input.1.2, fun _ => input.1.1))) :=
    (measurable_expanded (d := d) deletion).comp measurable_fst
  apply Measurable.prodMk
  · exact measurable_fst.comp expanded
  · exact measurable_update'.comp
      ((measurable_snd.comp expanded).prodMk measurable_snd)

/-- The actual ORIGINAL source has one anchored angular integral over its
genuine complement-free source, with all original state coordinates retained.
The literal old anchor edge and incoming-pair orientation are chosen together
before dimension, epsilon and Q. The same witness also gives pointwise readback
in every dimension, for every complete free state and partner phase. No
source, slot, independence, finite-mass or normalized-remainder input occurs. -/
theorem exists_lintegral_original_eq_angular_with_incoming {source target : MoleculeData}
    (deletion : ODeletion source target)
    (shape : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
        Finset.univ Finset.univ)
    (schedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (scheduleA : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true).incidence.Definition73AtomLinearization)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (pA : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true).incidence.Definition73AtomBranchPresentationFamily) :
    let A := (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true).incidence
    ∃ (old : A.Edge) (swapped : Bool),
      (∀ (d : ℕ) (state : Definition73AllEdgeRealAssociatedVariables d A)
        (phase : PhasePoint d),
        (presentations deletion.site.atom).incomingPhasePair
          (zeroExpansion deletion
            (deletedWholeStateEquiv deletion d (state, fun _ => phase))).1 =
          if swapped then (phase, state.1 old) else (state.1 old, phase)) ∧
      ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ Q : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞,
      Measurable Q →
      let expanded := fun (phase : PhasePoint d)
        (state : Definition73AllEdgeRealAssociatedVariables d A) =>
        zeroExpansion deletion (deletedWholeStateEquiv deletion d (state, fun _ => phase))
      (∫⁻ state, Q state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
        ENNReal.ofReal (epsilon ^ (d - 1)) *
          ∫⁻ state, ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
            ∫⁻ velocity : Velocity d,
              ENNReal.ofReal (-min (⟪(state.1 old).2 - velocity,
                (omega : Velocity d)⟫_ℝ) 0) *
                Q ((expanded ((state.1 old).1 + time • ((state.1 old).2 - velocity) -
                    epsilon • (omega : Velocity d), velocity) state).1,
                  Function.update (expanded
                    ((state.1 old).1 + time • ((state.1 old).2 - velocity) -
                      epsilon • (omega : Velocity d), velocity) state).2
                    deletion.site.atom time)
              ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume
            ∂scheduleA.definition73ScheduledRegularJointMeasure pA epsilon := by
  intro A
  obtain ⟨_, _, old, _, _, _, _, order⟩ :=
    exists_incoming_pair deletion shape (presentations deletion.site.atom)
  obtain ⟨swapped, read⟩ : ∃ swapped : Bool,
      ∀ (d : ℕ) (state : Definition73AllEdgeRealAssociatedVariables d A)
        (phase : PhasePoint d),
        (presentations deletion.site.atom).incomingPhasePair
          (zeroExpansion deletion
            (deletedWholeStateEquiv deletion d (state, fun _ => phase))).1 =
          if swapped then (phase, state.1 old) else (state.1 old, phase) := by
    rcases order with ⟨_, _, read⟩ | ⟨_, _, read⟩
    · exact ⟨false, read⟩
    · exact ⟨true, read⟩
  refine ⟨old, swapped, read, ?_⟩
  intro d hd epsilon he Q hQ expanded
  let mu : Measure (Definition73AllEdgeRealAssociatedVariables d A) :=
    scheduleA.definition73ScheduledRegularJointMeasure pA epsilon
  letI : SFinite mu := scheduleA.sFinite_definition73ScheduledRegularJointMeasure pA epsilon
  let restored := fun (phase : PhasePoint d)
      (state : Definition73AllEdgeRealAssociatedVariables d A) (time : ℝ) =>
    ((expanded phase state).1,
      Function.update (expanded phase state).2 deletion.site.atom time)
  have restoredMeasurable : Measurable (fun input :
      (PhasePoint d × Definition73AllEdgeRealAssociatedVariables d A) × ℝ =>
      restored input.1.1 input.1.2 input.2) :=
    measurable_restored deletion
  have clockRead (phase : PhasePoint d)
      (state : Definition73AllEdgeRealAssociatedVariables d A) :
      overlapClockKernel d (epsilon,
        (presentations deletion.site.atom).incomingPhasePair (expanded phase state).1) =
      overlapClockKernel d (epsilon, (state.1 old, phase)) := by
    change overlapClockKernel d (epsilon,
      (presentations deletion.site.atom).incomingPhasePair
        (zeroExpansion deletion
          (deletedWholeStateEquiv deletion d (state, fun _ => phase))).1) = _
    rw [read d state phase]
    cases swapped with
    | false => rfl
    | true => exact overlapClockKernel_branchSwap epsilon (state.1 old, phase)
  have testMeasurable : Measurable (fun input :
      (PhasePoint d × Definition73AllEdgeRealAssociatedVariables d A) × ℝ =>
      Q (restored input.1.1 input.1.2 input.2)) := hQ.comp restoredMeasurable
  calc
    _ = ∫⁻ phase : PhasePoint d, ∫⁻ state, ∫⁻ time,
        Q (restored phase state time)
          ∂overlapClockKernel d (epsilon,
            (presentations deletion.site.atom).incomingPhasePair (expanded phase state).1)
          ∂mu ∂volume :=
      lintegral_original_eq_one_phase_time deletion shape schedule targetSchedule
        scheduleA presentations targetPresentations pA epsilon hQ
    _ = ∫⁻ phase : PhasePoint d, ∫⁻ state, ∫⁻ time,
        Q (restored phase state time)
          ∂overlapClockKernel d (epsilon, (state.1 old, phase)) ∂mu ∂volume := by
      apply lintegral_congr
      intro phase
      apply lintegral_congr
      intro state
      rw [clockRead phase state]
    _ = _ := phase_source_clock_angular hd he mu (fun state => state.1 old)
      ((measurable_pi_apply old).comp measurable_fst) _ testMeasurable

/-- The actual ORIGINAL source has one anchored angular integral over its
genuine complement-free source, with all original state coordinates retained.
The literal old anchor edge is chosen before dimension, epsilon and Q. No
source, slot, independence, finite-mass or normalized-remainder input occurs. -/
theorem exists_lintegral_original_eq_angular {source target : MoleculeData}
    (deletion : ODeletion source target)
    (shape : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
        Finset.univ Finset.univ)
    (schedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (scheduleA : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true).incidence.Definition73AtomLinearization)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (pA : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true).incidence.Definition73AtomBranchPresentationFamily) :
    let A := (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true).incidence
    ∃ old : A.Edge, ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ Q : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞,
      Measurable Q →
      let expanded := fun (phase : PhasePoint d)
        (state : Definition73AllEdgeRealAssociatedVariables d A) =>
        zeroExpansion deletion (deletedWholeStateEquiv deletion d (state, fun _ => phase))
      (∫⁻ state, Q state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
        ENNReal.ofReal (epsilon ^ (d - 1)) *
          ∫⁻ state, ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
            ∫⁻ velocity : Velocity d,
              ENNReal.ofReal (-min (⟪(state.1 old).2 - velocity,
                (omega : Velocity d)⟫_ℝ) 0) *
                Q ((expanded ((state.1 old).1 + time • ((state.1 old).2 - velocity) -
                    epsilon • (omega : Velocity d), velocity) state).1,
                  Function.update (expanded
                    ((state.1 old).1 + time • ((state.1 old).2 - velocity) -
                      epsilon • (omega : Velocity d), velocity) state).2
                    deletion.site.atom time)
              ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume
            ∂scheduleA.definition73ScheduledRegularJointMeasure pA epsilon := by
  intro A
  obtain ⟨old, _, _, law⟩ :=
    exists_lintegral_original_eq_angular_with_incoming deletion shape schedule
      targetSchedule scheduleA presentations targetPresentations pA
  exact ⟨old, law⟩

end

end Boltzmann.Molecule.ActualNormalThreeAngularSource
