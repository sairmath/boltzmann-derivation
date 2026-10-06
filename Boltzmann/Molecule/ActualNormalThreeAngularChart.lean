module

public import Boltzmann.Molecule.ActualNormalThreeAngularSource

/-!
# The actual normal-three angular state chart

Package the existing one-cut source law over the literal product of signed
time, unnormalized collision-sphere measure and partner-velocity volume.
The chart retains the complete actual complement state and restores only
the deleted original clock. Joint measurability lets the next actual cut
consume its full angular continuation, with its current dependent anchor.
No source, alignment, integrability or finite-mass premise is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNormalThreeAngularChart

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualDeletedComplementSource ActualODeletionZeroExpansion
open scoped ENNReal InnerProductSpace

noncomputable section

/-- The actual fresh signed time, collision normal and partner velocity. -/
abbrev AngularVariables (d : ℕ) :=
  ℝ × (HardSphere.CollisionNormal d × Velocity d)

/-- Independent angular base measure, with the ordinary unnormalized sphere. -/
def angularMeasure (d : ℕ) : Measure (AngularVariables d) :=
  (volume : Measure ℝ).prod
    ((HardSphere.collisionSphereMeasure d).prod (volume : Measure (Velocity d)))

/-- S-finiteness includes dimension zero; no angular carrier is assumed inhabited. -/
instance sFinite_angularMeasure (d : ℕ) : SFinite (angularMeasure d) := by
  unfold angularMeasure
  infer_instance

private theorem lintegral_angularMeasure {d : ℕ}
    (F : AngularVariables d → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ theta, F theta ∂angularMeasure d) =
      ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
        ∫⁻ velocity : Velocity d, F (time, (omega, velocity))
          ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume := by
  unfold angularMeasure
  rw [lintegral_prod _ hF.aemeasurable]
  apply lintegral_congr
  intro time
  exact lintegral_prod _
    (hF.comp (measurable_const.prodMk measurable_id)).aemeasurable

variable {source target : MoleculeData} (deletion : ODeletion source target)

local notation "A" => MoleculeData.incidence
  (generalCutOutputData source deletion.sourceWellFormed
    (Finset.univ.erase deletion.site.atom) true)

/-- The actual deleted-whole chart followed by original zero expansion and
the one original signed-clock update. All other coordinates remain literal. -/
def restore {d : ℕ} (old : (A).Edge) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d A)
    (theta : AngularVariables d) :
    Definition73AllEdgeRealAssociatedVariables d source.incidence :=
  let anchor := state.1 old
  let phase : PhasePoint d :=
    (anchor.1 + theta.1 • (anchor.2 - theta.2.2) -
      epsilon • (theta.2.1 : Velocity d), theta.2.2)
  let expanded := zeroExpansion deletion
    (deletedWholeStateEquiv deletion d (state, fun _ => phase))
  (expanded.1, Function.update expanded.2 deletion.site.atom theta.1)

/-- The single printed incoming negative flux at the CURRENT old-edge anchor. -/
def flux {d : ℕ} (old : (A).Edge)
    (state : Definition73AllEdgeRealAssociatedVariables d A)
    (theta : AngularVariables d) : ℝ≥0∞ :=
  ENNReal.ofReal (-min
    (⟪(state.1 old).2 - theta.2.2, (theta.2.1 : Velocity d)⟫_ℝ) 0)

/-- Joint measurability of the complete actual restoration, not only a
fixed-state angular slice. No positive-dimension or epsilon premise is needed. -/
theorem measurable_restore {d : ℕ} (old : (A).Edge) (epsilon : ℝ) :
    Measurable (fun point :
      Definition73AllEdgeRealAssociatedVariables d A × AngularVariables d =>
      restore deletion old epsilon point.1 point.2) := by
  let X := Definition73AllEdgeRealAssociatedVariables d A × AngularVariables d
  let phase : X → PhasePoint d := fun point =>
    ((point.1.1 old).1 + point.2.1 • ((point.1.1 old).2 - point.2.2.2) -
      epsilon • (point.2.2.1 : Velocity d), point.2.2.2)
  let expanded : X → Definition73AllEdgeRealAssociatedVariables d source.incidence :=
    fun point => zeroExpansion deletion
      (deletedWholeStateEquiv deletion d (point.1, fun _ => phase point))
  have hAnchor : Measurable (fun point : X => point.1.1 old) :=
    (measurable_pi_apply old).comp measurable_fst.fst
  have hTheta : Measurable (fun point : X => point.2) := measurable_snd
  have hTime : Measurable (fun point : X => point.2.1) := hTheta.fst
  have hVelocity : Measurable (fun point : X => (point.2.2.2 : Velocity d)) :=
    hTheta.snd.snd
  have hNormal : Measurable (fun point : X => (point.2.2.1 : Velocity d)) :=
    measurable_subtype_coe.comp hTheta.snd.fst
  have hRelative : Measurable (fun point : X =>
      ((point.1.1 old).2 - point.2.2.2 : Velocity d)) :=
    hAnchor.snd.sub hVelocity
  have hDisplacement : Measurable (fun point : X =>
      (point.2.1 • ((point.1.1 old).2 - point.2.2.2) : Position d)) :=
    hTime.smul hRelative
  have hPosition : Measurable (fun point : X =>
      ((point.1.1 old).1 + point.2.1 • ((point.1.1 old).2 - point.2.2.2) -
        epsilon • (point.2.2.1 : Velocity d) : Position d)) :=
    (hAnchor.fst.add hDisplacement).sub (hNormal.const_smul epsilon)
  have hPhase : Measurable phase := hPosition.prodMk hVelocity
  have hCopies : Measurable (fun point : X =>
      fun _ : {edge : target.incidence.Edge //
        (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
          target.incidence.edgeForm edge = .emptyEnd} => phase point) :=
    measurable_pi_lambda _ fun _ => hPhase
  have hInput : Measurable (fun point : X =>
      (point.1, fun _ : {edge : target.incidence.Edge //
        (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
          target.incidence.edgeForm edge = .emptyEnd} => phase point)) :=
    measurable_fst.prodMk hCopies
  have hExpanded : Measurable expanded :=
    (measurable_zeroExpansion deletion).comp
      ((deletedWholeStateEquiv deletion d).measurable.comp hInput)
  change Measurable (fun point : X =>
    ((expanded point).1, Function.update (expanded point).2 deletion.site.atom point.2.1))
  exact hExpanded.fst.prodMk
    (measurable_update'.comp (hExpanded.snd.prodMk hTime))

/-- The printed flux is jointly measurable in the retained state and all
three fresh angular coordinates, including the nonconstant old-edge anchor. -/
theorem measurable_flux {d : ℕ} (old : (A).Edge) :
    Measurable (fun point :
      Definition73AllEdgeRealAssociatedVariables d A × AngularVariables d =>
      flux deletion old point.1 point.2) := by
  let X := Definition73AllEdgeRealAssociatedVariables d A × AngularVariables d
  have hAnchor : Measurable (fun point : X => point.1.1 old) :=
    (measurable_pi_apply old).comp measurable_fst.fst
  have hTheta : Measurable (fun point : X => point.2) := measurable_snd
  have hRelative : Measurable (fun point : X =>
      ((point.1.1 old).2 - point.2.2.2 : Velocity d)) :=
    hAnchor.snd.sub hTheta.snd.snd
  have hNormal : Measurable (fun point : X => (point.2.2.1 : Velocity d)) :=
    measurable_subtype_coe.comp hTheta.snd.fst
  have hInner : Measurable (fun point : X =>
      (⟪(point.1.1 old).2 - point.2.2.2, (point.2.2.1 : Velocity d)⟫_ℝ : ℝ)) :=
    hRelative.inner hNormal
  exact ENNReal.measurable_ofReal.comp (hInner.min measurable_const).neg

private theorem measurable_weighted_restore {d : ℕ} (old : (A).Edge)
    (epsilon : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞)
    (hQ : Measurable Q) :
    Measurable (fun point :
      Definition73AllEdgeRealAssociatedVariables d A × AngularVariables d =>
      flux deletion (d := d) old point.1 point.2 *
        Q (restore deletion (d := d) old epsilon point.1 point.2)) := by
  have hRestore : Measurable (fun point :
      Definition73AllEdgeRealAssociatedVariables d A × AngularVariables d =>
      restore deletion (d := d) old epsilon point.1 point.2) :=
    measurable_restore deletion (d := d) old epsilon
  have hFlux : Measurable (fun point :
      Definition73AllEdgeRealAssociatedVariables d A × AngularVariables d =>
      flux deletion (d := d) old point.1 point.2) :=
    measurable_flux deletion (d := d) old
  exact hFlux.mul (hQ.comp hRestore)

private theorem iterated_restore_eq_product {d : ℕ} (old : (A).Edge)
    (epsilon : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞)
    (hQ : Measurable Q) (state : Definition73AllEdgeRealAssociatedVariables d A) :
    let expanded := fun phase : PhasePoint d =>
      zeroExpansion deletion (deletedWholeStateEquiv deletion d (state, fun _ => phase))
    (∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
      ∫⁻ velocity : Velocity d,
        ENNReal.ofReal (-min (⟪(state.1 old).2 - velocity,
          (omega : Velocity d)⟫_ℝ) 0) *
          Q ((expanded ((state.1 old).1 + time • ((state.1 old).2 - velocity) -
              epsilon • (omega : Velocity d), velocity)).1,
            Function.update (expanded
              ((state.1 old).1 + time • ((state.1 old).2 - velocity) -
                epsilon • (omega : Velocity d), velocity)).2 deletion.site.atom time)
        ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume) =
      ∫⁻ theta, flux deletion old state theta * Q (restore deletion old epsilon state theta)
        ∂angularMeasure d := by
  intro expanded
  let F : AngularVariables d → ℝ≥0∞ := fun theta =>
    flux deletion (d := d) old state theta *
      Q (restore deletion (d := d) old epsilon state theta)
  have hInsert : Measurable (fun theta : AngularVariables d => (state, theta)) :=
    measurable_const.prodMk measurable_id
  have hF : Measurable F :=
    (measurable_weighted_restore deletion (d := d) old epsilon Q hQ).comp
      (f := fun theta : AngularVariables d => (state, theta)) hInsert
  simpa only [F, flux, restore, expanded] using (lintegral_angularMeasure F hF).symm

/-- The existing actual one-cut source law with its SAME old-edge witness
and ordered-or-swapped incoming readback, now on the literal angular product
measure. The SAME old edge and Bool orientation are chosen before dimension,
epsilon and Q. Restored readback retains the swapped order explicitly; no
ordered-flux equality or unchanged-normal identification is asserted. -/
theorem exists_lintegral_original_eq_angular_product_with_incoming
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
      (∀ (d : ℕ) (state : Definition73AllEdgeRealAssociatedVariables d A)
        (phase : PhasePoint d),
        (presentations deletion.site.atom).incomingPhasePair
          (zeroExpansion deletion
            (deletedWholeStateEquiv deletion d (state, fun _ => phase))).1 =
          if swapped then (phase, state.1 old) else (state.1 old, phase)) ∧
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
      ∀ Q : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞,
      Measurable Q →
      (∫⁻ state, Q state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
        ENNReal.ofReal (epsilon ^ (d - 1)) *
          ∫⁻ state, ∫⁻ theta,
            flux deletion old state theta * Q (restore deletion old epsilon state theta)
            ∂angularMeasure d
          ∂scheduleA.definition73ScheduledRegularJointMeasure pA epsilon := by
  obtain ⟨old, swapped, read, law⟩ :=
    ActualNormalThreeAngularSource.exists_lintegral_original_eq_angular_with_incoming
      deletion shape schedule targetSchedule scheduleA presentations targetPresentations pA
  refine ⟨old, swapped, read, ?_, ?_⟩
  · intro d epsilon state theta phase
    exact read d state phase
  · intro d hd epsilon he Q hQ
    have regroup := lintegral_congr
      (μ := scheduleA.definition73ScheduledRegularJointMeasure (d := d) pA epsilon)
      (fun state => iterated_restore_eq_product deletion old epsilon Q hQ state)
    exact (law d hd epsilon he Q hQ).trans
      (congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (epsilon ^ (d - 1)) * value) regroup)

/-- The existing actual one-cut source law with its SAME old-edge witness
and complete test, now on the literal angular product measure. The witness
is chosen before dimension, epsilon and Q, ready for a second actual cut. -/
theorem exists_lintegral_original_eq_angular_product
    (shape : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
        Finset.univ Finset.univ)
    (schedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (scheduleA : (A).Definition73AtomLinearization)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (pA : (A).Definition73AtomBranchPresentationFamily) :
    ∃ old : (A).Edge, ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ Q : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞,
      Measurable Q →
      (∫⁻ state, Q state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
        ENNReal.ofReal (epsilon ^ (d - 1)) *
          ∫⁻ state, ∫⁻ theta,
            flux deletion old state theta * Q (restore deletion old epsilon state theta)
            ∂angularMeasure d
          ∂scheduleA.definition73ScheduledRegularJointMeasure pA epsilon := by
  obtain ⟨old, _, _, _, law⟩ :=
    exists_lintegral_original_eq_angular_product_with_incoming deletion shape schedule
      targetSchedule scheduleA presentations targetPresentations pA
  exact ⟨old, law⟩

end

end Boltzmann.Molecule.ActualNormalThreeAngularChart
