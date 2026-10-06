module

public import Boltzmann.Molecule.ActualSingletonComplementEmpty
public import Boltzmann.Molecule.ActualDeletedComplementSource

/-!
# Actual normal-three complement source with one genuine partner phase

The shape is that of THIS singleton-complement fixed output. Its actual
replacement geometry proves that Extra has exactly one member. The complete
Extra product source therefore becomes ordinary volume in one phase, with
scalar one. Original clock restoration and the actual old complement-free
source stay intact; no rest-mass or source-law hypothesis is introduced.
This supplies the real one-partner phase source for the native normal O step,
not the unresolved identification of all canonical native slots or words.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNormalThreeComplementSource

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualDeletedComplementSource ActualSingletonComplementEmpty
open ActualODeletionZeroExpansion HistoricalClockProduct
open scoped ENNReal ProbabilityTheory

noncomputable section
attribute [local instance] Classical.propDecidable Fintype.ofFinite

/-- For this actual normal-three cut, the original source uses exactly one
partner phase volume and the actual complement-free source. The partner is
not a chosen ambient coordinate and no singleton or mass premise is supplied.
The whole original test is evaluated after genuine deleted-clock restoration. -/
theorem lintegral_original_eq_one_phase_clock
    {source target : MoleculeData} {d : ℕ} (deletion : ODeletion source target)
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
      (Finset.univ.erase deletion.site.atom) true).incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    {Q : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    let chart := (definition73AtomOutputHistoryMeasurableEquiv
      deletion.sourceWellFormed.linePathWellFormed presentations).trans
        schedule.definition73GrowingHistoryTerminalMeasurableEquiv
    let restored := fun state : Definition73AllEdgeRealAssociatedVariables d target.incidence =>
      clockBlockObservable schedule deletion.sourceWellFormed.linePathWellFormed
        presentations {schedule.indexOf deletion.site.atom} epsilon source.incidence.atomCount
        le_rfl (fun history => Q (chart.symm history)) (chart (zeroExpansion deletion state))
    (∫⁻ state, Q state ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ phase : PhasePoint d, ∫⁻ state,
        restored (deletedWholeStateEquiv deletion d (state, fun _ => phase))
          ∂scheduleA.definition73ScheduledRegularJointMeasure pA epsilon ∂volume := by
  intro chart restored
  let Extra := {edge : target.incidence.Edge //
    (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
      target.incidence.edgeForm edge = EdgeForm.emptyEnd}
  obtain ⟨edge, member, unique⟩ := exists_unique_empty_replacement deletion shape
  letI : Unique Extra :=
    { default := ⟨edge, member⟩
      uniq := fun other => Subtype.ext (unique other.val other.property) }
  have sourceLaw := lintegral_original_eq_complement_clock_product deletion
    schedule targetSchedule scheduleA presentations targetPresentations pA epsilon hQ
  calc
    _ = ∫⁻ extra : Extra → PhasePoint d, ∫⁻ state,
        restored (deletedWholeStateEquiv deletion d (state, extra))
          ∂scheduleA.definition73ScheduledRegularJointMeasure pA epsilon
          ∂(Measure.pi fun _ : Extra => (volume : Measure (PhasePoint d))) := sourceLaw
    _ = _ := by
      let e := (MeasurableEquiv.funUnique Extra (PhasePoint d)).symm
      have preserving := (measurePreserving_funUnique (volume : Measure (PhasePoint d)) Extra).symm
        (MeasurableEquiv.funUnique Extra (PhasePoint d))
      have paired := preserving.lintegral_map_equiv
        (fun extra => ∫⁻ state, restored (deletedWholeStateEquiv deletion d (state, extra))
          ∂scheduleA.definition73ScheduledRegularJointMeasure pA epsilon) e
      have same : (Unique.fintype : Fintype Extra) = Subtype.fintype
          (fun edge : target.incidence.Edge =>
            (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
              target.incidence.edgeForm edge = EdgeForm.emptyEnd) := Subsingleton.elim _ _
      rw [same] at paired
      exact paired

end

end Boltzmann.Molecule.ActualNormalThreeComplementSource
