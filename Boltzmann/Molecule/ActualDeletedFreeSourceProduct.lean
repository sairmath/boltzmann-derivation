module

public import Boltzmann.Molecule.ActualDeletedRegularExtensions
public import Boltzmann.Molecule.Definition73RawScheduleIndependence
public import Boltzmann.Molecule.Definition73ScheduledRegularJointMeasure
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Actual deleted free-output source, including every new empty phase

Both raw-fiber alternatives are compared on the same genuine bottom chart.
An actual regular extension gives the exact unit Dirac law; absence gives
zero on both sides by the proved two-way extension theorem. Bottom volume
then splits with scalar one. The resulting source integral retains the whole
test, arbitrary retained O/C atoms, signed clocks and every old/new empty end.
No independent mass/source/normal-three or link-isomorphism premise is used.
This is the actual free-output source product needed by the native-word
consumer, not yet the whole original ordered operator identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualDeletedFreeSourceProduct

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualDeletedCutAtomPortEquiv ActualDeletedFreeState ActualDeletedFreeBottom
open ActualDeletedRegularExtensions
open scoped ENNReal ProbabilityTheory

noncomputable section

attribute [local instance] Classical.propDecidable Fintype.ofFinite

variable {source target : MoleculeData} (deletion : ODeletion source target)
  (selection : Finset source.incidence.Atom) (outside : deletion.site.atom ∉ selection)

local notation "A" => MoleculeData.incidence (generalCutOutputData source deletion.sourceWellFormed selection true)
local notation "B" => MoleculeData.incidence (generalCutOutputData target deletion.targetWellFormed
  (targetSelection deletion selection) true)
local notation "Extra" => {edge : target.incidence.Edge //
  (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
    target.incidence.edgeForm edge = EdgeForm.emptyEnd}

/-- The actual bottom chart preserves the full old-bottom/new-empty product
volume, including empty Extra and all dimensions. -/
theorem measurePreserving_deletedFreeBottomPhaseEquiv (d : ℕ) :
    MeasurePreserving (deletedFreeBottomPhaseEquiv deletion selection outside d)
      ((volume : Measure (Definition73BottomEndPhaseConfiguration d A)).prod
        (Measure.pi fun _ : Extra => (volume : Measure (PhasePoint d))))
      (volume : Measure (Definition73BottomEndPhaseConfiguration d B)) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  have split := volume_measurePreserving_sumPiEquivProdPi_symm
    (fun _ : (A).BottomEnd ⊕ Extra => PhasePoint d)
  have reindex := volume_measurePreserving_piCongrLeft
    (fun _ : (B).BottomEnd => PhasePoint d) (deletedFreeBottomEquiv deletion selection outside)
  convert reindex.comp split using 1 <;> rfl

/-- Exact raw-kernel transport, proved from both genuine extension branches;
it is not inferred from support or an assumed conditional source law. -/
theorem rawBottomKernel_map_deletedFreeState {d : ℕ}
    (scheduleA : (A).Definition73AtomLinearization)
    (scheduleB : (B).Definition73AtomLinearization)
    (pA : (A).Definition73AtomBranchPresentationFamily)
    (pB : (B).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d A)
    (extra : Extra → PhasePoint d) :
    (scheduleA.definition73RawBottomBoundaryKernel pA epsilon bottom).map
        (fun state => deletedFreeStateEquiv deletion selection outside d (state, extra)) =
      scheduleB.definition73RawBottomBoundaryKernel pB epsilon
        (deletedFreeBottomPhaseEquiv deletion selection outside d (bottom, extra)) := by
  have pathA := (generalCutOutputData_wellFormed source deletion.sourceWellFormed selection true).linePathWellFormed
  have pathB := (generalCutOutputData_wellFormed target deletion.targetWellFormed
    (targetSelection deletion selection) true).linePathWellFormed
  have measurableChart : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d A =>
      deletedFreeStateEquiv deletion selection outside d (state, extra)) :=
    (deletedFreeStateEquiv deletion selection outside d).measurable.comp
      (measurable_id.prodMk measurable_const)
  by_cases extension : ∃ state : Definition73AllEdgeRealAssociatedVariables d A,
      definition73BottomEndPhaseRestriction state.1 = bottom ∧
        ∀ atom, state ∈ (pA atom).definition73RegularContactStateSet epsilon
  · obtain ⟨state, boundary, regular⟩ := extension
    have targetBoundary := deletedFreeStateEquiv_bottom deletion selection outside state extra
    rw [boundary] at targetBoundary
    have targetRegular := (all_regularContact_deletedFreeState_iff deletion selection outside
      pA pB epsilon state extra).mpr regular
    rw [scheduleA.definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
        pathA pA epsilon bottom state boundary regular,
      scheduleB.definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
        pathB pB epsilon _ (deletedFreeStateEquiv deletion selection outside d (state, extra))
        targetBoundary targetRegular, Measure.map_dirac' measurableChart]
  · have targetAbsent := (exists_regularExtension_deletedFreeState_iff
      deletion selection outside pA pB epsilon bottom extra).not.mpr extension
    rw [scheduleA.definition73RawBottomBoundaryKernel_eq_zero_of_no_regularContact
        pathA pA epsilon bottom extension,
      scheduleB.definition73RawBottomBoundaryKernel_eq_zero_of_no_regularContact
        pathB pB epsilon _ targetAbsent, Measure.map_zero]

/-- The own target free-output joint source is the own original free-output
source times actual new-empty phase volume. The same complete test is evaluated
through the literal state chart; no continuation is normalized or discarded. -/
theorem lintegral_joint_eq_extra_source {d : ℕ}
    (scheduleA : (A).Definition73AtomLinearization)
    (scheduleB : (B).Definition73AtomLinearization)
    (pA : (A).Definition73AtomBranchPresentationFamily)
    (pB : (B).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d B → ℝ≥0∞) (hQ : Measurable Q) :
    ∫⁻ state, Q state ∂scheduleB.definition73ScheduledRegularJointMeasure pB epsilon =
      ∫⁻ extra : Extra → PhasePoint d, ∫⁻ state,
        Q (deletedFreeStateEquiv deletion selection outside d (state, extra))
          ∂scheduleA.definition73ScheduledRegularJointMeasure pA epsilon
          ∂(Measure.pi fun _ : Extra => (volume : Measure (PhasePoint d))) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : IsSFiniteKernel (scheduleA.definition73RawBottomBoundaryKernel (d := d) pA epsilon) :=
    scheduleA.isSFiniteKernel_definition73RawBottomBoundaryKernel pA epsilon
  let chart := deletedFreeStateEquiv deletion selection outside d
  let κ := scheduleA.definition73RawBottomBoundaryKernel (d := d) pA epsilon
  have targetMeasurable := hQ.lintegral_kernel
    (κ := scheduleB.definition73RawBottomBoundaryKernel pB epsilon)
  have jointMeasurable : Measurable (fun pair :
      (Definition73BottomEndPhaseConfiguration d A × (Extra → PhasePoint d)) ×
        Definition73AllEdgeRealAssociatedVariables d A => Q (chart (pair.2, pair.1.2))) :=
    hQ.comp (chart.measurable.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  have kernelMeasurable := jointMeasurable.lintegral_kernel_prod_right'
    (κ := κ.comap Prod.fst measurable_fst)
  have sameA : Fintype.ofFinite (A).BottomEnd = Subtype.fintype (A).IsBottomEnd :=
    Subsingleton.elim _ _
  have sameB : Fintype.ofFinite (B).BottomEnd = Subtype.fintype (B).IsBottomEnd :=
    Subsingleton.elim _ _
  calc
    _ = ∫⁻ bottom, ∫⁻ state, Q state
        ∂scheduleB.definition73RawBottomBoundaryKernel pB epsilon bottom
        ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d B)) := by
      have formula := scheduleB.lintegral_definition73ScheduledRegularJointMeasure pB epsilon hQ
      rw [sameB] at formula
      exact formula
    _ = ∫⁻ pair, ∫⁻ state, Q state
        ∂scheduleB.definition73RawBottomBoundaryKernel pB epsilon
          (deletedFreeBottomPhaseEquiv deletion selection outside d pair)
        ∂((volume : Measure (Definition73BottomEndPhaseConfiguration d A)).prod
          (Measure.pi fun _ : Extra => (volume : Measure (PhasePoint d)))) :=
      ((measurePreserving_deletedFreeBottomPhaseEquiv deletion selection outside d).lintegral_comp
        targetMeasurable).symm
    _ = ∫⁻ bottom, ∫⁻ extra, ∫⁻ state, Q state
        ∂scheduleB.definition73RawBottomBoundaryKernel pB epsilon
          (deletedFreeBottomPhaseEquiv deletion selection outside d (bottom, extra))
        ∂(Measure.pi fun _ : Extra => (volume : Measure (PhasePoint d)))
        ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d A)) :=
      lintegral_prod _ (targetMeasurable.comp
        (deletedFreeBottomPhaseEquiv deletion selection outside d).measurable).aemeasurable
    _ = ∫⁻ bottom, ∫⁻ extra, ∫⁻ state, Q (chart (state, extra)) ∂κ bottom
        ∂(Measure.pi fun _ : Extra => (volume : Measure (PhasePoint d)))
        ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d A)) := by
      apply lintegral_congr
      intro bottom
      apply lintegral_congr
      intro extra
      rw [← rawBottomKernel_map_deletedFreeState deletion selection outside
        scheduleA scheduleB pA pB epsilon bottom extra]
      exact lintegral_map hQ (chart.measurable.comp (measurable_id.prodMk measurable_const))
    _ = ∫⁻ extra, ∫⁻ bottom, ∫⁻ state, Q (chart (state, extra)) ∂κ bottom
        ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d A))
        ∂(Measure.pi fun _ : Extra => (volume : Measure (PhasePoint d))) :=
      lintegral_lintegral_swap kernelMeasurable.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro extra
      have hpartial : Measurable (fun state => Q (chart (state, extra))) :=
        hQ.comp (chart.measurable.comp (measurable_id.prodMk measurable_const))
      have formula := scheduleA.lintegral_definition73ScheduledRegularJointMeasure pA epsilon hpartial
      rw [sameA] at formula
      exact formula.symm

end

end Boltzmann.Molecule.ActualDeletedFreeSourceProduct
