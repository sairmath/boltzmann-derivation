module

public import Boltzmann.Molecule.ActualAllSelectedState
public import Boltzmann.Molecule.Definition73RawScheduleIndependence
public import Boltzmann.Molecule.Definition73ScheduledRegularJointMeasure

/-!
# Actual all-selected free source equals the whole original source

The complete state chart, contact iff and bottom square determine both
regular-extension branches. Actual zero/Dirac formulas then prove raw
kernel transport, and the same finite bottom reindexing preserves volume.
The joint integral retains arbitrary complete observables and all clocks,
fixed/empty ends and C/O atoms, without a source or link-isomorphism premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualAllSelectedSource

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualDeletedFullSelection ActualAllSelectedState
open scoped ENNReal ProbabilityTheory

noncomputable section
attribute [local instance] Classical.propDecidable Fintype.ofFinite

/-- Exact existence correspondence on the actual bottom chart. The inverse
state chart and injective bottom chart prove the reverse direction, including
nonexistence; no contact or fiber-mass premise is supplied. -/
theorem exists_regularExtension_allSelected_iff (data : MoleculeData)
    (wf : data.WellFormed) {d : ℕ}
    (pA : (generalCutOutputData data wf Finset.univ true).incidence.Definition73AtomBranchPresentationFamily)
    (pM : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d
      (generalCutOutputData data wf Finset.univ true).incidence) :
    (∃ state : Definition73AllEdgeRealAssociatedVariables d data.incidence,
      definition73BottomEndPhaseRestriction state.1 =
          allSelectedFreeBottomPhaseEquiv data wf d bottom ∧
        ∀ atom, state ∈ (pM atom).definition73RegularContactStateSet epsilon) ↔
    (∃ state : Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wf Finset.univ true).incidence,
      definition73BottomEndPhaseRestriction state.1 = bottom ∧
        ∀ atom, state ∈ (pA atom).definition73RegularContactStateSet epsilon) := by
  constructor
  · rintro ⟨state, boundary, regular⟩
    obtain ⟨original, rfl⟩ := (allSelectedFreeStateEquiv data wf d).surjective state
    refine ⟨original, ?_,
      (all_regularContact_allSelectedFreeState_iff data wf pA pM epsilon original).mp regular⟩
    apply (allSelectedFreeBottomPhaseEquiv data wf d).injective
    exact (allSelectedFreeStateEquiv_bottom data wf original).symm.trans boundary
  · rintro ⟨state, boundary, regular⟩
    refine ⟨allSelectedFreeStateEquiv data wf d state, ?_,
      (all_regularContact_allSelectedFreeState_iff data wf pA pM epsilon state).mpr regular⟩
    rw [allSelectedFreeStateEquiv_bottom, boundary]

/-- Scalar-one ordinary bottom volume transport on the SAME literal
bottom equivalence, for all dimensions and empty bottom carriers. -/
theorem measurePreserving_allSelectedFreeBottomPhaseEquiv (data : MoleculeData)
    (wf : data.WellFormed) (d : ℕ) :
    MeasurePreserving (allSelectedFreeBottomPhaseEquiv data wf d)
      (volume : Measure (Definition73BottomEndPhaseConfiguration d
        (generalCutOutputData data wf Finset.univ true).incidence))
      (volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence)) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  have reindex := volume_measurePreserving_piCongrLeft
    (fun _ : data.incidence.BottomEnd => PhasePoint d) (allSelectedFreeBottomEquiv data wf)
  convert reindex using 1
  rfl

/-- Raw source identity from the actual regular Dirac and no-extension zero
alternatives. It is not inferred from support or a normalization hypothesis. -/
theorem rawBottomKernel_map_allSelectedFreeState (data : MoleculeData)
    (wf : data.WellFormed) {d : ℕ}
    (scheduleA : (generalCutOutputData data wf Finset.univ true).incidence.Definition73AtomLinearization)
    (scheduleM : data.incidence.Definition73AtomLinearization)
    (pA : (generalCutOutputData data wf Finset.univ true).incidence.Definition73AtomBranchPresentationFamily)
    (pM : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d
      (generalCutOutputData data wf Finset.univ true).incidence) :
    (scheduleA.definition73RawBottomBoundaryKernel pA epsilon bottom).map
        (allSelectedFreeStateEquiv data wf d) =
      scheduleM.definition73RawBottomBoundaryKernel pM epsilon
        (allSelectedFreeBottomPhaseEquiv data wf d bottom) := by
  have pathA := (generalCutOutputData_wellFormed data wf Finset.univ true).linePathWellFormed
  by_cases extension : ∃ state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf Finset.univ true).incidence,
    definition73BottomEndPhaseRestriction state.1 = bottom ∧
      ∀ atom, state ∈ (pA atom).definition73RegularContactStateSet epsilon
  · obtain ⟨state, boundary, regular⟩ := extension
    have originalBoundary := allSelectedFreeStateEquiv_bottom data wf state
    rw [boundary] at originalBoundary
    have originalRegular := (all_regularContact_allSelectedFreeState_iff
      data wf pA pM epsilon state).mpr regular
    rw [scheduleA.definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
        pathA pA epsilon bottom state boundary regular,
      scheduleM.definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
        wf.linePathWellFormed pM epsilon _ (allSelectedFreeStateEquiv data wf d state)
        originalBoundary originalRegular,
      Measure.map_dirac' (allSelectedFreeStateEquiv data wf d).measurable]
  · have absent := (exists_regularExtension_allSelected_iff data wf pA pM epsilon bottom).not.mpr extension
    rw [scheduleA.definition73RawBottomBoundaryKernel_eq_zero_of_no_regularContact
        pathA pA epsilon bottom extension,
      scheduleM.definition73RawBottomBoundaryKernel_eq_zero_of_no_regularContact
        wf.linePathWellFormed pM epsilon _ absent, Measure.map_zero]

/-- The whole ORIGINAL scheduled regular source is exactly the actual
all-selected free source transported through the complete state chart.
Arbitrary measurable complete Q, including infinite values, is retained. -/
theorem lintegral_joint_eq_allSelectedFree (data : MoleculeData)
    (wf : data.WellFormed) {d : ℕ}
    (scheduleA : (generalCutOutputData data wf Finset.univ true).incidence.Definition73AtomLinearization)
    (scheduleM : data.incidence.Definition73AtomLinearization)
    (pA : (generalCutOutputData data wf Finset.univ true).incidence.Definition73AtomBranchPresentationFamily)
    (pM : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (hQ : Measurable Q) :
    ∫⁻ state, Q state ∂scheduleM.definition73ScheduledRegularJointMeasure pM epsilon =
      ∫⁻ state, Q (allSelectedFreeStateEquiv data wf d state)
        ∂scheduleA.definition73ScheduledRegularJointMeasure pA epsilon := by
  have innerMeasurable := hQ.lintegral_kernel
    (κ := scheduleM.definition73RawBottomBoundaryKernel pM epsilon)
  have pulledMeasurable := hQ.comp (allSelectedFreeStateEquiv data wf d).measurable
  have sameA : Fintype.ofFinite
      (generalCutOutputData data wf Finset.univ true).incidence.BottomEnd =
      Subtype.fintype (generalCutOutputData data wf Finset.univ true).incidence.IsBottomEnd :=
    Subsingleton.elim _ _
  have sameM : Fintype.ofFinite data.incidence.BottomEnd =
      Subtype.fintype data.incidence.IsBottomEnd := Subsingleton.elim _ _
  calc
    _ = ∫⁻ bottom, ∫⁻ state, Q state
        ∂scheduleM.definition73RawBottomBoundaryKernel pM epsilon bottom
        ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence)) := by
      have formula := scheduleM.lintegral_definition73ScheduledRegularJointMeasure pM epsilon hQ
      rw [sameM] at formula
      exact formula
    _ = ∫⁻ bottom, ∫⁻ state, Q state
        ∂scheduleM.definition73RawBottomBoundaryKernel pM epsilon
          (allSelectedFreeBottomPhaseEquiv data wf d bottom)
        ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d
          (generalCutOutputData data wf Finset.univ true).incidence)) :=
      ((measurePreserving_allSelectedFreeBottomPhaseEquiv data wf d).lintegral_comp
        innerMeasurable).symm
    _ = ∫⁻ bottom, ∫⁻ state, Q (allSelectedFreeStateEquiv data wf d state)
        ∂scheduleA.definition73RawBottomBoundaryKernel pA epsilon bottom
        ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d
          (generalCutOutputData data wf Finset.univ true).incidence)) := by
      apply lintegral_congr
      intro bottom
      rw [← rawBottomKernel_map_allSelectedFreeState data wf scheduleA scheduleM pA pM epsilon bottom]
      exact lintegral_map hQ (allSelectedFreeStateEquiv data wf d).measurable
    _ = _ := by
      have formula := scheduleA.lintegral_definition73ScheduledRegularJointMeasure
        pA epsilon pulledMeasurable
      rw [sameA] at formula
      exact formula.symm

end

end Boltzmann.Molecule.ActualAllSelectedSource
