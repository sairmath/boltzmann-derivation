module

public import Boltzmann.Molecule.Definition73MoleculeIsoRegularEvent
public import Boltzmann.Molecule.Definition73RegularExtensionMeasurability
public import Boltzmann.Molecule.Definition73ScheduledRegularJointMeasure

/-!
# Exact zero-or-Dirac fibers and regular joint measures under actual isomorphism

Locked source: arXiv:2408.07818v3, Definitions 3.1--3.11 and 3.22,
printed pages 25--29 and 32--33; Definition 7.3 and equations (7.5)--(7.8),
Definition 8.10 and Proposition 8.13, printed pages 64--73.
Actual incidence/molecule isomorphisms transport complete regular-contact
states and zero-or-Dirac fibers. Proved global confluence CONSTRUCTS the
comparison of two actual complete O-deletion traces; no confluence, measure
identity, endpoint alignment or factor-compatibility premise is supplied.
Original empty/fixed ends, physical labels, real clocks, complete D, minus
shifts and E-star factors remain. This is regular-only all-bottom theory,
not unrestricted Delta, arbitrary fixed-end operators, physical acceptance
or full Proposition 7.5/8.13. Both terminal factors come from the SAME
original admissible value; independently chosen factors need a separate
original-measure almost-everywhere bridge.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

attribute [local instance] Fintype.ofFinite

namespace RawIncidenceIso

variable {source target : RawIncidence} {d : ℕ}

/-- Pointwise equality of the actual raw zero-or-Dirac boundary fibers
under the exact all-edge real-clock chart. The no-extension case is proved
in both directions; no fiber mass or target realization is assumed. -/
theorem definition73RawBottomBoundaryKernel_map_realStateMeasurableEquiv_eq
    (iso : RawIncidenceIso source target) (hpath : source.LinePathWellFormed)
    (sourceSchedule : source.Definition73AtomLinearization)
    (targetSchedule : target.Definition73AtomLinearization)
    (sourcePresentations : source.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (bottom : Definition73BottomEndPhaseConfiguration d source) :
    (sourceSchedule.definition73RawBottomBoundaryKernel sourcePresentations epsilon bottom).map
        (iso.definition73RealStateMeasurableEquiv d) =
      targetSchedule.definition73RawBottomBoundaryKernel targetPresentations epsilon
        (iso.definition73BottomPhaseMeasurableEquiv d bottom) := by
  by_cases existsState : ∃ state : Definition73AllEdgeRealAssociatedVariables d source,
      definition73BottomEndPhaseRestriction state.1 = bottom ∧
        ∀ atom, state ∈ (sourcePresentations atom).definition73RegularContactStateSet epsilon
  · obtain ⟨state, reader, regular⟩ := existsState
    have targetReader := iso.definition73BottomPhaseRestriction_realStateMeasurableEquiv state
    rw [reader] at targetReader
    have targetRegular := (iso.all_mem_definition73RegularContactStateSet_transport_iff hpath
      sourcePresentations targetPresentations epsilon state).mpr regular
    rw [sourceSchedule.definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
        hpath sourcePresentations epsilon bottom state reader regular,
      targetSchedule.definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
        (iso.linePathWellFormed hpath) targetPresentations epsilon _
        (iso.definition73RealStateMeasurableEquiv d state) targetReader targetRegular,
      Measure.map_dirac' (iso.definition73RealStateMeasurableEquiv d).measurable]
  · have targetMissing : ¬ ∃ state : Definition73AllEdgeRealAssociatedVariables d target,
        definition73BottomEndPhaseRestriction state.1 = iso.definition73BottomPhaseMeasurableEquiv d bottom ∧
          ∀ atom, state ∈ (targetPresentations atom).definition73RegularContactStateSet epsilon := by
      rintro ⟨state, reader, regular⟩
      obtain ⟨original, rfl⟩ := (iso.definition73RealStateMeasurableEquiv d).surjective state
      apply existsState
      refine ⟨original, ?_, ?_⟩
      · apply (iso.definition73BottomPhaseMeasurableEquiv d).injective
        exact (iso.definition73BottomPhaseRestriction_realStateMeasurableEquiv original).symm.trans reader
      · exact (iso.all_mem_definition73RegularContactStateSet_transport_iff hpath
          sourcePresentations targetPresentations epsilon original).mp regular
    rw [sourceSchedule.definition73RawBottomBoundaryKernel_eq_zero_of_no_regularContact
        hpath sourcePresentations epsilon bottom existsState,
      targetSchedule.definition73RawBottomBoundaryKernel_eq_zero_of_no_regularContact
        (iso.linePathWellFormed hpath) targetPresentations epsilon _ targetMissing,
      Measure.map_zero]

/-- Exact original all-bottom joint measure transport, integrating the
proved pointwise fiber identity against the SAME ordinary bottom volume.
This applies to arbitrary observables, not only literal bottom weights. -/
theorem definition73ScheduledRegularJointMeasure_map_realStateMeasurableEquiv_eq
    (iso : RawIncidenceIso source target) (hpath : source.LinePathWellFormed)
    (sourceSchedule : source.Definition73AtomLinearization)
    (targetSchedule : target.Definition73AtomLinearization)
    (sourcePresentations : source.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) :
    (sourceSchedule.definition73ScheduledRegularJointMeasure (d := d)
        sourcePresentations epsilon).map (iso.definition73RealStateMeasurableEquiv d) =
      targetSchedule.definition73ScheduledRegularJointMeasure targetPresentations epsilon := by
  apply Measure.ext
  intro states hstates
  have measurableChart := (iso.definition73RealStateMeasurableEquiv d).measurable
  rw [Measure.map_apply measurableChart hstates,
    RawIncidence.Definition73AtomLinearization.definition73ScheduledRegularJointMeasure,
    Measure.bind_apply (measurableChart hstates) (Kernel.aemeasurable _),
    RawIncidence.Definition73AtomLinearization.definition73ScheduledRegularJointMeasure,
    Measure.bind_apply hstates (Kernel.aemeasurable _)]
  have sameSource : Fintype.ofFinite source.BottomEnd =
      Subtype.fintype source.IsBottomEnd := Subsingleton.elim _ _
  have sameTarget : Fintype.ofFinite target.BottomEnd =
      Subtype.fintype target.IsBottomEnd := Subsingleton.elim _ _
  rw [sameSource, sameTarget]
  calc
    _ = ∫⁻ bottom, targetSchedule.definition73RawBottomBoundaryKernel
        targetPresentations epsilon (iso.definition73BottomPhaseMeasurableEquiv d bottom)
        states ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d source)) := by
      apply lintegral_congr
      intro bottom
      have fiber := congrArg (fun measure => measure states)
        (iso.definition73RawBottomBoundaryKernel_map_realStateMeasurableEquiv_eq
          hpath sourceSchedule targetSchedule sourcePresentations targetPresentations epsilon bottom)
      rwa [Measure.map_apply measurableChart hstates] at fiber
    _ = _ := (iso.measurePreserving_definition73BottomPhaseMeasurableEquiv d).lintegral_comp
      (Kernel.measurable_coe _ hstates)

end RawIncidenceIso

namespace MoleculeDataIso

variable {source target : MoleculeData} {d : ℕ}

/-- The exact joint-measure transport also preserves EACH molecule's
whole strict layer/parent domain. Fixed and empty ends are retained. -/
theorem definition73ScheduledRegularJointMeasure_restrict_domain_map_realStateMeasurableEquiv_eq
    (iso : MoleculeDataIso source target) (hpath : source.incidence.LinePathWellFormed)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (tau : PositiveLayerWidth) :
    ((sourceSchedule.definition73ScheduledRegularJointMeasure (d := d)
        sourcePresentations epsilon).restrict
      {state | state.2 ∈ definition73RealAssociatedTimeDomain source.layers tau}).map
        (iso.incidenceIso.definition73RealStateMeasurableEquiv d) =
      (targetSchedule.definition73ScheduledRegularJointMeasure targetPresentations epsilon).restrict
        {state | state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau} := by
  have domains :
      {state : Definition73AllEdgeRealAssociatedVariables d source.incidence |
        state.2 ∈ definition73RealAssociatedTimeDomain source.layers tau} =
      iso.incidenceIso.definition73RealStateMeasurableEquiv d ⁻¹'
        {state | state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau} := by
    ext state
    exact (iso.definition73RealStateMeasurableEquiv_mem_timeDomain_iff tau state).symm
  rw [domains, ← (iso.incidenceIso.definition73RealStateMeasurableEquiv d).restrict_map,
    iso.incidenceIso.definition73ScheduledRegularJointMeasure_map_realStateMeasurableEquiv_eq
      hpath sourceSchedule targetSchedule sourcePresentations targetPresentations epsilon]

end MoleculeDataIso

end

end Boltzmann.Molecule
