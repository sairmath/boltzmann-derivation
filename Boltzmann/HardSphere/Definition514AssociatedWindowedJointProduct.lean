module

public import Boltzmann.HardSphere.Definition514AssociatedRegularJointProduct

/-!
# Exact strict time windows on the actual regular joint product

Locked source: arXiv:2408.07818v3, Definition 5.14 and Definition 7.3,
equation (7.5), with the bottom-conditioned construction in Proposition 7.5.

The actual original scheduled regular joint measure, restricted by the
complete strict real time domain, becomes the product of the actual
component joint measures restricted by their own exact strict domains.
The literal state chart identifies these restrictions using the proved
component-domain equivalence, including all original parent inequalities.
The product restriction is justified by DERIVED sigma-finiteness of every
actual component joint measure, not an additional finiteness hypothesis.

All original C/O atoms, every actual residual or single-root part and empty
parts remain present. Schedules and genuine presentations are independent,
the diameter is arbitrary real, and the layer width is any positive width.
These are actual singular regular measures, with no all-state Lebesgue
substitution or extra flux factor. No integrability, dynamics, arbitrary
fixed-end integral or full Proposition-7.5 identification is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical MeasureTheory ProbabilityTheory

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    {d : ℕ}
    (sourceSchedule : M.1.data.incidence.Definition73AtomLinearization)
    (componentSchedules : ∀ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.Definition73AtomLinearization)
    (sourcePresentations : M.1.data.incidence.Definition73AtomBranchPresentationFamily)
    (componentPresentations : ∀ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.Definition73AtomBranchPresentationFamily)

-- Use the same derived enumeration of the actual finite part carrier.
attribute [local instance 100] Fintype.ofFinite

/-- The exact original strict time restriction of the ACTUAL regular joint
measure factors under the literal state chart into the ACTUAL component
joint measures with their exact local strict time restrictions. -/
theorem definition514ScheduledRegularJointMeasure_restrict_timeDomain_map_eq_components
    (tau : PositiveLayerWidth) (epsilon : ℝ) :
    ((sourceSchedule.definition73ScheduledRegularJointMeasure
      (d := d) sourcePresentations epsilon).restrict
        {state | state.2 ∈ definition73RealAssociatedTimeDomain M.1.data.layers tau}).map
          (definition514AssociatedStateMeasurableEquiv M Hprev d) =
      Measure.pi (fun part : Option (Definition514SingleRoot M Hprev) =>
        ((componentSchedules part).definition73ScheduledRegularJointMeasure
          (d := d) (componentPresentations part) epsilon).restrict
            {state | state.2 ∈ definition73RealAssociatedTimeDomain
              (definition514ComponentPart M Hprev part).data.layers tau}) := by
  let stateChart := definition514AssociatedStateMeasurableEquiv M Hprev d
  let localJoint (part : Option (Definition514SingleRoot M Hprev)) :=
    (componentSchedules part).definition73ScheduledRegularJointMeasure
      (d := d) (componentPresentations part) epsilon
  let localDomain (part : Option (Definition514SingleRoot M Hprev)) :
      Set (Definition73AllEdgeRealAssociatedVariables d
        (definition514ComponentPart M Hprev part).data.incidence) :=
    {state | state.2 ∈ definition73RealAssociatedTimeDomain
      (definition514ComponentPart M Hprev part).data.layers tau}
  letI : ∀ part, SigmaFinite (localJoint part) := fun part =>
    (componentSchedules part).sigmaFinite_definition73ScheduledRegularJointMeasure
      (definition514ComponentPart M Hprev part).wellFormed.linePathWellFormed
      (componentPresentations part) epsilon
  have measurableLocal (part : Option (Definition514SingleRoot M Hprev)) :
      MeasurableSet (localDomain part) :=
    (measurableSet_definition73RealAssociatedTimeDomain
      (definition514ComponentPart M Hprev part).data.layers tau).preimage measurable_snd
  have domainPreimage :
      {state : Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence |
        state.2 ∈ definition73RealAssociatedTimeDomain M.1.data.layers tau} =
      stateChart ⁻¹' Set.pi Set.univ localDomain := by
    ext state
    change (state.2 ∈ definition73RealAssociatedTimeDomain M.1.data.layers tau) ↔
      ∀ part, part ∈ Set.univ → (stateChart state part).2 ∈
        definition73RealAssociatedTimeDomain
          (definition514ComponentPart M Hprev part).data.layers tau
    simp only [Set.mem_univ, true_implies]
    simpa only [stateChart, definition514AssociatedStateMeasurableEquiv_apply,
      ComponentRestrictionRealization.pullbackAllEdgeRealAssociatedState] using
      (definition514RealAssociatedTimeDomain_iff_componentDomains M Hprev tau state.2)
  change ((sourceSchedule.definition73ScheduledRegularJointMeasure
    sourcePresentations epsilon).restrict _).map stateChart =
      Measure.pi (fun part => (localJoint part).restrict (localDomain part))
  rw [domainPreimage, ← Measure.restrict_map stateChart.measurable
    (MeasurableSet.univ_pi measurableLocal)]
  have jointProduct :
      (sourceSchedule.definition73ScheduledRegularJointMeasure
        sourcePresentations epsilon).map stateChart = Measure.pi localJoint :=
    definition514ScheduledRegularJointMeasure_map_eq_components M Hprev
      sourceSchedule componentSchedules sourcePresentations componentPresentations epsilon
  rw [jointProduct]
  exact Measure.restrict_pi_pi localJoint localDomain

end

end Boltzmann.HardSphere
