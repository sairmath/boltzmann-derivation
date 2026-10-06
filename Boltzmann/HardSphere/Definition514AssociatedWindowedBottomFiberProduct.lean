module

public import Boltzmann.HardSphere.Definition514AssociatedRawBottomFiberProduct

/-!
# Exact strict time windows on the actual bottom-fiber product

Locked source: arXiv:2408.07818v3, Definition 5.14 and Definition 7.3,
equation (7.5), with the bottom-conditioned construction in Proposition 7.5.

The actual original regular raw bottom fiber, restricted by its full strict
real time domain, becomes the product of the actual component fibers each
restricted by its own exact strict domain. The unchanged state chart and
the proved original component-domain equivalence identify the restriction
set with the complete product rectangle, including every parent inequality.

The measure equality reuses the actual singular raw-fiber factorization.
The finite-measure instances required for restricting a finite product are
derived from the existing zero/Dirac laws, not supplied as hypotheses.
All original C/O atoms, all actual parts and empty parts are retained.
Schedules and genuine presentations remain independent, the diameter is
arbitrary real, and the layer width is any positive layer width. There is
no integrability, dynamics, flow, fixed-end or extra flux-weight claim.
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
attribute [local instance 2000] Fintype.ofFinite

/-- The literal state chart factors the ACTUAL regular bottom fiber with
its exact original strict time window into the ACTUAL component fibers
with their exact local strict windows. No finiteness or existence premise
is added, and no flux factor is inserted into these singular measures. -/
theorem definition514RawBottomBoundaryKernel_restrict_timeDomain_map_eq_components
    (tau : PositiveLayerWidth) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M.1.data.incidence) :
    ((sourceSchedule.definition73RawBottomBoundaryKernel
      sourcePresentations epsilon bottom).restrict
        {state | state.2 ∈ definition73RealAssociatedTimeDomain M.1.data.layers tau}).map
          (definition514AssociatedStateMeasurableEquiv M Hprev d) =
      Measure.pi (fun part : Option (Definition514SingleRoot M Hprev) =>
        ((componentSchedules part).definition73RawBottomBoundaryKernel
          (componentPresentations part) epsilon
          (definition514AssociatedBottomMeasurableEquiv M Hprev d bottom part)).restrict
            {state | state.2 ∈ definition73RealAssociatedTimeDomain
              (definition514ComponentPart M Hprev part).data.layers tau}) := by
  let stateChart := definition514AssociatedStateMeasurableEquiv M Hprev d
  let localFiber (part : Option (Definition514SingleRoot M Hprev)) :=
    (componentSchedules part).definition73RawBottomBoundaryKernel
      (componentPresentations part) epsilon
      (definition514AssociatedBottomMeasurableEquiv M Hprev d bottom part)
  let localDomain (part : Option (Definition514SingleRoot M Hprev)) :
      Set (Definition73AllEdgeRealAssociatedVariables d
        (definition514ComponentPart M Hprev part).data.incidence) :=
    {state | state.2 ∈ definition73RealAssociatedTimeDomain
      (definition514ComponentPart M Hprev part).data.layers tau}
  letI : ∀ part, IsFiniteMeasure (localFiber part) := fun part =>
    (componentSchedules part).isFiniteMeasure_definition73RawBottomBoundaryKernel
      (definition514ComponentPart M Hprev part).wellFormed.linePathWellFormed
      (componentPresentations part) epsilon
      (definition514AssociatedBottomMeasurableEquiv M Hprev d bottom part)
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
  change ((sourceSchedule.definition73RawBottomBoundaryKernel
    sourcePresentations epsilon bottom).restrict _).map stateChart =
      Measure.pi (fun part => (localFiber part).restrict (localDomain part))
  rw [domainPreimage, ← Measure.restrict_map stateChart.measurable
    (MeasurableSet.univ_pi measurableLocal)]
  have rawProduct :
      (sourceSchedule.definition73RawBottomBoundaryKernel
        sourcePresentations epsilon bottom).map stateChart = Measure.pi localFiber :=
    definition514RawBottomBoundaryKernel_map_eq_components M Hprev
      sourceSchedule componentSchedules sourcePresentations componentPresentations epsilon bottom
  rw [rawProduct]
  exact Measure.restrict_pi_pi localFiber localDomain

end

end Boltzmann.HardSphere
