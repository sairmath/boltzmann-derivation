module

public import Boltzmann.HardSphere.Definition514FullAssociatedCoordinates
public import Boltzmann.HardSphere.Definition514FullRegularAssociatedMeasureProduct
public import Boltzmann.Molecule.Definition73FullRegularAssociatedSigmaFinite
public import Boltzmann.HardSphere.Definition514AssociatedTimeDomainFactorization

/-!
# Exact strict time restriction of the original full associated product

Locked source: arXiv:2408.07818v3, Definition 5.14 and Definition 7.3,
equation (7.5), in the explicit full-molecule setting of Proposition 7.5,
printed pages 49 and 64--67.

For an explicitly full ORIGINAL molecule, its actual full regular measure
on original star phases and real atom times, restricted to the complete
strict associated domain, factors under the literal full component chart.
Every factor is the actual full regular measure of its actual component,
restricted to that component's exact strict layer and parent inequalities.

Component fullness is inherited through the proved primitive edge-form
reader. The full clock tuple is read through the actual inverse atom map,
and the original component-domain theorem identifies the product rectangle.
The sigma-finiteness required for product restriction is derived from the
actual full regular measures, not supplied as an assumption.

Independent schedules and genuine presentations, arbitrary real diameter,
natural dimension, all empty ends and empty parts are retained. No extra
flux weight, time-order sector, nonnegative-time conversion, physical
indicator, unrestricted Delta identification or general fixed-end integral
is introduced. Fullness is never inferred from the general F predicate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule MeasureTheory

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (hfull : M.1.data.IsFull) {d : ℕ}
    (sourceSchedule : M.1.data.incidence.Definition73AtomLinearization)
    (componentSchedules : ∀ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.Definition73AtomLinearization)
    (sourcePresentations : M.1.data.incidence.Definition73AtomBranchPresentationFamily)
    (componentPresentations : ∀ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.Definition73AtomBranchPresentationFamily)

-- Enumerate the existing finite carrier exactly as in the full product theorem.
attribute [local instance 100] Fintype.ofFinite

/-- The original full regular associated measure with its exact strict
time domain becomes the product of the actual component full regular
measures with their own exact strict domains. Only source fullness is
assumed; local fullness and measure sigma-finiteness are derived. -/
theorem definition514FullRegularAssociatedMeasure_restrict_timeDomain_map_eq_components
    (tau : PositiveLayerWidth) (epsilon : ℝ) :
    ((sourceSchedule.definition73FullRegularAssociatedMeasure
      (d := d) hfull M.1.wellFormed.linePathWellFormed sourcePresentations epsilon).restrict
        {input | input.2 ∈ definition73RealAssociatedTimeDomain M.1.data.layers tau}).map
          (definition514FullAssociatedMeasurableEquiv M Hprev hfull d) =
      Measure.pi (fun part : Option (Definition514SingleRoot M Hprev) =>
        ((componentSchedules part).definition73FullRegularAssociatedMeasure
          (d := d) (definition514ComponentPart_isFull M Hprev hfull part)
          (definition514ComponentPart M Hprev part).wellFormed.linePathWellFormed
          (componentPresentations part) epsilon).restrict
            {input | input.2 ∈ definition73RealAssociatedTimeDomain
              (definition514ComponentPart M Hprev part).data.layers tau}) := by
  let fullChart := definition514FullAssociatedMeasurableEquiv M Hprev hfull d
  let localFull (part : Option (Definition514SingleRoot M Hprev)) :=
    (componentSchedules part).definition73FullRegularAssociatedMeasure
      (d := d) (definition514ComponentPart_isFull M Hprev hfull part)
      (definition514ComponentPart M Hprev part).wellFormed.linePathWellFormed
      (componentPresentations part) epsilon
  let localDomain (part : Option (Definition514SingleRoot M Hprev)) :
      Set (Definition73RealAssociatedVariables d
        (definition514ComponentPart M Hprev part).data.incidence) :=
    {input | input.2 ∈ definition73RealAssociatedTimeDomain
      (definition514ComponentPart M Hprev part).data.layers tau}
  letI : ∀ part, SigmaFinite (localFull part) := fun part =>
    (componentSchedules part).sigmaFinite_definition73FullRegularAssociatedMeasure
      (definition514ComponentPart_isFull M Hprev hfull part)
      (definition514ComponentPart M Hprev part).wellFormed.linePathWellFormed
      (componentPresentations part) epsilon
  have measurableLocal (part : Option (Definition514SingleRoot M Hprev)) :
      MeasurableSet (localDomain part) :=
    (measurableSet_definition73RealAssociatedTimeDomain
      (definition514ComponentPart M Hprev part).data.layers tau).preimage measurable_snd
  have timeReader (input : Definition73RealAssociatedVariables d M.1.data.incidence)
      (part : Option (Definition514SingleRoot M Hprev)) :
      (fullChart input part).2 = fun atom =>
        input.2 ((definition514ActualComponentRestriction M Hprev part).atomEquiv.symm atom).1 := by
    funext atom
    exact definition514FullAssociatedMeasurableEquiv_time M Hprev hfull d input part atom
  have domainPreimage :
      {input : Definition73RealAssociatedVariables d M.1.data.incidence |
        input.2 ∈ definition73RealAssociatedTimeDomain M.1.data.layers tau} =
      fullChart ⁻¹' Set.pi Set.univ localDomain := by
    ext input
    change (input.2 ∈ definition73RealAssociatedTimeDomain M.1.data.layers tau) ↔
      ∀ part, part ∈ Set.univ → (fullChart input part).2 ∈
        definition73RealAssociatedTimeDomain
          (definition514ComponentPart M Hprev part).data.layers tau
    simp only [Set.mem_univ, true_implies, timeReader]
    exact definition514RealAssociatedTimeDomain_iff_componentDomains M Hprev tau input.2
  change ((sourceSchedule.definition73FullRegularAssociatedMeasure
    hfull M.1.wellFormed.linePathWellFormed sourcePresentations epsilon).restrict _).map fullChart =
      Measure.pi (fun part => (localFull part).restrict (localDomain part))
  rw [domainPreimage, ← Measure.restrict_map fullChart.measurable
    (MeasurableSet.univ_pi measurableLocal)]
  have fullProduct :
      (sourceSchedule.definition73FullRegularAssociatedMeasure
        hfull M.1.wellFormed.linePathWellFormed sourcePresentations epsilon).map fullChart =
          Measure.pi localFull :=
    definition514FullRegularAssociatedMeasure_map_eq_components M Hprev hfull
      sourceSchedule componentSchedules sourcePresentations componentPresentations epsilon
  rw [fullProduct]
  exact Measure.restrict_pi_pi localFull localDomain

end

end Boltzmann.HardSphere
