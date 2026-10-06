module

public import Boltzmann.HardSphere.Definition514FullRegularAssociatedMeasureProduct
public import Boltzmann.Molecule.Definition73FullRegularAssociatedSigmaFinite
public import Boltzmann.HardSphere.Definition514FullAssociatedEpsilonProduct
public import Boltzmann.Molecule.Definition73FullRegularAssociatedIntegral
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Signed products for the actual full regular associated integral

Locked source: arXiv:2408.07818v3, Definition 5.14 and the component
decomposition of Proposition 5.16, with Definition 7.3(4), equation (7.6),
and the explicitly full setting of Proposition 7.5, printed pp. 49--53
and 64--67.

The observable is literally the product of the supplied signed real
component observables evaluated through the exact full-real chart.
Integrability under each ACTUAL component full regular measure implies
integrability of that product under the ACTUAL original measure. Its
Bochner integral then factors; the statement does not rely only on
totalized equalities that might conceal nonintegrability.

For positive epsilon, the EXISTING real regular associated functional
factors with its literal Definition-7.3 integer epsilon prefactors. No
positive part, absolute value or Definition-3.23 exponent is substituted.
Independent schedules/presentations, arbitrary dimensions, empty ends
and empty parts remain; the raw result permits arbitrary real epsilon.

There is no asserted splitting of an unrelated physical observable,
time-domain insertion, full Delta or physical-indicator identification,
general fixed-end construction, or Proposition-7.5 conclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule MeasureTheory
open scoped BigOperators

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

attribute [local instance 100] Fintype.ofFinite

/-- Local integrability of signed observables DERIVES original product
integrability and the exact real integral product, for arbitrary real epsilon. -/
theorem definition514FullRegularAssociatedMeasure_integrable_and_integral_prod
    (epsilon : ℝ)
    (observables : ∀ part : Option (Definition514SingleRoot M Hprev),
      Definition73RealAssociatedVariables d
        (definition514ComponentPart M Hprev part).data.incidence → ℝ)
    (hintegrable : ∀ part, Integrable (observables part)
      ((componentSchedules part).definition73FullRegularAssociatedMeasure
        (definition514ComponentPart_isFull M Hprev hfull part)
        (definition514ComponentPart M Hprev part).wellFormed.linePathWellFormed
        (componentPresentations part) epsilon)) :
    Integrable (fun input => ∏ part : Option (Definition514SingleRoot M Hprev),
      observables part (definition514FullAssociatedMeasurableEquiv M Hprev hfull d input part))
      (sourceSchedule.definition73FullRegularAssociatedMeasure
        hfull M.1.wellFormed.linePathWellFormed sourcePresentations epsilon) ∧
    (∫ input, ∏ part : Option (Definition514SingleRoot M Hprev),
      observables part (definition514FullAssociatedMeasurableEquiv M Hprev hfull d input part)
      ∂sourceSchedule.definition73FullRegularAssociatedMeasure
        hfull M.1.wellFormed.linePathWellFormed sourcePresentations epsilon) =
      ∏ part : Option (Definition514SingleRoot M Hprev),
        ∫ input, observables part input
          ∂(componentSchedules part).definition73FullRegularAssociatedMeasure
            (definition514ComponentPart_isFull M Hprev hfull part)
            (definition514ComponentPart M Hprev part).wellFormed.linePathWellFormed
            (componentPresentations part) epsilon := by
  let chart := definition514FullAssociatedMeasurableEquiv M Hprev hfull d
  let localMeasure (part : Option (Definition514SingleRoot M Hprev)) :=
    (componentSchedules part).definition73FullRegularAssociatedMeasure
      (d := d) (definition514ComponentPart_isFull M Hprev hfull part)
      (definition514ComponentPart M Hprev part).wellFormed.linePathWellFormed
      (componentPresentations part) epsilon
  letI : ∀ part, SigmaFinite (localMeasure part) := fun part =>
    (componentSchedules part).sigmaFinite_definition73FullRegularAssociatedMeasure
      (definition514ComponentPart_isFull M Hprev hfull part)
      (definition514ComponentPart M Hprev part).wellFormed.linePathWellFormed
      (componentPresentations part) epsilon
  have preserving : MeasurePreserving chart
      (sourceSchedule.definition73FullRegularAssociatedMeasure
        hfull M.1.wellFormed.linePathWellFormed sourcePresentations epsilon)
      (Measure.pi localMeasure) :=
    ⟨chart.measurable, definition514FullRegularAssociatedMeasure_map_eq_components M Hprev hfull
      sourceSchedule componentSchedules sourcePresentations componentPresentations epsilon⟩
  have integrableProduct : Integrable
      (fun inputs => ∏ part, observables part (inputs part)) (Measure.pi localMeasure) :=
    Integrable.fintype_prod_dep hintegrable
  constructor
  · simpa only [Function.comp_def] using
      (preserving.integrable_comp_emb chart.measurableEmbedding
        (g := fun inputs => ∏ part, observables part (inputs part))).mpr integrableProduct
  · exact (preserving.integral_comp'
      (fun inputs => ∏ part, observables part (inputs part))).trans
        (MeasureTheory.integral_fintype_prod_eq_prod observables)

/-- The EXISTING signed regular functional, including the literal real
(7.6) prefactor, factors for the explicitly component-local observable.
Local integrability supplies the original product integrability above. -/
theorem definition514FullRegularAssociatedIntegral_prod
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (observables : ∀ part : Option (Definition514SingleRoot M Hprev),
      Definition73RealAssociatedVariables d
        (definition514ComponentPart M Hprev part).data.incidence → ℝ)
    (hintegrable : ∀ part, Integrable (observables part)
      ((componentSchedules part).definition73FullRegularAssociatedMeasure
        (definition514ComponentPart_isFull M Hprev hfull part)
        (definition514ComponentPart M Hprev part).wellFormed.linePathWellFormed
        (componentPresentations part) epsilon)) :
    sourceSchedule.definition73FullRegularAssociatedIntegral
      hfull M.1.wellFormed.linePathWellFormed sourcePresentations epsilon
      (fun input => ∏ part : Option (Definition514SingleRoot M Hprev),
        observables part (definition514FullAssociatedMeasurableEquiv M Hprev hfull d input part)) =
      ∏ part : Option (Definition514SingleRoot M Hprev),
        (componentSchedules part).definition73FullRegularAssociatedIntegral
          (definition514ComponentPart_isFull M Hprev hfull part)
          (definition514ComponentPart M Hprev part).wellFormed.linePathWellFormed
          (componentPresentations part) epsilon (observables part) := by
  have product := definition514FullRegularAssociatedMeasure_integrable_and_integral_prod
    M Hprev hfull sourceSchedule componentSchedules sourcePresentations
    componentPresentations epsilon observables hintegrable
  unfold RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedIntegral
  rw [definition514FullAssociatedEpsilonFactor_eq_prod M Hprev hfull d hepsilon, product.2]
  exact Finset.prod_mul_distrib.symm

end

end Boltzmann.HardSphere
