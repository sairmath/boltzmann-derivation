module

public import Boltzmann.HardSphere.Definition514FullRegularAssociatedMeasureProduct
public import Boltzmann.Molecule.Definition73FullRegularAssociatedSigmaFinite
public import Boltzmann.HardSphere.Definition514FullAssociatedEpsilonProduct
public import Boltzmann.HardSphere.Definition514ComponentIntegralFactorization
public import Boltzmann.Molecule.Definition73FullRegularAssociatedIntegral

/-!
# Actual full regular lower integrals of component-local observables

Locked source: arXiv:2408.07818v3, Definition 5.14 and the component
decomposition of Proposition 5.16, with Definition 7.3 and the explicitly
full-molecule setting of Proposition 7.5, printed pages 49--53 and 64--67.

The original full real-star carrier and the ACTUAL regular associated
measure are retained. The observable here is explicitly the product of
given component-local observables evaluated through the SAME full chart.
Its lower integral factors by the proved actual measure product and
finite dependent Tonelli; local sigma-finiteness is derived. Individual
AE measurability is sufficient, and infinite integrals remain permitted.

For positive epsilon, the EXISTING regular lower functional also factors,
with its literal Definition-7.3 integer epsilon prefactor on every term.
No Definition-3.23 nonroot exponent is substituted, and no new operator
definition is introduced.

No arbitrary physical observable is assumed to split. This statement does
not identify the complete source Delta distribution or physical-prescription
indicator, insert a time restriction, or construct a general fixed-end
integral. Original fullness remains explicit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule MeasureTheory
open scoped ENNReal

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

/-- Tonelli for explicit component-local observables under the actual
original full regular associated measure. No local finite-integral premise
is needed, and no factorization of an unrelated observable is asserted. -/
theorem definition514FullRegularAssociatedMeasure_lintegral_prod
    (epsilon : ℝ)
    (observables : ∀ part : Option (Definition514SingleRoot M Hprev),
      Definition73RealAssociatedVariables d
        (definition514ComponentPart M Hprev part).data.incidence → ℝ≥0∞)
    (hmeasurable : ∀ part, AEMeasurable (observables part)
      ((componentSchedules part).definition73FullRegularAssociatedMeasure
        (definition514ComponentPart_isFull M Hprev hfull part)
        (definition514ComponentPart M Hprev part).wellFormed.linePathWellFormed
        (componentPresentations part) epsilon)) :
    (∫⁻ input, ∏ part : Option (Definition514SingleRoot M Hprev),
      observables part (definition514FullAssociatedMeasurableEquiv M Hprev hfull d input part)
      ∂sourceSchedule.definition73FullRegularAssociatedMeasure
        hfull M.1.wellFormed.linePathWellFormed sourcePresentations epsilon) =
      ∏ part : Option (Definition514SingleRoot M Hprev),
        ∫⁻ input, observables part input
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
  exact (preserving.lintegral_comp_emb chart.measurableEmbedding
    (fun inputs => ∏ part, observables part (inputs part))).trans
      (MeasureTheory.lintegral_fintype_prod_eq_prod hmeasurable)

/-- The EXISTING regular lower functional, including its literal
Definition-7.3 epsilon prefactor, factors for an explicitly component-local
observable. Infinite integrals and zero factors keep their ENNReal meaning;
positive epsilon is used only for the exact prefactor product. -/
theorem definition514FullRegularAssociatedLIntegral_prod
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (observables : ∀ part : Option (Definition514SingleRoot M Hprev),
      Definition73RealAssociatedVariables d
        (definition514ComponentPart M Hprev part).data.incidence → ℝ≥0∞)
    (hmeasurable : ∀ part, AEMeasurable (observables part)
      ((componentSchedules part).definition73FullRegularAssociatedMeasure
        (definition514ComponentPart_isFull M Hprev hfull part)
        (definition514ComponentPart M Hprev part).wellFormed.linePathWellFormed
        (componentPresentations part) epsilon)) :
    sourceSchedule.definition73FullRegularAssociatedLIntegral
      hfull M.1.wellFormed.linePathWellFormed sourcePresentations epsilon
      (fun input => ∏ part : Option (Definition514SingleRoot M Hprev),
        observables part (definition514FullAssociatedMeasurableEquiv M Hprev hfull d input part)) =
      ∏ part : Option (Definition514SingleRoot M Hprev),
        (componentSchedules part).definition73FullRegularAssociatedLIntegral
          (definition514ComponentPart_isFull M Hprev hfull part)
          (definition514ComponentPart M Hprev part).wellFormed.linePathWellFormed
          (componentPresentations part) epsilon (observables part) := by
  unfold RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
  rw [definition514FullAssociatedEpsilonFactor_ofReal_eq_prod M Hprev hfull d hepsilon,
    definition514FullRegularAssociatedMeasure_lintegral_prod M Hprev hfull sourceSchedule
      componentSchedules sourcePresentations componentPresentations epsilon observables hmeasurable]
  exact Finset.prod_mul_distrib.symm

end

end Boltzmann.HardSphere
