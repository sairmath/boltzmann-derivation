module

public import Boltzmann.HardSphere.Definition514FullWindowedAssociatedMeasureProduct

/-!
# A literal nonnegative product on the original strict associated domain

Locked source: arXiv:2408.07818v3, Definition 5.14 and Definition 7.3,
equation (7.5), in the explicitly full setting of Proposition 7.5,
printed pp. 49 and 64--67.

The nonnegative observable is explicitly the product of the supplied
component observables evaluated through the SAME full-real component chart.
Its original strict-domain integral against the actual full regular measure
equals the product of the actual local strict-domain integrals. Local AE
measurability is required ONLY for the actual restricted measures; neither
global measurability nor finite integrals are assumed. Sigma-finiteness of
the restricted measures follows from that of the genuine local measures.

Every source and local parent inequality and strict layer endpoint is
retained. Independent schedules/presentations, arbitrary real epsilon,
all dimensions, empty ends and empty parts remain. No epsilon prefactor is
inserted, no physical observable is assumed to split, and no full Delta,
physical-indicator or Proposition-7.5 identification is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule MeasureTheory
open scoped ENNReal BigOperators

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

/-- Exact nonnegative product integration on the ORIGINAL strict domain.
Each observable need only be AE measurable on its actual local restricted
regular measure; no finiteness or global measurability is required. -/
theorem definition514FullRegularAssociatedMeasure_timeDomain_lintegral_prod
    (tau : PositiveLayerWidth) (epsilon : ℝ)
    (observable : ∀ part : Option (Definition514SingleRoot M Hprev),
      Definition73RealAssociatedVariables d
        (definition514ComponentPart M Hprev part).data.incidence → ℝ≥0∞)
    (measurableObservable : ∀ part,
      AEMeasurable (observable part)
        (((componentSchedules part).definition73FullRegularAssociatedMeasure
          (d := d) (definition514ComponentPart_isFull M Hprev hfull part)
          (definition514ComponentPart M Hprev part).wellFormed.linePathWellFormed
          (componentPresentations part) epsilon).restrict
            {input | input.2 ∈ definition73RealAssociatedTimeDomain
              (definition514ComponentPart M Hprev part).data.layers tau})) :
    (∫⁻ input in {input | input.2 ∈ definition73RealAssociatedTimeDomain M.1.data.layers tau},
      ∏ part : Option (Definition514SingleRoot M Hprev),
        observable part (definition514FullAssociatedMeasurableEquiv M Hprev hfull d input part)
      ∂sourceSchedule.definition73FullRegularAssociatedMeasure
        hfull M.1.wellFormed.linePathWellFormed sourcePresentations epsilon) =
      ∏ part : Option (Definition514SingleRoot M Hprev),
        ∫⁻ input in {input | input.2 ∈ definition73RealAssociatedTimeDomain
            (definition514ComponentPart M Hprev part).data.layers tau},
          observable part input
          ∂(componentSchedules part).definition73FullRegularAssociatedMeasure
            (definition514ComponentPart_isFull M Hprev hfull part)
            (definition514ComponentPart M Hprev part).wellFormed.linePathWellFormed
            (componentPresentations part) epsilon := by
  let chart := definition514FullAssociatedMeasurableEquiv M Hprev hfull d
  let sourceRestricted :=
    (sourceSchedule.definition73FullRegularAssociatedMeasure
      (d := d) hfull M.1.wellFormed.linePathWellFormed sourcePresentations epsilon).restrict
        {input | input.2 ∈ definition73RealAssociatedTimeDomain M.1.data.layers tau}
  let localFull (part : Option (Definition514SingleRoot M Hprev)) :=
    (componentSchedules part).definition73FullRegularAssociatedMeasure
      (d := d) (definition514ComponentPart_isFull M Hprev hfull part)
      (definition514ComponentPart M Hprev part).wellFormed.linePathWellFormed
      (componentPresentations part) epsilon
  let localRestricted (part : Option (Definition514SingleRoot M Hprev)) :=
    (localFull part).restrict
      {input | input.2 ∈ definition73RealAssociatedTimeDomain
        (definition514ComponentPart M Hprev part).data.layers tau}
  letI : ∀ part, SigmaFinite (localFull part) := fun part =>
    (componentSchedules part).sigmaFinite_definition73FullRegularAssociatedMeasure
      (definition514ComponentPart_isFull M Hprev hfull part)
      (definition514ComponentPart M Hprev part).wellFormed.linePathWellFormed
      (componentPresentations part) epsilon
  letI : ∀ part, SigmaFinite (localRestricted part) := fun _ => inferInstance
  have preserves : MeasurePreserving chart sourceRestricted (Measure.pi localRestricted) :=
    ⟨chart.measurable,
      definition514FullRegularAssociatedMeasure_restrict_timeDomain_map_eq_components
        M Hprev hfull sourceSchedule componentSchedules sourcePresentations
        componentPresentations tau epsilon⟩
  change (∫⁻ input, ∏ part, observable part (chart input part) ∂sourceRestricted) =
    ∏ part, ∫⁻ input, observable part input ∂localRestricted part
  exact (preserves.lintegral_comp_emb chart.measurableEmbedding
    (fun inputs => ∏ part, observable part (inputs part))).trans
      (MeasureTheory.lintegral_fintype_prod_eq_prod measurableObservable)

end

end Boltzmann.HardSphere
