module

public import Boltzmann.HardSphere.Definition514RegularExtensionBottomEvents
public import Boltzmann.HardSphere.Definition514AssociatedBottomVolume
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Actual regular bottom events: ordinary-volume product and signed integrals

Locked source: Definition 5.14 and the complete-component decomposition
in Proposition 5.16, printed pp. 49--53; Definition 7.3, Remark 7.4 and
Proposition 7.5, printed pp. 64--67. These results concern precisely the
ordinary all-bottom event constructed from original regular contacts and
the entire strict time domain. They do not identify it with a physical
prescription indicator or replace the singular associated measure.

The Option-indexed family retains its actual residual part, every actual
single-root component and all empty ends. No fullness, positive diameter,
total time order or supplied component-compatibility hypothesis is added.
Signed product integrability is derived from the actual local event L1
conditions, not from stronger full-phase-space L1 assumptions.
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
    {d : ℕ}
    (sourcePresentations : M.1.data.incidence.Definition73AtomBranchPresentationFamily)
    (componentPresentations : ∀ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) (epsilon : ℝ)

attribute [local instance 100] Fintype.ofFinite

/-- The exact original bottom-event volume becomes the product of the
actual component bottom-event volumes under the literal bottom chart. -/
theorem definition514RegularBottomVolume_map_eq_components :
    ((volume : Measure (Definition73BottomEndPhaseConfiguration d M.1.data.incidence)).restrict
      (definition73RegularTimeExtensionBottomSet sourcePresentations epsilon
        (definition73RealAssociatedTimeDomain M.1.data.layers tau))).map
      (definition514AssociatedBottomMeasurableEquiv M Hprev d) =
    Measure.pi (fun part : Option (Definition514SingleRoot M Hprev) =>
      (volume : Measure (Definition73BottomEndPhaseConfiguration d
        (definition514ComponentPart M Hprev part).data.incidence)).restrict
        (definition73RegularTimeExtensionBottomSet (componentPresentations part) epsilon
          (definition73RealAssociatedTimeDomain
            (definition514ComponentPart M Hprev part).data.layers tau))) := by
  letI : ∀ part : Option (Definition514SingleRoot M Hprev),
      SigmaFinite (volume : Measure (Definition73BottomEndPhaseConfiguration d
        (definition514ComponentPart M Hprev part).data.incidence)) := by
    intro part
    rw [MeasureTheory.volume_pi]
    exact Measure.pi.sigmaFinite _
  let chart := definition514AssociatedBottomMeasurableEquiv M Hprev d
  rw [definition514RegularTimeExtensionBottomSet_eq_components M Hprev
    sourcePresentations componentPresentations tau epsilon]
  rw [← chart.restrict_map, (measurePreserving_definition514AssociatedBottomMeasurableEquiv
    M Hprev d).map_eq, MeasureTheory.volume_pi]
  exact Measure.restrict_pi_pi _ _

/-- Actual local-event integrability gives original-event integrability
of the literal component product and its exact signed integral product. -/
theorem definition514RegularBottomEvent_integrable_and_integral_prod
    (observables : ∀ part : Option (Definition514SingleRoot M Hprev),
      Definition73BottomEndPhaseConfiguration d
        (definition514ComponentPart M Hprev part).data.incidence → ℝ)
    (hintegrable : ∀ part, IntegrableOn (observables part)
      (definition73RegularTimeExtensionBottomSet (componentPresentations part) epsilon
        (definition73RealAssociatedTimeDomain
          (definition514ComponentPart M Hprev part).data.layers tau)) volume) :
    IntegrableOn
      (fun bottom => ∏ part : Option (Definition514SingleRoot M Hprev),
        observables part (definition514AssociatedBottomMeasurableEquiv M Hprev d bottom part))
      (definition73RegularTimeExtensionBottomSet sourcePresentations epsilon
        (definition73RealAssociatedTimeDomain M.1.data.layers tau)) volume ∧
    (∫ bottom in definition73RegularTimeExtensionBottomSet sourcePresentations epsilon
        (definition73RealAssociatedTimeDomain M.1.data.layers tau),
      ∏ part : Option (Definition514SingleRoot M Hprev),
        observables part (definition514AssociatedBottomMeasurableEquiv M Hprev d bottom part)) =
      ∏ part : Option (Definition514SingleRoot M Hprev),
        ∫ bottom in definition73RegularTimeExtensionBottomSet (componentPresentations part) epsilon
            (definition73RealAssociatedTimeDomain
              (definition514ComponentPart M Hprev part).data.layers tau),
          observables part bottom := by
  letI : ∀ part : Option (Definition514SingleRoot M Hprev),
      SigmaFinite (volume : Measure (Definition73BottomEndPhaseConfiguration d
        (definition514ComponentPart M Hprev part).data.incidence)) := by
    intro part
    rw [MeasureTheory.volume_pi]
    exact Measure.pi.sigmaFinite _
  let chart := definition514AssociatedBottomMeasurableEquiv M Hprev d
  let localMeasure (part : Option (Definition514SingleRoot M Hprev)) :=
    (volume : Measure (Definition73BottomEndPhaseConfiguration d
      (definition514ComponentPart M Hprev part).data.incidence)).restrict
      (definition73RegularTimeExtensionBottomSet (componentPresentations part) epsilon
        (definition73RealAssociatedTimeDomain
          (definition514ComponentPart M Hprev part).data.layers tau))
  letI : ∀ part, SigmaFinite (localMeasure part) := fun part =>
    MeasureTheory.Restrict.sigmaFinite _ _
  let sourceMeasure :=
    (volume : Measure (Definition73BottomEndPhaseConfiguration d M.1.data.incidence)).restrict
      (definition73RegularTimeExtensionBottomSet sourcePresentations epsilon
        (definition73RealAssociatedTimeDomain M.1.data.layers tau))
  have preserving : MeasurePreserving chart sourceMeasure (Measure.pi localMeasure) :=
    ⟨chart.measurable, definition514RegularBottomVolume_map_eq_components M Hprev
      sourcePresentations componentPresentations tau epsilon⟩
  have integrableProduct : Integrable
      (fun inputs => ∏ part, observables part (inputs part)) (Measure.pi localMeasure) :=
    Integrable.fintype_prod_dep hintegrable
  constructor
  · simpa only [Function.comp_def, chart, sourceMeasure, IntegrableOn] using
      (preserving.integrable_comp_emb chart.measurableEmbedding
        (g := fun inputs => ∏ part, observables part (inputs part))).mpr integrableProduct
  · exact (preserving.integral_comp'
      (fun inputs => ∏ part, observables part (inputs part))).trans
        (MeasureTheory.integral_fintype_prod_eq_prod observables)

end

end Boltzmann.HardSphere
