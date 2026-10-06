module

public import Boltzmann.Molecule.Definition818ActualComponentProductCoordinates
public import Boltzmann.Molecule.Definition818ActualComponentProfileDensity
public import Boltzmann.Molecule.Definition818FinitePiDensity

/-!
# Same-input ordinary profile measure on actual complete components

Definition 8.16 and (8.7), locked paper printed page 74. The measure on
each actual singleton component is its existing fixedProfileFluxKernel at
the literal inherited fixed tuple. Their product, constructed independently
of the original source measure, is the exact coordinate image of that
source. The joint test Q is never replaced by a product of component tests.

This is an ordinary finite-profile statement. No singular limit interchange,
physical Q convergence, native mixed-fixed contraction or linked-source
disjoint-union identity is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualComponentProfileMeasure

open Classical MeasureTheory ProbabilityTheory
open ActualComponentProfileDensity FixedProfileFluxKernel
open scoped ENNReal BigOperators

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed) (d : ℕ)

local notation "Part" => fun component : data.incidence.MoleculeComponent =>
  MoleculeData.incidence (componentRestrictionData data wellFormed (singleton component))

/-- Independently evaluated component profile laws, each at the SAME
original fixed coordinates restricted by its actual edge decoder. -/
def componentProductMeasure
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence) :
    Measure (∀ component, Definition73RealAssociatedVariables d (Part component)) :=
  Measure.pi fun component =>
    fixedProfileFluxKernel (componentPresentations data wellFormed presentations component)
      epsilon (componentProfiles data wellFormed profiles component)
      (fixedRestriction data wellFormed d fixed component)

private theorem componentProductMeasure_eq_withDensity
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (measurableProfiles : ∀ atom, Measurable (profiles atom))
    (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence) :
    componentProductMeasure data wellFormed d presentations epsilon profiles fixed =
      (Measure.pi fun component =>
        definition73RealAssociatedLebesgueVolume d (Part component)).withDensity
        (fun inputs => ∏ component,
          fixedProfileFluxDensity (componentPresentations data wellFormed presentations component)
            epsilon (componentProfiles data wellFormed profiles component)
            (fixedRestriction data wellFormed d fixed component) (inputs component)) := by
  unfold componentProductMeasure
  have fibers (component : data.incidence.MoleculeComponent) :
      fixedProfileFluxKernel (componentPresentations data wellFormed presentations component)
        epsilon (componentProfiles data wellFormed profiles component)
        (fixedRestriction data wellFormed d fixed component) =
      (definition73RealAssociatedLebesgueVolume d (Part component)).withDensity
        (fixedProfileFluxDensity (componentPresentations data wellFormed presentations component)
          epsilon (componentProfiles data wellFormed profiles component)
          (fixedRestriction data wellFormed d fixed component)) := by
    rw [fixedProfileFluxKernel, Kernel.withDensity_apply _
      (measurable_fixedProfileFluxDensity
        (componentPresentations data wellFormed presentations component)
        epsilon (componentProfiles data wellFormed profiles component)
        (fun atom => measurableProfiles _))]
    rfl
  simp_rw [fibers]
  apply FinitePiDensity.pi_withDensity
  · intro component
    exact (measurable_fixedProfileFluxDensity _ _ _
      (fun atom => measurableProfiles _)).of_uncurry_left
  · intro component input
    exact fixedProfileFluxDensity_ne_top _ _ _
      (fun atom point => finiteProfiles _ point) _ input

/-- Exact equality of measures under the literal complete-component
coordinate chart. No component factorization law is an input. -/
theorem map_fixedProfileFluxKernel
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (measurableProfiles : ∀ atom, Measurable (profiles atom))
    (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence) :
    Measure.map (ActualComponentProductCoordinates.associatedMeasurableEquiv data wellFormed d)
      (fixedProfileFluxKernel presentations epsilon profiles fixed) =
        componentProductMeasure data wellFormed d presentations epsilon profiles fixed := by
  let chart := ActualComponentProductCoordinates.associatedMeasurableEquiv data wellFormed d
  let density := fun inputs : ∀ component, Definition73RealAssociatedVariables d (Part component) =>
    ∏ component,
      fixedProfileFluxDensity (componentPresentations data wellFormed presentations component)
        epsilon (componentProfiles data wellFormed profiles component)
        (fixedRestriction data wellFormed d fixed component) (inputs component)
  have measurableDensity : Measurable density := by
    apply Finset.measurable_prod
    intro component _
    exact ((measurable_fixedProfileFluxDensity _ _ _
      (fun atom => measurableProfiles _)).of_uncurry_left).comp (measurable_pi_apply component)
  have densityChart (input : Definition73RealAssociatedVariables d data.incidence) :
      density (chart input) = fixedProfileFluxDensity presentations epsilon profiles fixed input :=
    (fixedProfileFluxDensity_eq_prod data wellFormed d presentations epsilon profiles fixed input).symm
  apply Measure.ext_of_lintegral _
  intro Q hQ
  rw [lintegral_map hQ chart.measurable,
    lintegral_fixedProfileFluxKernel presentations epsilon profiles measurableProfiles fixed
      (Q := fun input => Q (chart input))
      (hQ.comp chart.measurable),
    componentProductMeasure_eq_withDensity data wellFormed d presentations epsilon profiles
      measurableProfiles finiteProfiles fixed,
    lintegral_withDensity_eq_lintegral_mul _ measurableDensity hQ]
  calc
    _ = ∫⁻ input, density (chart input) * Q (chart input)
        ∂definition73RealAssociatedLebesgueVolume d data.incidence := by
      apply lintegral_congr
      intro input
      rw [densityChart, mul_comm]
    _ = _ := (ActualComponentProductCoordinates.measurePreserving_associatedMeasurableEquiv
      data wellFormed d).lintegral_comp (measurableDensity.mul hQ)

/-- The SAME original joint Q is integrated against the actual component
laws. Couplings between components stay in Q, and fixed ends are parameters.
Infinite nonnegative integrals and atom-free components remain included. -/
theorem lintegral_fixedProfileFluxKernel_eq_componentProduct
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (measurableProfiles : ∀ atom, Measurable (profiles atom))
    (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (Q : Definition73RealAssociatedVariables d data.incidence → ℝ≥0∞) :
    (∫⁻ input, Q input ∂fixedProfileFluxKernel presentations epsilon profiles fixed) =
      ∫⁻ inputs,
        Q ((ActualComponentProductCoordinates.associatedMeasurableEquiv data wellFormed d).symm inputs)
        ∂componentProductMeasure data wellFormed d presentations epsilon profiles fixed := by
  rw [← map_fixedProfileFluxKernel data wellFormed d presentations epsilon profiles
    measurableProfiles finiteProfiles fixed]
  rw [lintegral_map_equiv]
  simp only [MeasurableEquiv.symm_apply_apply]

end

end Boltzmann.Molecule.ActualComponentProfileMeasure
