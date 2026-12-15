module

public import Boltzmann.Molecule.Definition818ActualComponentNormalization
public import Boltzmann.Molecule.Definition818ActualComponentProfileMeasure

/-!
# Each actual complete component carries its own printed normalization

The existing ordinary profile law, scaled by its original factor from
(7.6), is transported to the product of the independently defined actual
singleton-component profile laws, each scaled by its own printed factor.
Every component uses the literal restriction of the SAME supplied fixed
tuple. The complete joint test is pulled through the actual inverse chart;
it is not assumed to factor over components.

Empty and atom-free components remain in the product. This is a finite
profile measure identity with arbitrary fixed-end orientations, not a
native singular contraction, limit interchange or unrestricted Delta law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualComponentNormalizedMeasure

open Classical MeasureTheory ProbabilityTheory
open ActualComponentCarrierPartition ActualComponentProfileDensity
open ActualComponentProfileMeasure FixedProfileFluxKernel
open scoped ENNReal BigOperators

noncomputable section

private theorem pi_smul_finite {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ index, MeasurableSpace (X index)] (μ : ∀ index, Measure (X index))
    [∀ index, SigmaFinite (μ index)] (coefficient : ι → ℝ≥0∞)
    (finite : ∀ index, coefficient index ≠ ∞) :
    (Measure.pi fun index => coefficient index • μ index) =
      (∏ index, coefficient index) • Measure.pi μ := by
  letI : ∀ index, SigmaFinite (coefficient index • μ index) := fun index => by
    rw [← withDensity_const]
    exact SigmaFinite.withDensity_of_ne_top' (fun _ => finite index)
  apply Measure.pi_eq
  intro sets _
  simp only [Measure.smul_apply, Measure.pi_pi, smul_eq_mul,
    Finset.prod_mul_distrib]

private theorem sigmaFinite_fixedProfileFluxKernel
    {M : RawIncidence} {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (profiles : M.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (measurableProfiles : ∀ atom, Measurable (profiles atom))
    (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞)
    (fixed : Definition73FixedPhaseConfiguration d M) :
    SigmaFinite (fixedProfileFluxKernel presentations epsilon profiles fixed) := by
  rw [fixedProfileFluxKernel, Kernel.withDensity_apply _
    (measurable_fixedProfileFluxDensity presentations epsilon profiles measurableProfiles)]
  change SigmaFinite ((definition73RealAssociatedLebesgueVolume d M).withDensity
    (fixedProfileFluxDensity presentations epsilon profiles fixed))
  exact SigmaFinite.withDensity_of_ne_top'
    (fixedProfileFluxDensity_ne_top presentations epsilon profiles finiteProfiles fixed)

variable (data : MoleculeData) (wellFormed : data.WellFormed) (d : ℕ)

local notation "Part" => fun component : data.incidence.MoleculeComponent =>
  MoleculeData.incidence (componentRestrictionData data wellFormed (singleton component))

/-- The original normalized ordinary law becomes the product of actual
component laws, each independently carrying its OWN printed factor. -/
theorem map_normalized_fixedProfileFluxKernel
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (measurableProfiles : ∀ atom, Measurable (profiles atom))
    (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence) :
    Measure.map (ActualComponentProductCoordinates.associatedMeasurableEquiv data wellFormed d)
      (ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) •
        fixedProfileFluxKernel presentations epsilon profiles fixed) =
      Measure.pi fun component =>
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Part component) epsilon) •
          fixedProfileFluxKernel
            (componentPresentations data wellFormed presentations component) epsilon
            (componentProfiles data wellFormed profiles component)
            (fixedRestriction data wellFormed d fixed component) := by
  let measures := fun component : data.incidence.MoleculeComponent =>
    fixedProfileFluxKernel
      (componentPresentations data wellFormed presentations component) epsilon
      (componentProfiles data wellFormed profiles component)
      (fixedRestriction data wellFormed d fixed component)
  let coefficients := fun component : data.incidence.MoleculeComponent =>
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Part component) epsilon)
  letI : ∀ component, SigmaFinite (measures component) := fun component =>
    sigmaFinite_fixedProfileFluxKernel
      (componentPresentations data wellFormed presentations component) epsilon
      (componentProfiles data wellFormed profiles component)
      (fun atom => measurableProfiles (atomSigmaEquiv data wellFormed ⟨component, atom⟩))
      (fun atom point =>
        finiteProfiles (atomSigmaEquiv data wellFormed ⟨component, atom⟩) point)
      (fixedRestriction data wellFormed d fixed component)
  have factorProduct : (∏ component, coefficients component) =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) := by
    dsimp only [coefficients]
    rw [← ActualComponentNormalization.associatedEpsilonFactor_prod
      data wellFormed d hepsilon.ne']
    exact (ENNReal.ofReal_prod_of_nonneg
      (fun component _ => (zpow_pos hepsilon
        (definition73AssociatedEpsilonExponent d (Part component))).le)).symm
  rw [Measure.map_smul _
      (ActualComponentProductCoordinates.associatedMeasurableEquiv data wellFormed d).measurable.aemeasurable,
    map_fixedProfileFluxKernel data wellFormed d
    presentations epsilon profiles measurableProfiles finiteProfiles fixed]
  change
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) •
        Measure.pi measures =
      Measure.pi (fun component => coefficients component • measures component)
  rw [pi_smul_finite measures coefficients (fun _ => ENNReal.ofReal_ne_top), factorProduct]

/-- The SAME arbitrary original nonnegative joint Q, including infinite
values, is integrated against the independently normalized component
laws. No L1, support, factorization or component-fullness premise is added. -/
theorem lintegral_normalized_fixedProfileFluxKernel_eq_componentProduct
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (measurableProfiles : ∀ atom, Measurable (profiles atom))
    (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (Q : Definition73RealAssociatedVariables d data.incidence → ℝ≥0∞) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ input, Q input ∂fixedProfileFluxKernel presentations epsilon profiles fixed) =
      ∫⁻ inputs,
        Q ((ActualComponentProductCoordinates.associatedMeasurableEquiv
          data wellFormed d).symm inputs)
        ∂Measure.pi (fun component =>
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Part component) epsilon) •
            fixedProfileFluxKernel
              (componentPresentations data wellFormed presentations component) epsilon
              (componentProfiles data wellFormed profiles component)
              (fixedRestriction data wellFormed d fixed component)) := by
  rw [← map_normalized_fixedProfileFluxKernel data wellFormed d presentations
    hepsilon profiles measurableProfiles finiteProfiles fixed, lintegral_map_equiv]
  simp only [MeasurableEquiv.symm_apply_apply, lintegral_smul_measure, smul_eq_mul]

end

end Boltzmann.Molecule.ActualComponentNormalizedMeasure
