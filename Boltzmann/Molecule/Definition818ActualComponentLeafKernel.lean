module

public import Boltzmann.Molecule.Definition818ActualComponentNormalizedMeasure
public import Boltzmann.Molecule.Definition814ActualCutKernelScaling

/-!
# The actual component-product law at a cut-tree leaf

Formalization of Definition 8.16 and (8.7), printed page 74.
The leaf measure is constructed from the independently normalized laws of
ALL actual complete components and the inverse literal coordinate chart.
The original fixed tuple is restricted to each component; it is not
integrated or replaced by independent data. Equality with the whole leaf
profile law is proved by Definition818ActualComponentNormalizedMeasure, not postulated as a composition premise.

This supplies a kernel for substitution at EACH literal cut-tree leaf.
Applying it only to the root would give the original components, not the
final components after cutting. The future recursive consumer must keep
the existing free-before-fixed boundary readers unchanged. This file is
ordinary finite-profile algebra, not a native singular or limit theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualComponentLeafKernel

open Classical MeasureTheory ProbabilityTheory
open ActualComponentProfileDensity ActualComponentNormalizedMeasure
open FixedProfileFluxKernel ActualCutKernelScaling
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed) (d : ℕ)

local notation "Part" => fun component : data.incidence.MoleculeComponent =>
  MoleculeData.incidence (componentRestrictionData data wellFormed (singleton component))

/-- Each actual complete component contributes its own printed epsilon
factor and its existing profile law at the inherited original fixed tuple.
Components with no atoms, including isolated empty edges, stay indexed. -/
def normalizedComponentProductMeasure
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence) :
    Measure (∀ component, Definition73RealAssociatedVariables d (Part component)) :=
  Measure.pi fun component =>
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Part component) epsilon) •
      fixedProfileFluxKernel
        (componentPresentations data wellFormed presentations component) epsilon
        (componentProfiles data wellFormed profiles component)
        (fixedRestriction data wellFormed d fixed component)

/-- Reassemble the independently constructed component laws in the
original leaf carrier. No whole-leaf source measure occurs in this definition. -/
def assembledLeafMeasure
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence) :
    Measure (Definition73RealAssociatedVariables d data.incidence) :=
  Measure.map (ActualComponentProductCoordinates.associatedMeasurableEquiv
    data wellFormed d).symm
      (normalizedComponentProductMeasure data wellFormed d presentations epsilon profiles fixed)

/-- The independently constructed component measure is the original
normalized leaf law, with no all-C, fullness or connectedness assumption. -/
theorem assembledLeafMeasure_eq
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (measurableProfiles : ∀ atom, Measurable (profiles atom))
    (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence) :
    assembledLeafMeasure data wellFormed d presentations epsilon profiles fixed =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) •
        fixedProfileFluxKernel presentations epsilon profiles fixed := by
  unfold assembledLeafMeasure normalizedComponentProductMeasure
  rw [← map_normalized_fixedProfileFluxKernel data wellFormed d presentations
    positive profiles measurableProfiles finiteProfiles fixed]
  exact (ActualComponentProductCoordinates.associatedMeasurableEquiv
    data wellFormed d).map_symm_map

/-- The component-product construction is jointly measurable in the
original leaf's fixed input. Measurability is derived from the proved
measure identity, while the actual fiber remains the component product. -/
def componentLeafKernel
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (measurableProfiles : ∀ atom, Measurable (profiles atom))
    (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞) :
    Kernel (Definition73FixedPhaseConfiguration d data.incidence)
      (Definition73RealAssociatedVariables d data.incidence) where
  toFun := assembledLeafMeasure data wellFormed d presentations epsilon profiles
  measurable' := by
    letI := isSFiniteKernel_fixedProfileFluxKernel presentations epsilon profiles finiteProfiles
    have equality :
        assembledLeafMeasure data wellFormed d presentations epsilon profiles =
          (fun fixed => scaledKernel
            (ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon))
            (fixedProfileFluxKernel presentations epsilon profiles) fixed) := by
      funext fixed
      rw [assembledLeafMeasure_eq data wellFormed d presentations positive profiles
        measurableProfiles finiteProfiles fixed, scaledKernel_apply]
    rw [equality]
    exact (scaledKernel
      (ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon))
      (fixedProfileFluxKernel presentations epsilon profiles)).measurable

/-- The exact leaf kernel fiber is the inverse-chart image of the
independently normalized actual component measures. -/
theorem componentLeafKernel_apply
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (measurableProfiles : ∀ atom, Measurable (profiles atom))
    (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence) :
    componentLeafKernel data wellFormed d presentations positive profiles
        measurableProfiles finiteProfiles fixed =
      assembledLeafMeasure data wellFormed d presentations epsilon profiles fixed := rfl

/-- This equality permits component refinement at a literal tree leaf,
including one whose fixed tuple depends on an earlier free output. -/
theorem componentLeafKernel_eq
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (measurableProfiles : ∀ atom, Measurable (profiles atom))
    (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞) :
    letI := isSFiniteKernel_fixedProfileFluxKernel presentations epsilon profiles finiteProfiles
    componentLeafKernel data wellFormed d presentations positive profiles
        measurableProfiles finiteProfiles =
      scaledKernel (ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon))
        (fixedProfileFluxKernel presentations epsilon profiles) := by
  letI := isSFiniteKernel_fixedProfileFluxKernel presentations epsilon profiles finiteProfiles
  apply Kernel.ext
  intro fixed
  rw [componentLeafKernel_apply, scaledKernel_apply]
  exact assembledLeafMeasure_eq data wellFormed d presentations positive profiles
    measurableProfiles finiteProfiles fixed

/-- S-finiteness follows from the proved actual leaf identity; it is not
an extra analytic premise on the component product. -/
theorem isSFiniteKernel_componentLeafKernel
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (measurableProfiles : ∀ atom, Measurable (profiles atom))
    (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞) :
    IsSFiniteKernel (componentLeafKernel data wellFormed d presentations positive profiles
      measurableProfiles finiteProfiles) := by
  letI := isSFiniteKernel_fixedProfileFluxKernel presentations epsilon profiles finiteProfiles
  rw [componentLeafKernel_eq data wellFormed d presentations positive profiles
    measurableProfiles finiteProfiles]
  exact isSFiniteKernel_scaledKernel _ _ ENNReal.ofReal_ne_top

/-- The SAME arbitrary joint Q is evaluated on the reassembled original
leaf coordinates. In particular Q may couple distinct components. -/
theorem lintegral_componentLeafKernel
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (measurableProfiles : ∀ atom, Measurable (profiles atom))
    (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (Q : Definition73RealAssociatedVariables d data.incidence → ℝ≥0∞) :
    (∫⁻ input, Q input ∂componentLeafKernel data wellFormed d presentations positive
      profiles measurableProfiles finiteProfiles fixed) =
      ∫⁻ inputs, Q ((ActualComponentProductCoordinates.associatedMeasurableEquiv
        data wellFormed d).symm inputs)
        ∂normalizedComponentProductMeasure data wellFormed d presentations epsilon profiles fixed := by
  rw [componentLeafKernel_apply, assembledLeafMeasure, lintegral_map_equiv]

end

end Boltzmann.Molecule.ActualComponentLeafKernel
