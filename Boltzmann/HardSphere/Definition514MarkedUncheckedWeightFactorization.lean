module

public import Boltzmann.HardSphere.Definition514MarkedPenroseRawTermProvenance

/-!
# Equation (5.60) for the unchecked (5.42) weight, read at root labels

Locked source: arXiv:2408.07818v3, equations (5.59)-(5.60), printed page 52;
equation (5.42), printed page 50.

The equation-(5.60) factorization is proved for the equation-(5.42) summand,
which reads an intrinsic root configuration of each component.  The
Remark-5.13 orbits of Part 2 of the proof of Proposition 5.16 are built from
the unchecked weight, which reads an external configuration on the component's
own root-label set.

This file transports the factorization across the explicit root-label chart:
the ambient unchecked weight at `z` is the product of the canonical component
unchecked weights at the component root-label configurations induced by `z`.
No new analytic content is added; the epsilon factors and the integrability
premises are the ones equation (5.60) already carries.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction
open MeasureTheory Classical
open scoped BigOperators ENNReal

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}

/-! ## The component root-label configurations induced by an ambient one -/

/-- The intrinsic component root configurations carried by an ambient
root-label configuration. -/
def definition514CanonicalMarkedComponentRoots (d : ℕ)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (z : Definition514RootLabelConfiguration d Q) :
    Definition514CanonicalMarkedComponentRootConfiguration d marked :=
  (definition514RootConfigurationMeasurableEquiv marked.molecule
    marked.previousLabels d).symm
    (definition514RootConfigurationOfLabels d marked z)

@[simp]
theorem definition514RootConfigurationMeasurableEquiv_componentRoots (d : ℕ)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (z : Definition514RootLabelConfiguration d Q) :
    definition514RootConfigurationMeasurableEquiv marked.molecule
        marked.previousLabels d
        (definition514CanonicalMarkedComponentRoots d marked z) =
      definition514RootConfigurationOfLabels d marked z :=
  (definition514RootConfigurationMeasurableEquiv marked.molecule
    marked.previousLabels d).apply_symm_apply _

/-- The retained component root-label configuration induced by `z`. -/
def definition514CanonicalRetainedRootLabelConfiguration (d : ℕ)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (z : Definition514RootLabelConfiguration d Q) :
    Definition514RootLabelConfiguration d
      (definition514CanonicalRetainedRootLabels marked) :=
  definition514MarkedRootConfigurationLabelEquiv
    (definition514CanonicalRetainedMarkedExactFAtRoot marked)
    (definition514CanonicalMarkedComponentRoots d marked z).1

/-- One discarded component root-label configuration induced by `z`. -/
def definition514CanonicalSingleRootLabelConfiguration (d : ℕ)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (z : Definition514RootLabelConfiguration d Q)
    (root : Definition514SingleRoot marked.molecule marked.previousLabels) :
    Definition514RootLabelConfiguration d {1} :=
  definition514MarkedRootConfigurationLabelEquiv
    (definition514CanonicalSingleEmptyMarkedComponent marked root)
    ((definition514CanonicalMarkedComponentRoots d marked z).2 root)

/-! ## The factorization -/

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
/-- **Equation (5.60) for the unchecked (5.42) weight.**  The ambient weight
at the external root-label configuration `z` is the product of the canonical
component weights at the component configurations `z` induces. -/
theorem definition514MarkedEquation542UncheckedPenroseWeight_factorization
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (certificate : Definition514CanonicalMarkedEquation559Certificate d
      penrose marked fA cumulant)
    (retainedIntegrable : Definition514MarkedEquation542Integrable penrose
      (definition514CanonicalRetainedMarkedExactFAtRoot marked) fA
      (cumulant.coherent.value marked.previousLabels))
    (singleIntegrable : ∀ root :
      Definition514SingleRoot marked.molecule marked.previousLabels,
      Definition514MarkedEquation542Integrable penrose
        (definition514CanonicalSingleEmptyMarkedComponent marked root) fA
        (cumulant.coherent.value ∅))
    (z : Definition514RootLabelConfiguration d Q) :
    definition514MarkedEquation542UncheckedPenroseWeight penrose marked epsilon fA
        (cumulant.coherent.value marked.previousLabels) z =
      definition514MarkedEquation542UncheckedPenroseWeight penrose
          (definition514CanonicalRetainedMarkedExactFAtRoot marked) epsilon fA
          (cumulant.coherent.value marked.previousLabels)
          (definition514CanonicalRetainedRootLabelConfiguration d marked z) *
        ∏ root : Definition514SingleRoot marked.molecule marked.previousLabels,
          definition514MarkedEquation542UncheckedPenroseWeight penrose
            (definition514CanonicalSingleEmptyMarkedComponent marked root) epsilon
            fA (cumulant.coherent.value ∅)
            (definition514CanonicalSingleRootLabelConfiguration d marked z root) := by
  have hfactor := definition514CanonicalMarkedPenroseSummand_fixedRoot_factorization
    d penrose marked epsilon hepsilon fA cumulant certificate retainedIntegrable
    singleIntegrable (definition514CanonicalMarkedComponentRoots d marked z)
  rw [definition514RootConfigurationMeasurableEquiv_componentRoots] at hfactor
  change definition514MarkedEquation542PenroseSummand penrose marked epsilon fA
      (cumulant.coherent.value marked.previousLabels)
      (definition514CanonicalMarkedDerivedAmbientIntegrable d penrose marked fA
        cumulant certificate retainedIntegrable singleIntegrable)
      (definition514RootConfigurationOfLabels d marked z) = _
  rw [hfactor]
  congr 1
  · change _ = definition514MarkedEquation542PenroseSummand penrose
      (definition514CanonicalRetainedMarkedExactFAtRoot marked) epsilon fA
      (cumulant.coherent.value marked.previousLabels) retainedIntegrable
      (definition514RootConfigurationOfLabels d
        (definition514CanonicalRetainedMarkedExactFAtRoot marked)
        (definition514CanonicalRetainedRootLabelConfiguration d marked z))
    rw [definition514CanonicalRetainedRootLabelConfiguration,
      definition514RootConfigurationOfLabels_markedRootConfigurationLabelEquiv]
  · refine Finset.prod_congr rfl fun root _ => ?_
    change definition514MarkedEquation542PenroseSummand penrose
        (definition514CanonicalSingleEmptyMarkedComponent marked root) epsilon fA
        (cumulant.coherent.value ∅) (singleIntegrable root) _ =
      definition514MarkedEquation542PenroseSummand penrose
        (definition514CanonicalSingleEmptyMarkedComponent marked root) epsilon fA
        (cumulant.coherent.value ∅) (singleIntegrable root)
        (definition514RootConfigurationOfLabels d
          (definition514CanonicalSingleEmptyMarkedComponent marked root)
          (definition514CanonicalSingleRootLabelConfiguration d marked z root))
    rw [definition514CanonicalSingleRootLabelConfiguration,
      definition514RootConfigurationOfLabels_markedRootConfigurationLabelEquiv]

end

end Boltzmann.HardSphere
