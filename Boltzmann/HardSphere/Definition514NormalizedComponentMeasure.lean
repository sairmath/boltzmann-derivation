module

public import Boltzmann.HardSphere.Definition514SingleComponentExactT
public import Boltzmann.HardSphere.Definition514ComponentProductMeasure

/-!
# Product measure on the normalized Definition-5.7 T components

C473 splits the original configuration measure using the canonically
restricted single components with their inherited physical labels.  C472
then normalizes the unique root label of each such component to `1` by
postcomposition.  That normalization changes labels but definitionally leaves
the entire molecule data unchanged.  This file records the resulting explicit
representation bridge and restates the full and nonroot measure equivalences
on the genuine exact `T` family.

No label-dependent factor is transported silently: C476 separately supplies
the required inverse-swap formula.  This file asserts no Penrose-operator
locality, integral factorization of a product integrand, (5.58), (5.61), or
Proposition 5.16.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction
open MeasureTheory Classical
open scoped ENNReal

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)

private abbrev residual := canonicalComponentRestrictionLabeledMolecule M.1
  (definition514CanonicalResidualComponents M.1 Hprev)

private abbrev normalizedSingle (root : Definition514SingleRoot M Hprev) :=
  definition514NormalizedSingleComponent M Hprev root

/-- Root-label normalization changes only the labeling: the normalized exact
`T` representative has literally the same molecule data as its inherited
single-component restriction. -/
theorem definition514NormalizedSingleComponent_data_eq
    (root : Definition514SingleRoot M Hprev) :
    (definition514NormalizedSingleComponentExactT M Hprev root).1.data =
      (definition514SingleComponent M Hprev root).data :=
  rfl

/-- Full phase configurations of the residual and normalized exact `T`
family are measurably equivalent to the original full phase configuration. -/
def definition514NormalizedComponentConfigurationMeasurableEquiv (d : ℕ) :
    (((residual M Hprev).data.incidence.Line → PhasePoint d) ×
      (∀ root : Definition514SingleRoot M Hprev,
        (normalizedSingle M Hprev root).data.incidence.Line → PhasePoint d)) ≃ᵐ
      (M.1.data.incidence.Line → PhasePoint d) :=
  definition514ComponentConfigurationMeasurableEquiv M Hprev d

/-- The full normalized-`T` component coordinate map preserves genuine
finite product Lebesgue volume. -/
theorem measurePreserving_definition514NormalizedComponentConfigurationMeasurableEquiv
    (d : ℕ) :
    MeasurePreserving
      (definition514NormalizedComponentConfigurationMeasurableEquiv M Hprev d)
      ((volume : Measure ((residual M Hprev).data.incidence.Line → PhasePoint d)).prod
        (volume : Measure (∀ root : Definition514SingleRoot M Hprev,
          (normalizedSingle M Hprev root).data.incidence.Line → PhasePoint d)))
      volume :=
  measurePreserving_definition514ComponentConfigurationMeasurableEquiv M Hprev d

/-- The actual nonroot configuration equivalence with the discarded factors
written on the normalized exact `T` representatives. -/
def definition514NormalizedComponentNonrootConfigurationMeasurableEquiv (d : ℕ) :
    (MoleculeNonrootConfiguration d (residual M Hprev).data ×
      (∀ root : Definition514SingleRoot M Hprev,
        MoleculeNonrootConfiguration d (normalizedSingle M Hprev root).data)) ≃ᵐ
      MoleculeNonrootConfiguration d M.1.data :=
  definition514ComponentNonrootConfigurationMeasurableEquiv M Hprev d

/-- Nonroot product Lebesgue volume is preserved after the explicit
root-label normalization.  This uses data identity, not an inferred equality
of label-dependent integrands. -/
theorem measurePreserving_definition514NormalizedComponentNonrootConfigurationMeasurableEquiv
    (d : ℕ) :
    MeasurePreserving
      (definition514NormalizedComponentNonrootConfigurationMeasurableEquiv M Hprev d)
      ((volume : Measure (MoleculeNonrootConfiguration d (residual M Hprev).data)).prod
        (volume : Measure (∀ root : Definition514SingleRoot M Hprev,
          MoleculeNonrootConfiguration d (normalizedSingle M Hprev root).data)))
      volume :=
  measurePreserving_definition514ComponentNonrootConfigurationMeasurableEquiv M Hprev d

/-- With the original root and normalized chart fixed, the original nonroot
integral is exactly the integral over the residual and normalized exact `T`
coordinates.  Integrability, real integration, and ENN integration retain
their separate statements. -/
theorem definition514_normalizedComponent_fixedRoot_integrals (d : ℕ)
    (labels : NormalizedLineLabeling M.1.data.incidence)
    (root : MoleculeRootConfiguration d M.1.data)
    (f : Configuration d M.1.data.incidence.lineCount → ℝ)
    (g : Configuration d M.1.data.incidence.lineCount → ℝ≥0∞) :
    let e := definition514NormalizedComponentNonrootConfigurationMeasurableEquiv
      M Hprev d
    let μ := (volume : Measure (MoleculeNonrootConfiguration d
      (residual M Hprev).data)).prod
      (volume : Measure (∀ index : Definition514SingleRoot M Hprev,
        MoleculeNonrootConfiguration d (normalizedSingle M Hprev index).data))
    (Integrable (fun z => f (assembleMoleculeConfiguration labels (root, e z))) μ ↔
      Integrable (fun z => f (assembleMoleculeConfiguration labels (root, z)))) ∧
    (∫ z, f (assembleMoleculeConfiguration labels (root, e z)) ∂μ) =
      (∫ z, f (assembleMoleculeConfiguration labels (root, z))) ∧
    (∫⁻ z, g (assembleMoleculeConfiguration labels (root, e z)) ∂μ) =
      (∫⁻ z, g (assembleMoleculeConfiguration labels (root, z))) :=
  definition514_component_fixedRoot_integrals M Hprev d labels root f g

end

end Boltzmann.HardSphere
