module

public import Boltzmann.HardSphere.Remark513Definition511SubtypeAverage
public import Boltzmann.HardSphere.Remark513Equation532PhysicalCovariance

/-!
# Equation (5.32) on Definition-5.11 classes

This file descends the signed equation-(5.32) term to the regular and error
Definition-5.11 classes.  The complete finite configuration is expressed in
the canonical internal line chart `Identity.equivFin`, while the remaining
root argument is supplied by a fixed `PaperConfiguration d s`.

Integrability is an explicit family hypothesis, quantified over every exact
Definition-5.7 representative in the canonical chart.  Physical covariance
of the density family and carrier-exact equation (5.15) make the resulting
raw terms invariant under physical labeled-molecule isomorphisms.  The
existing subtype-valued Remark-5.13 average can therefore descend them to
Definition-5.11 quotient classes.

This construction does not identify the canonical internal chart with the
normalized physical chart `j |-> j - 1`.  It also does not construct the
integrability family or density covariance, prove outer summability, or
assert the complete equation-(5.34) identity.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

noncomputable section

/-! ## Exact representatives as one-layer molecules -/

/-- Regard an exact regular Definition-5.7 representative as a one-layer
molecule on its specified physical layer. -/
def definition57ExactFToOneLayerMolecule
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : Definition57ExactF parameters ell s) :
    Definition57OneLayerMolecule ell where
  molecule := M.1
  layer_positive := M.2.1.1
  lowestLayer_eq := M.2.1.2.1.1
  highestLayer_eq := M.2.1.2.1.2

/-- Regard an exact error Definition-5.7 representative as a one-layer
molecule on its specified physical layer. -/
def definition57ExactFErrorToOneLayerMolecule
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : Definition57ExactFError parameters ell s) :
    Definition57OneLayerMolecule ell where
  molecule := M.1
  layer_positive := M.2.1.1
  lowestLayer_eq := M.2.1.2.1.1
  highestLayer_eq := M.2.1.2.1.2

@[simp]
theorem definition57ExactFToOneLayerMolecule_molecule
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : Definition57ExactF parameters ell s) :
    (definition57ExactFToOneLayerMolecule parameters ell s M).molecule =
      M.1 :=
  rfl

@[simp]
theorem definition57ExactFErrorToOneLayerMolecule_molecule
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : Definition57ExactFError parameters ell s) :
    (definition57ExactFErrorToOneLayerMolecule
      parameters ell s M).molecule = M.1 :=
  rfl

/-- The one-layer conversion retains the regular representative's literal
paper root-label interval `[1, s]`. -/
theorem definition57ExactFToOneLayerMolecule_rootLabelSet_eq_Icc
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : Definition57ExactF parameters ell s) :
    (definition57ExactFToOneLayerMolecule parameters ell s M).molecule.labels.rootLabelSet
        (definition57ExactFToOneLayerMolecule
          parameters ell s M).molecule.data.layers =
      Finset.Icc 1 s :=
  definition57ExactF_rootLabelSet_eq_Icc parameters ell s M

/-- The one-layer conversion retains the error representative's literal
paper root-label interval `[1, s]`. -/
theorem definition57ExactFErrorToOneLayerMolecule_rootLabelSet_eq_Icc
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : Definition57ExactFError parameters ell s) :
    (definition57ExactFErrorToOneLayerMolecule
      parameters ell s M).molecule.labels.rootLabelSet
        (definition57ExactFErrorToOneLayerMolecule
          parameters ell s M).molecule.data.layers =
      Finset.Icc 1 s :=
  definition57ExactFError_rootLabelSet_eq_Icc parameters ell s M

/-! ## Explicit integrability families -/

/-- Canonical-chart signed integrability for every exact regular
Definition-5.7 representative. -/
def Definition57ExactFEquation532CanonicalSignedIntegrableFamily
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d) : Prop :=
  ∀ M : Definition57ExactF parameters ell s,
    Definition57Equation532SignedIntegrable penrose
      (definition57ExactFToOneLayerMolecule parameters ell s M)
      tau density
      (MoleculeDataIso.canonicalNormalizedLineLabeling
        (definition57ExactFToOneLayerMolecule
          parameters ell s M).molecule.data)

/-- Canonical-chart signed integrability for every exact error
Definition-5.7 representative. -/
def Definition57ExactFErrorEquation532CanonicalSignedIntegrableFamily
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d) : Prop :=
  ∀ M : Definition57ExactFError parameters ell s,
    Definition57Equation532SignedIntegrable penrose
      (definition57ExactFErrorToOneLayerMolecule parameters ell s M)
      tau density
      (MoleculeDataIso.canonicalNormalizedLineLabeling
        (definition57ExactFErrorToOneLayerMolecule
          parameters ell s M).molecule.data)

/-! ## Concrete raw equation-(5.32) terms -/

/-- The signed equation-(5.32) term on an exact regular representative, in
canonical internal line coordinates and with a paper root configuration as
its external parameter. -/
noncomputable def definition57ExactFEquation532CanonicalSignedRawTerm
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (integrableFamily :
      Definition57ExactFEquation532CanonicalSignedIntegrableFamily
        parameters s penrose tau density) :
    Definition57ExactF parameters ell s → PaperConfiguration d s → ℝ :=
  fun M z ↦
    definition57Equation532SignedTerm penrose
      (definition57ExactFToOneLayerMolecule parameters ell s M)
      epsilon tau density
      (MoleculeDataIso.canonicalNormalizedLineLabeling
        (definition57ExactFToOneLayerMolecule
          parameters ell s M).molecule.data)
      (integrableFamily M)
      (remark513PaperConfigurationToMoleculeRoot
        (definition57ExactFToOneLayerMolecule
          parameters ell s M).molecule s
        (definition57ExactFToOneLayerMolecule_rootLabelSet_eq_Icc
          parameters ell s M) z)

/-- The signed equation-(5.32) term on an exact error representative, with
the same canonical internal coordinates and paper root parameter. -/
noncomputable def definition57ExactFErrorEquation532CanonicalSignedRawTerm
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (integrableFamily :
      Definition57ExactFErrorEquation532CanonicalSignedIntegrableFamily
        parameters s penrose tau density) :
    Definition57ExactFError parameters ell s →
      PaperConfiguration d s → ℝ :=
  fun M z ↦
    definition57Equation532SignedTerm penrose
      (definition57ExactFErrorToOneLayerMolecule parameters ell s M)
      epsilon tau density
      (MoleculeDataIso.canonicalNormalizedLineLabeling
        (definition57ExactFErrorToOneLayerMolecule
          parameters ell s M).molecule.data)
      (integrableFamily M)
      (remark513PaperConfigurationToMoleculeRoot
        (definition57ExactFErrorToOneLayerMolecule
          parameters ell s M).molecule s
        (definition57ExactFErrorToOneLayerMolecule_rootLabelSet_eq_Icc
          parameters ell s M) z)

/-! ## Physical invariance of the raw terms -/

/-- Carrier-exact equation (5.15), density covariance, and canonical-chart
integrability make the regular raw equation-(5.32) term physically
invariant for every fixed paper root configuration. -/
theorem
    definition57ExactFEquation532CanonicalSignedRawTerm_physicalInvariant
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (integrableFamily :
      Definition57ExactFEquation532CanonicalSignedIntegrableFamily
        parameters s penrose tau density) :
    Definition57ExactFPointwisePhysicalInvariant
      (definition57ExactFEquation532CanonicalSignedRawTerm
        parameters s penrose epsilon tau density integrableFamily) := by
  intro z source target iso
  let sourceOne :=
    definition57ExactFToOneLayerMolecule parameters ell s source
  let targetOne :=
    definition57ExactFToOneLayerMolecule parameters ell s target
  let oneIso : PhysicalLabeledMoleculeIso
      sourceOne.molecule targetOne.molecule := iso
  let sourceRootLabels :=
    definition57ExactFToOneLayerMolecule_rootLabelSet_eq_Icc
      parameters ell s source
  let targetRootLabels :=
    definition57ExactFToOneLayerMolecule_rootLabelSet_eq_Icc
      parameters ell s target
  have rootNatural := remark513PaperConfigurationToMoleculeRoot_physicalIso
    oneIso s sourceRootLabels targetRootLabels z
  have covariance :=
    definition57Equation532SignedTerm_physicalIso_canonical
      equation515 sourceOne targetOne oneIso epsilon tau density
        densityInvariant (integrableFamily source)
        (remark513PaperConfigurationToMoleculeRoot
          targetOne.molecule s targetRootLabels z)
  rw [rootNatural] at covariance
  simpa only [definition57ExactFEquation532CanonicalSignedRawTerm]
    using covariance.symm

/-- The corresponding physical-invariance theorem for exact error
representatives. -/
theorem
    definition57ExactFErrorEquation532CanonicalSignedRawTerm_physicalInvariant
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (integrableFamily :
      Definition57ExactFErrorEquation532CanonicalSignedIntegrableFamily
        parameters s penrose tau density) :
    Definition57ExactFErrorPointwisePhysicalInvariant
      (definition57ExactFErrorEquation532CanonicalSignedRawTerm
        parameters s penrose epsilon tau density integrableFamily) := by
  intro z source target iso
  let sourceOne :=
    definition57ExactFErrorToOneLayerMolecule parameters ell s source
  let targetOne :=
    definition57ExactFErrorToOneLayerMolecule parameters ell s target
  let oneIso : PhysicalLabeledMoleculeIso
      sourceOne.molecule targetOne.molecule := iso
  let sourceRootLabels :=
    definition57ExactFErrorToOneLayerMolecule_rootLabelSet_eq_Icc
      parameters ell s source
  let targetRootLabels :=
    definition57ExactFErrorToOneLayerMolecule_rootLabelSet_eq_Icc
      parameters ell s target
  have rootNatural := remark513PaperConfigurationToMoleculeRoot_physicalIso
    oneIso s sourceRootLabels targetRootLabels z
  have covariance :=
    definition57Equation532SignedTerm_physicalIso_canonical
      equation515 sourceOne targetOne oneIso epsilon tau density
        densityInvariant (integrableFamily source)
        (remark513PaperConfigurationToMoleculeRoot
          targetOne.molecule s targetRootLabels z)
  rw [rootNatural] at covariance
  simpa only [definition57ExactFErrorEquation532CanonicalSignedRawTerm]
    using covariance.symm

/-! ## Definition-5.11 descent -/

/-- The signed equation-(5.32) class function on regular Definition-5.11
classes, with `PaperConfiguration d s` retained as its external argument. -/
noncomputable def definition511FEquation532CanonicalSignedTerm
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (integrableFamily :
      Definition57ExactFEquation532CanonicalSignedIntegrableFamily
        parameters s penrose tau density) :
    Definition511F parameters ell s → PaperConfiguration d s → ℝ :=
  definition511FRemark513SubtypePointwiseAverage parameters ell s
    (definition57ExactFEquation532CanonicalSignedRawTerm
      parameters s penrose epsilon tau density integrableFamily)
    (definition57ExactFEquation532CanonicalSignedRawTerm_physicalInvariant
      parameters s equation515 epsilon tau density densityInvariant
        integrableFamily)

/-- The signed equation-(5.32) class function on error Definition-5.11
classes. -/
noncomputable def definition511FErrorEquation532CanonicalSignedTerm
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (integrableFamily :
      Definition57ExactFErrorEquation532CanonicalSignedIntegrableFamily
        parameters s penrose tau density) :
    Definition511FError parameters ell s → PaperConfiguration d s → ℝ :=
  definition511FErrorRemark513SubtypePointwiseAverage parameters ell s
    (definition57ExactFErrorEquation532CanonicalSignedRawTerm
      parameters s penrose epsilon tau density integrableFamily)
    (definition57ExactFErrorEquation532CanonicalSignedRawTerm_physicalInvariant
      parameters s equation515 epsilon tau density densityInvariant
        integrableFamily)

/-! ## Exact representative permutation formulas -/

/-- On a regular representative, the descended equation-(5.32) term is the
exact normalized non-root permutation average with the printed factorial
denominator. -/
theorem
    definition511FEquation532CanonicalSignedTerm_class_eq_permutation_sum_div_factorial
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (integrableFamily :
      Definition57ExactFEquation532CanonicalSignedIntegrableFamily
        parameters s penrose tau density)
    (M : Definition57ExactF parameters ell s)
    (z : PaperConfiguration d s) :
    definition511FEquation532CanonicalSignedTerm parameters s equation515
        epsilon tau density densityInvariant integrableFamily
        (definition511FClass parameters ell s M) z =
      (∑ permutation : NonrootLinePermutation
          (definition57ExactFRemark513NormalizedRepresentative
            parameters ell s M).1,
        definition57ExactFEquation532CanonicalSignedRawTerm
          parameters s penrose epsilon tau density integrableFamily
          (definition57ExactFRelabelByNonrootPermutation parameters ell s
            (definition57ExactFRemark513NormalizedRepresentative
              parameters ell s M) permutation)
          z) /
        ((M.1.data.incidence.particleLineNumber - s).factorial : ℝ) := by
  exact
    definition511FRemark513SubtypePointwiseAverage_class_eq_permutation_sum_div_factorial
      parameters ell s
      (definition57ExactFEquation532CanonicalSignedRawTerm
        parameters s penrose epsilon tau density integrableFamily)
      (definition57ExactFEquation532CanonicalSignedRawTerm_physicalInvariant
        parameters s equation515 epsilon tau density densityInvariant
          integrableFamily)
      M z

/-- On an error representative, the descended equation-(5.32) term has the
analogous exact normalized permutation formula. -/
theorem
    definition511FErrorEquation532CanonicalSignedTerm_class_eq_permutation_sum_div_factorial
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (integrableFamily :
      Definition57ExactFErrorEquation532CanonicalSignedIntegrableFamily
        parameters s penrose tau density)
    (M : Definition57ExactFError parameters ell s)
    (z : PaperConfiguration d s) :
    definition511FErrorEquation532CanonicalSignedTerm parameters s equation515
        epsilon tau density densityInvariant integrableFamily
        (definition511FErrorClass parameters ell s M) z =
      (∑ permutation : NonrootLinePermutation
          (definition57ExactFErrorRemark513NormalizedRepresentative
            parameters ell s M).1,
        definition57ExactFErrorEquation532CanonicalSignedRawTerm
          parameters s penrose epsilon tau density integrableFamily
          (definition57ExactFErrorRelabelByNonrootPermutation
            parameters ell s
            (definition57ExactFErrorRemark513NormalizedRepresentative
              parameters ell s M) permutation)
          z) /
        ((M.1.data.incidence.particleLineNumber - s).factorial : ℝ) := by
  exact
    definition511FErrorRemark513SubtypePointwiseAverage_class_eq_permutation_sum_div_factorial
      parameters ell s
      (definition57ExactFErrorEquation532CanonicalSignedRawTerm
        parameters s penrose epsilon tau density integrableFamily)
      (definition57ExactFErrorEquation532CanonicalSignedRawTerm_physicalInvariant
        parameters s equation515 epsilon tau density densityInvariant
          integrableFamily)
      M z

end

end Boltzmann.HardSphere
