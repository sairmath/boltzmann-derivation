module

public import Boltzmann.HardSphere.Proposition512Equation538PostL1Series

/-!
# Passing the post-L1 tail series through the Penrose operator

After the complement-flow collapse and all tail reindexings, equation (5.39)
applies the retained Penrose operator to the post-L1 signed tail series.  The
existing scalar theorem identifies the root-rescaled tail series pointwise
with the associated-integral epsilon factor times the preceding correlation
input.  Since the carrier-exact Penrose family is linear, that identity passes
through the operator and through the non-root integral.

This file proves precisely that algebraic step.  It does not prove that the
pre-L1 physical fiber expression has already become the post-L1 series; that
series-level identification remains a separate equation-(5.38) obligation.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

noncomputable section

/-- The genuine post-L1 tail series, regarded as a function on the exact
finite configuration carrier of a fixed molecule. -/
def definition539PostL1MoleculeDensity
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (M : Definition57OneLayerMolecule (i.1 + 1)) :
    Definition57Function
      (Boltzmann.Configuration d M.molecule.data.incidence.lineCount) :=
  fun configuration ↦
    definition538PostL1SignedTailSeries data realBoundary
      (definition48PreviousLayerOfFin i)
      M.molecule.data.incidence.lineCount configuration

/-- Pointwise equation-(5.39) after applying the retained carrier-exact
Penrose operator.  Only linearity is used here. -/
theorem
    definition539_rootRescaling_mul_penrosePostL1_eq_associatedFactor_mul_penrosePreviousInput
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (M : Definition57OneLayerMolecule (i.1 + 1)) (s : ℕ)
    (rootLabels :
      M.molecule.labels.rootLabelSet M.molecule.data.layers =
        Finset.Icc 1 s)
    (configuration : Boltzmann.Configuration d
      M.molecule.data.incidence.lineCount) :
    parameters.epsilon ^ (s * (d - 1)) *
        penrose M
          (definition539PostL1MoleculeDensity data realBoundary i M)
          configuration =
      associatedIntegralEpsilonFactor d M.molecule.data parameters.epsilon *
        penrose M
          (definition57Equation532Input
            (definition533PreviousTruncatedDensity data boundary analytic i)
            M parameters.positiveLayerWidth)
          configuration := by
  let rootFactor : ℝ := parameters.epsilon ^ (s * (d - 1))
  let associatedFactor : ℝ :=
    associatedIntegralEpsilonFactor d M.molecule.data parameters.epsilon
  let postDensity := definition539PostL1MoleculeDensity data realBoundary i M
  let previousInput := definition57Equation532Input
    (definition533PreviousTruncatedDensity data boundary analytic i)
    M parameters.positiveLayerWidth
  have densityEq : rootFactor • postDensity = associatedFactor • previousInput := by
    funext z
    change rootFactor * postDensity z = associatedFactor * previousInput z
    exact
      definition538_rootRescaling_mul_postL1Series_eq_associatedFactor_mul_previousInput
        data boundary analytic compatibility realBoundary i M s rootLabels z
  calc
    parameters.epsilon ^ (s * (d - 1)) *
        penrose M
          (definition539PostL1MoleculeDensity data realBoundary i M)
          configuration =
      penrose M (rootFactor • postDensity) configuration := by
        change rootFactor * penrose M postDensity configuration = _
        rw [map_smul]
        rfl
    _ = penrose M (associatedFactor • previousInput) configuration := by
      rw [densityEq]
    _ = associatedIntegralEpsilonFactor d M.molecule.data
          parameters.epsilon *
        penrose M
          (definition57Equation532Input
            (definition533PreviousTruncatedDensity data boundary analytic i)
            M parameters.positiveLayerWidth)
          configuration := by
      change penrose M (associatedFactor • previousInput) configuration =
        associatedFactor * penrose M previousInput configuration
      rw [map_smul]
      rfl

/-- The post-L1 Penrose integrand is genuinely integrable on every fixed
root slice whenever the equation-(5.32) preceding-input integrand is.  The
proof uses positivity of `epsilon` to divide by the nonzero root-rescaling
factor, rather than relying on the total integral's fallback value. -/
theorem definition539_penrosePostL1_nonroot_integrable
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (M : Definition57OneLayerMolecule (i.1 + 1)) (s : ℕ)
    (rootLabels :
      M.molecule.labels.rootLabelSet M.molecule.data.layers =
        Finset.Icc 1 s)
    (labels : NormalizedLineLabeling M.molecule.data.incidence)
    (integrable : Definition57Equation532SignedIntegrable penrose M
      parameters.positiveLayerWidth
      (definition533PreviousTruncatedDensity data boundary analytic i) labels)
    (root : MoleculeRootConfiguration d M.molecule.data) :
    Integrable
      (fun nonroot : MoleculeNonrootConfiguration d M.molecule.data ↦
        penrose M
          (definition539PostL1MoleculeDensity data realBoundary i M)
          (assembleMoleculeConfiguration labels (root, nonroot))) := by
  let rootFactor : ℝ := parameters.epsilon ^ (s * (d - 1))
  let postIntegrand :=
    fun nonroot : MoleculeNonrootConfiguration d M.molecule.data ↦
      penrose M
        (definition539PostL1MoleculeDensity data realBoundary i M)
        (assembleMoleculeConfiguration labels (root, nonroot))
  let previousIntegrand :=
    fun nonroot : MoleculeNonrootConfiguration d M.molecule.data ↦
      penrose M
        (definition57Equation532Input
          (definition533PreviousTruncatedDensity data boundary analytic i)
          M parameters.positiveLayerWidth)
        (assembleMoleculeConfiguration labels (root, nonroot))
  have previousIntegrable : Integrable previousIntegrand := integrable root
  have associatedScaledIntegrable : Integrable
      (associatedIntegralEpsilonFactor d M.molecule.data parameters.epsilon •
        previousIntegrand) :=
    previousIntegrable.smul
      (associatedIntegralEpsilonFactor d M.molecule.data parameters.epsilon)
  have scaledPostEq : rootFactor • postIntegrand =
      associatedIntegralEpsilonFactor d M.molecule.data parameters.epsilon •
        previousIntegrand := by
    funext nonroot
    change rootFactor * postIntegrand nonroot =
      associatedIntegralEpsilonFactor d M.molecule.data parameters.epsilon *
        previousIntegrand nonroot
    exact
      definition539_rootRescaling_mul_penrosePostL1_eq_associatedFactor_mul_penrosePreviousInput
        data boundary analytic compatibility realBoundary i penrose M s
          rootLabels (assembleMoleculeConfiguration labels (root, nonroot))
  have scaledPostIntegrable : Integrable (rootFactor • postIntegrand) := by
    rw [scaledPostEq]
    exact associatedScaledIntegrable
  have rootFactor_ne : rootFactor ≠ 0 := by
    exact pow_ne_zero _ parameters.epsilon_positive.ne'
  exact (integrable_smul_iff rootFactor_ne postIntegrand).mp
    scaledPostIntegrable

/-- The integrated equation-(5.39) algebra on the exact molecule carrier.
The left side is a genuine integral by the preceding theorem, and the right
side is exactly the signed equation-(5.32) associated integral. -/
theorem
    definition539_rootRescaling_mul_integral_penrosePostL1_eq_equation532SignedTerm
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (M : Definition57OneLayerMolecule (i.1 + 1)) (s : ℕ)
    (rootLabels :
      M.molecule.labels.rootLabelSet M.molecule.data.layers =
        Finset.Icc 1 s)
    (labels : NormalizedLineLabeling M.molecule.data.incidence)
    (integrable : Definition57Equation532SignedIntegrable penrose M
      parameters.positiveLayerWidth
      (definition533PreviousTruncatedDensity data boundary analytic i) labels)
    (root : MoleculeRootConfiguration d M.molecule.data) :
    parameters.epsilon ^ (s * (d - 1)) *
        ∫ nonroot : MoleculeNonrootConfiguration d M.molecule.data,
          penrose M
            (definition539PostL1MoleculeDensity data realBoundary i M)
            (assembleMoleculeConfiguration labels (root, nonroot)) ∂volume =
      definition57Equation532SignedTerm penrose M parameters.epsilon
        parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data boundary analytic i)
        labels integrable root := by
  rw [definition57Equation532SignedTerm_eq]
  rw [← integral_const_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with nonroot
  exact
    definition539_rootRescaling_mul_penrosePostL1_eq_associatedFactor_mul_penrosePreviousInput
      data boundary analytic compatibility realBoundary i penrose M s rootLabels
        (assembleMoleculeConfiguration labels (root, nonroot))

end

end Boltzmann.HardSphere
