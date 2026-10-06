module

public import Boltzmann.HardSphere.Proposition512Equation539PenrosePostL1

/-!
# Equation (5.39) for an arbitrary fixed-carrier linear operator

The scalar post-`L1` identity used in equation (5.39) is independent of the
particular construction of the Penrose operator.  This file isolates the
three linear and measure-theoretic consequences needed after choosing any
linear operator on the exact finite configuration carrier of a fixed
molecule:

* the pointwise root-rescaling identity after applying the operator;
* transfer of non-root integrability from the preceding equation-(5.32)
  input to the post-`L1` density; and
* the corresponding root-rescaled integral identity.

The operator may in particular be a Penrose operator conjugated into a
selected normalized line chart.  No covariance or chart-compatibility
hypothesis is used here.  The chart-correct Proposition-5.12 source spine
uses these statements with the physically normalized charted operator; the
earlier Penrose-family wrappers remain available for the canonical branch.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

noncomputable section

/-! ## Pointwise linear-operator identity -/

/-- The pointwise post-`L1` root-rescaling identity after applying an
arbitrary linear operator on the exact carrier of the fixed molecule.

The scalar, time, and carrier statements are exactly those of the existing
Penrose-family theorem; only the operator argument has been generalized.
-/
theorem
    definition539_rootRescaling_mul_linearOperatorPostL1_eq_associatedFactor_mul_linearOperatorPreviousInput
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (M : Definition57OneLayerMolecule (i.1 + 1))
    (operator : Definition57LinearOperator
      (Boltzmann.Configuration d M.molecule.data.incidence.lineCount))
    (s : ℕ)
    (rootLabels :
      M.molecule.labels.rootLabelSet M.molecule.data.layers =
        Finset.Icc 1 s)
    (configuration : Boltzmann.Configuration d
      M.molecule.data.incidence.lineCount) :
    parameters.epsilon ^ (s * (d - 1)) *
        operator
          (definition539PostL1MoleculeDensity data realBoundary i M)
          configuration =
      associatedIntegralEpsilonFactor d M.molecule.data parameters.epsilon *
        operator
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
  have densityEq : rootFactor • postDensity =
      associatedFactor • previousInput := by
    funext z
    change rootFactor * postDensity z = associatedFactor * previousInput z
    exact
      definition538_rootRescaling_mul_postL1Series_eq_associatedFactor_mul_previousInput
        data boundary analytic compatibility realBoundary i M s rootLabels z
  calc
    parameters.epsilon ^ (s * (d - 1)) *
        operator
          (definition539PostL1MoleculeDensity data realBoundary i M)
          configuration =
      operator (rootFactor • postDensity) configuration := by
        change rootFactor * operator postDensity configuration = _
        rw [map_smul]
        rfl
    _ = operator (associatedFactor • previousInput) configuration := by
      rw [densityEq]
    _ = associatedIntegralEpsilonFactor d M.molecule.data
          parameters.epsilon *
        operator
          (definition57Equation532Input
            (definition533PreviousTruncatedDensity data boundary analytic i)
            M parameters.positiveLayerWidth)
          configuration := by
      change operator (associatedFactor • previousInput) configuration =
        associatedFactor * operator previousInput configuration
      rw [map_smul]
      rfl

/-! ## Integrability transfer -/

/-- For an arbitrary fixed-carrier linear operator, integrability of the
preceding equation-(5.32) input on every root slice implies integrability of
the post-`L1` output on each root slice.

Positivity of the physical epsilon parameter makes the root-rescaling factor
nonzero, so the conclusion is a genuine integrability statement rather than
an appeal to the totalized value of the integral.
-/
theorem definition539_linearOperatorPostL1_nonroot_integrable
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (M : Definition57OneLayerMolecule (i.1 + 1))
    (operator : Definition57LinearOperator
      (Boltzmann.Configuration d M.molecule.data.incidence.lineCount))
    (s : ℕ)
    (rootLabels :
      M.molecule.labels.rootLabelSet M.molecule.data.layers =
        Finset.Icc 1 s)
    (labels : NormalizedLineLabeling M.molecule.data.incidence)
    (previousIntegrable :
      ∀ root : MoleculeRootConfiguration d M.molecule.data,
        Integrable
          (fun nonroot : MoleculeNonrootConfiguration d M.molecule.data ↦
            operator
              (definition57Equation532Input
                (definition533PreviousTruncatedDensity
                  data boundary analytic i)
                M parameters.positiveLayerWidth)
              (assembleMoleculeConfiguration labels (root, nonroot))))
    (root : MoleculeRootConfiguration d M.molecule.data) :
    Integrable
      (fun nonroot : MoleculeNonrootConfiguration d M.molecule.data ↦
        operator
          (definition539PostL1MoleculeDensity data realBoundary i M)
          (assembleMoleculeConfiguration labels (root, nonroot))) := by
  let rootFactor : ℝ := parameters.epsilon ^ (s * (d - 1))
  let postIntegrand :=
    fun nonroot : MoleculeNonrootConfiguration d M.molecule.data ↦
      operator
        (definition539PostL1MoleculeDensity data realBoundary i M)
        (assembleMoleculeConfiguration labels (root, nonroot))
  let previousIntegrand :=
    fun nonroot : MoleculeNonrootConfiguration d M.molecule.data ↦
      operator
        (definition57Equation532Input
          (definition533PreviousTruncatedDensity data boundary analytic i)
          M parameters.positiveLayerWidth)
        (assembleMoleculeConfiguration labels (root, nonroot))
  have precedingIntegrable : Integrable previousIntegrand :=
    previousIntegrable root
  have associatedScaledIntegrable : Integrable
      (associatedIntegralEpsilonFactor d M.molecule.data parameters.epsilon •
        previousIntegrand) :=
    precedingIntegrable.smul
      (associatedIntegralEpsilonFactor d M.molecule.data parameters.epsilon)
  have scaledPostEq : rootFactor • postIntegrand =
      associatedIntegralEpsilonFactor d M.molecule.data parameters.epsilon •
        previousIntegrand := by
    funext nonroot
    change rootFactor * postIntegrand nonroot =
      associatedIntegralEpsilonFactor d M.molecule.data parameters.epsilon *
        previousIntegrand nonroot
    exact
      definition539_rootRescaling_mul_linearOperatorPostL1_eq_associatedFactor_mul_linearOperatorPreviousInput
        data boundary analytic compatibility realBoundary i M operator s
          rootLabels (assembleMoleculeConfiguration labels (root, nonroot))
  have scaledPostIntegrable : Integrable (rootFactor • postIntegrand) := by
    rw [scaledPostEq]
    exact associatedScaledIntegrable
  have rootFactor_ne : rootFactor ≠ 0 := by
    exact pow_ne_zero _ parameters.epsilon_positive.ne'
  exact (integrable_smul_iff rootFactor_ne postIntegrand).mp
    scaledPostIntegrable

/-! ## Integrated identity -/

/-- The integrated equation-(5.39) algebra for an arbitrary linear operator
on the exact molecule carrier.

The right side displays the literal associated-integral factor and the
preceding equation-(5.32) input at `definition53LayerStart`; hence a charted
or ordinary signed-term wrapper can reuse this theorem by definitional
unfolding.  The identity is unconditional: it follows from the pointwise
root-rescaling identity by congruence under the Bochner integral, so no
integrability premise is required (integrability enters only through the
separate nonroot transfer lemma above).
-/
theorem
    definition539_rootRescaling_mul_integral_linearOperatorPostL1_eq_associatedFactor_mul_integral_linearOperatorPreviousInput
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (M : Definition57OneLayerMolecule (i.1 + 1))
    (operator : Definition57LinearOperator
      (Boltzmann.Configuration d M.molecule.data.incidence.lineCount))
    (s : ℕ)
    (rootLabels :
      M.molecule.labels.rootLabelSet M.molecule.data.layers =
        Finset.Icc 1 s)
    (labels : NormalizedLineLabeling M.molecule.data.incidence)
    (root : MoleculeRootConfiguration d M.molecule.data) :
    parameters.epsilon ^ (s * (d - 1)) *
        ∫ nonroot : MoleculeNonrootConfiguration d M.molecule.data,
          operator
            (definition539PostL1MoleculeDensity data realBoundary i M)
            (assembleMoleculeConfiguration labels (root, nonroot)) ∂volume =
      associatedIntegralEpsilonFactor d M.molecule.data parameters.epsilon *
        ∫ nonroot : MoleculeNonrootConfiguration d M.molecule.data,
          operator
            (definition57Equation532Input
              (definition533PreviousTruncatedDensity
                data boundary analytic i)
              M parameters.positiveLayerWidth)
            (assembleMoleculeConfiguration labels (root, nonroot)) ∂volume := by
  rw [← integral_const_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with nonroot
  exact
    definition539_rootRescaling_mul_linearOperatorPostL1_eq_associatedFactor_mul_linearOperatorPreviousInput
      data boundary analytic compatibility realBoundary i M operator s
        rootLabels (assembleMoleculeConfiguration labels (root, nonroot))

end

end Boltzmann.HardSphere
