module

public import Boltzmann.HardSphere.Proposition512Equation533Parameters
public import Boltzmann.HardSphere.Proposition512Equation535RealCorrelation
public import Boltzmann.HardSphere.Remark513Equation532PaperCoordinates

/-!
# The post-L1 inner-series algebra between equations (5.38) and (5.39)

Only after the complementary truncated flow in the parenthesis of equation
(5.38) has been removed by its `L1` integral invariance and the tail index has
been changed to the number of complementary particles is the remaining
expression the signed factorial tail series from equation (5.35), evaluated
at the preceding layer and at the retained particle count.  This file proves
the exact scalar consequence of that already-reindexed, already-collapsed
series: it is the preceding truncated correlation multiplied by the inverse
grand-canonical rescaling.

The complement-flow collapse, the subset reindexing behind (5.37), the
interchange of sums and integrals, and equation (5.38) itself are not proved
here.  They remain separate prerequisites for identifying an expression
arising before the `L1` step with the series defined below.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory
open scoped BigOperators

noncomputable section

/-! ## The genuine post-L1 tail series -/

/-- The signed factorial tail series remaining after the `L1` step and tail
reindexing in the parenthesis of (5.38).  The boundary is definitionally
unused because it is a proof certificate, but callers must supply it; the
`hasSum` theorem below records that it makes this `tsum` a genuine convergent
real series. -/
def definition538PostL1SignedTailSeries
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (_realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (ell : Definition48LayerIndex parameters.L) (m : ℕ)
    (z : Boltzmann.Configuration d m) : ℝ :=
  ∑' n : ℕ,
    definition48TruncatedSignedCorrelationSummand data ell m z n

/-- The post-`L1` series has its displayed sum rather than Lean's
nonsummable-series fallback value. -/
theorem definition538PostL1SignedTailSeries_hasSum
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (ell : Definition48LayerIndex parameters.L) (m : ℕ)
    (z : Boltzmann.Configuration d m) :
    HasSum
        (fun n : ℕ ↦
          definition48TruncatedSignedCorrelationSummand data ell m z n)
        (definition538PostL1SignedTailSeries
          data realBoundary ell m z) := by
  unfold definition538PostL1SignedTailSeries
  exact (realBoundary.signed_series_summable ell m z).hasSum

/-! ## Inverting the correlation rescaling -/

/-- The integer-power factor printed after the `L1` step is the exact
inverse of the grand-canonical correlation rescaling.  The multiplication
orders in the two exponents are intentionally those used in equations
(5.39) and (5.35), respectively. -/
theorem definition538_inverseEpsilonRescaling_mul_epsilonRescaling
    {d m : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    epsilon ^ (-(((d - 1) * m : ℕ) : ℤ)) *
        epsilon ^ (m * (d - 1)) = 1 := by
  rw [Nat.mul_comm (d - 1) m, ← zpow_natCast,
    ← zpow_add₀ hepsilon.ne']
  simp

/-- At any stored layer, the genuine signed factorial tail series is the
truncated correlation multiplied by `epsilon^(-(d-1)m)`.  The preceding-
layer instance used between (5.38) and (5.39) is stated separately below. -/
theorem definition538_postL1SignedTailSeries_eq_rescaledTruncatedCorrelation
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (ell : Definition48LayerIndex parameters.L) (m : ℕ)
    (z : Boltzmann.Configuration d m) :
    definition538PostL1SignedTailSeries data realBoundary ell m z =
      parameters.epsilon ^ (-(((d - 1) * m : ℕ) : ℤ)) *
        definition48TruncatedCorrelation data boundary analytic ell m z := by
  unfold definition538PostL1SignedTailSeries
  rw [definition48_equation535_realCorrelation data boundary analytic
    compatibility realBoundary ell m z]
  rw [← mul_assoc,
    definition538_inverseEpsilonRescaling_mul_epsilonRescaling
      parameters.epsilon_positive, one_mul]

/-- The preceding result with the factorial coefficient and signed tail
integral displayed literally. -/
theorem definition538_postL1FactorialTailSeries_eq_rescaledTruncatedCorrelation
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (ell : Definition48LayerIndex parameters.L) (m : ℕ)
    (z : Boltzmann.Configuration d m) :
    (∑' n : ℕ, ((n.factorial : ℝ)⁻¹) *
      ∫ zTail : Boltzmann.Configuration d n,
        definition48TruncatedSignedSectorDensity (data.sector (m + n))
          (data.initial (m + n)) ell
          (Statistical.appendConfiguration z zTail) ∂volume) =
      parameters.epsilon ^ (-(((d - 1) * m : ℕ) : ℤ)) *
        definition48TruncatedCorrelation data boundary analytic ell m z := by
  simpa only [definition538PostL1SignedTailSeries,
    definition48TruncatedSignedCorrelationSummand,
    definition48TruncatedSignedCorrelationTailIntegral,
    definition48InverseFactorialReal_eq] using
      definition538_postL1SignedTailSeries_eq_rescaledTruncatedCorrelation
        data boundary analytic compatibility realBoundary ell m z

/-! ## Consecutive-layer forms -/

/-- The post-`L1` series at the layer preceding the positive current layer
represented by `i`.  This is the precise time slice used in (5.39). -/
theorem definition538_postL1SignedTailSeries_eq_previousTruncatedCorrelation
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L) (m : ℕ)
    (z : Boltzmann.Configuration d m) :
    definition538PostL1SignedTailSeries data realBoundary
        (definition48PreviousLayerOfFin i) m z =
      parameters.epsilon ^ (-(((d - 1) * m : ℕ) : ℤ)) *
        definition48TruncatedCorrelation data boundary analytic
          (definition48PreviousLayerOfFin i) m z :=
  definition538_postL1SignedTailSeries_eq_rescaledTruncatedCorrelation
    data boundary analytic compatibility realBoundary
      (definition48PreviousLayerOfFin i) m z

/-- The analogous identity at the positive current layer.  It is included
to keep the consecutive snapshots in the Eq. (5.33) parameter interface
aligned, but it is not used to assert equation (5.38). -/
theorem definition538_postL1SignedTailSeries_eq_currentTruncatedCorrelation
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L) (m : ℕ)
    (z : Boltzmann.Configuration d m) :
    definition538PostL1SignedTailSeries data realBoundary
        (definition48CurrentLayerOfFin i) m z =
      parameters.epsilon ^ (-(((d - 1) * m : ℕ) : ℤ)) *
        definition48TruncatedCorrelation data boundary analytic
          (definition48CurrentLayerOfFin i) m z :=
  definition538_postL1SignedTailSeries_eq_rescaledTruncatedCorrelation
    data boundary analytic compatibility realBoundary
      (definition48CurrentLayerOfFin i) m z

/-! ## Paper-coordinate forms -/

/-- The preceding-layer identity on the literal one-based retained
configuration carrier `[1,m]`. -/
theorem
    definition538_postL1SignedTailSeries_eq_previousTruncatedCorrelation_paperCoordinates
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L) (m : ℕ) (z : PaperConfiguration d m) :
    definition538PostL1SignedTailSeries data realBoundary
        (definition48PreviousLayerOfFin i) m
        (paperConfigurationToConfiguration z) =
      parameters.epsilon ^ (-(((d - 1) * m : ℕ) : ℤ)) *
        definition48TruncatedCorrelation data boundary analytic
          (definition48PreviousLayerOfFin i) m
          (paperConfigurationToConfiguration z) :=
  definition538_postL1SignedTailSeries_eq_previousTruncatedCorrelation
    data boundary analytic compatibility realBoundary i m
      (paperConfigurationToConfiguration z)

/-- The current-layer identity on the literal one-based retained
configuration carrier `[1,m]`. -/
theorem
    definition538_postL1SignedTailSeries_eq_currentTruncatedCorrelation_paperCoordinates
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L) (m : ℕ) (z : PaperConfiguration d m) :
    definition538PostL1SignedTailSeries data realBoundary
        (definition48CurrentLayerOfFin i) m
        (paperConfigurationToConfiguration z) =
      parameters.epsilon ^ (-(((d - 1) * m : ℕ) : ℤ)) *
        definition48TruncatedCorrelation data boundary analytic
          (definition48CurrentLayerOfFin i) m
          (paperConfigurationToConfiguration z) :=
  definition538_postL1SignedTailSeries_eq_currentTruncatedCorrelation
    data boundary analytic compatibility realBoundary i m
      (paperConfigurationToConfiguration z)

/-! ## The exact molecule prefactor used in (5.39) -/

/-- When `m` is exactly the particle-line count of a one-layer molecule and
its root labels are `[1,s]`, multiplying the post-`L1` series by the outer
root rescaling gives precisely the associated-integral epsilon factor.  No
operator or integral identification is asserted by this scalar corollary. -/
theorem
    definition538_rootRescaling_mul_postL1Series_eq_associatedFactor_mul_previousCorrelation
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (M : Definition57OneLayerMolecule (i.1 + 1)) (s : ℕ)
    (rootLabels :
      M.molecule.labels.rootLabelSet M.molecule.data.layers =
        Finset.Icc 1 s)
    (z : Boltzmann.Configuration d
      M.molecule.data.incidence.lineCount) :
    parameters.epsilon ^ (s * (d - 1)) *
        definition538PostL1SignedTailSeries data realBoundary
          (definition48PreviousLayerOfFin i)
          M.molecule.data.incidence.lineCount z =
      associatedIntegralEpsilonFactor d M.molecule.data parameters.epsilon *
        definition48TruncatedCorrelation data boundary analytic
          (definition48PreviousLayerOfFin i)
          M.molecule.data.incidence.lineCount z := by
  rw [definition538_postL1SignedTailSeries_eq_previousTruncatedCorrelation
    data boundary analytic compatibility realBoundary i
      M.molecule.data.incidence.lineCount z]
  have epsilonFactors :=
    definition533_epsilon_prefactors_mul_eq_associatedIntegralEpsilonFactor
      (d := d) parameters.epsilon_positive M.molecule s rootLabels
  rw [M.molecule.data.incidence.particleLineNumber_eq_lineCount]
    at epsilonFactors
  rw [← mul_assoc, epsilonFactors]

/-- The preceding molecule-prefactor identity on the complete one-based
retained configuration carrier. -/
theorem
    definition538_rootRescaling_mul_postL1Series_eq_associatedFactor_paperCoordinates
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (M : Definition57OneLayerMolecule (i.1 + 1)) (s : ℕ)
    (rootLabels :
      M.molecule.labels.rootLabelSet M.molecule.data.layers =
        Finset.Icc 1 s)
    (z : PaperConfiguration d
      M.molecule.data.incidence.lineCount) :
    parameters.epsilon ^ (s * (d - 1)) *
        definition538PostL1SignedTailSeries data realBoundary
          (definition48PreviousLayerOfFin i)
          M.molecule.data.incidence.lineCount
          (paperConfigurationToConfiguration z) =
      associatedIntegralEpsilonFactor d M.molecule.data parameters.epsilon *
        definition48TruncatedCorrelation data boundary analytic
          (definition48PreviousLayerOfFin i)
          M.molecule.data.incidence.lineCount
          (paperConfigurationToConfiguration z) :=
  definition538_rootRescaling_mul_postL1Series_eq_associatedFactor_mul_previousCorrelation
    data boundary analytic compatibility realBoundary i M s rootLabels
      (paperConfigurationToConfiguration z)

/-! ## Exact reuse as the equation-(5.32) input -/

/-- On the complete molecule configuration carrier, the preceding
correlation in the scalar post-`L1` identity is definitionally the input
snapshot used by equation (5.32).  This is only a density-value rewrite; it
does not identify the Penrose operator or either non-root integral. -/
theorem
    definition538_rootRescaling_mul_postL1Series_eq_associatedFactor_mul_previousInput
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (M : Definition57OneLayerMolecule (i.1 + 1)) (s : ℕ)
    (rootLabels :
      M.molecule.labels.rootLabelSet M.molecule.data.layers =
        Finset.Icc 1 s)
    (z : Boltzmann.Configuration d M.molecule.data.incidence.lineCount) :
    parameters.epsilon ^ (s * (d - 1)) *
        definition538PostL1SignedTailSeries data realBoundary
          (definition48PreviousLayerOfFin i)
          M.molecule.data.incidence.lineCount z =
      associatedIntegralEpsilonFactor d M.molecule.data parameters.epsilon *
        definition57Equation532Input
          (definition533PreviousTruncatedDensity data boundary analytic i) M
          parameters.positiveLayerWidth z := by
  rw [definition538_rootRescaling_mul_postL1Series_eq_associatedFactor_mul_previousCorrelation
    data boundary analytic compatibility realBoundary i M s rootLabels z]
  rw [definition57Equation532Input_previousTruncatedDensity
    data boundary analytic i M]

/-- The preceding input rewrite after assembling a literal paper root
configuration and an exact molecule non-root configuration in a supplied
normalized physical chart.  It still asserts no operator, Fubini, or
complement-flow identity. -/
theorem
    definition538_rootRescaling_mul_postL1Series_eq_associatedFactor_mul_previousInput_paperRootNonroot
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (M : Definition57OneLayerMolecule (i.1 + 1)) (s : ℕ)
    (normalized : Remark513NormalizedLabelSet M.molecule)
    (rootLabels :
      M.molecule.labels.rootLabelSet M.molecule.data.layers =
        Finset.Icc 1 s)
    (root : PaperConfiguration d s)
    (nonroot : MoleculeNonrootConfiguration d M.molecule.data) :
    parameters.epsilon ^ (s * (d - 1)) *
        definition538PostL1SignedTailSeries data realBoundary
          (definition48PreviousLayerOfFin i)
          M.molecule.data.incidence.lineCount
          (assembleMoleculeConfiguration
            (remark513PhysicalNormalizedLineLabeling M.molecule normalized)
            (remark513PaperConfigurationToMoleculeRoot
              M.molecule s rootLabels root, nonroot)) =
      associatedIntegralEpsilonFactor d M.molecule.data parameters.epsilon *
        definition57Equation532Input
          (definition533PreviousTruncatedDensity data boundary analytic i) M
          parameters.positiveLayerWidth
          (assembleMoleculeConfiguration
            (remark513PhysicalNormalizedLineLabeling M.molecule normalized)
            (remark513PaperConfigurationToMoleculeRoot
              M.molecule s rootLabels root, nonroot)) :=
  definition538_rootRescaling_mul_postL1Series_eq_associatedFactor_mul_previousInput
    data boundary analytic compatibility realBoundary i M s rootLabels
      (assembleMoleculeConfiguration
        (remark513PhysicalNormalizedLineLabeling M.molecule normalized)
        (remark513PaperConfigurationToMoleculeRoot
          M.molecule s rootLabels root, nonroot))

end

end Boltzmann.HardSphere
