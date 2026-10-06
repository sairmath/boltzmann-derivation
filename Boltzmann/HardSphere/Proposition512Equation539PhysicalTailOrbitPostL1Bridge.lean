module

public import Boltzmann.HardSphere.Proposition512Equation538IntegralTsum
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalTailOrbitCovarianceBoundary
public import Boltzmann.HardSphere.Proposition512Equation539PostL1Orbit
public import Boltzmann.HardSphere.Remark513Equation515ChartConjugation

/-!
# The regular physical tail-orbit bridge to equation (5.39)

The physical equation-(5.38) collapse produces, at each shifted ambient
index, a finite sum over the non-root permutations of the chosen normalized
Definition-5.11 representative.  Equation (5.39), however, assigns a
separate post-`L1` integral to every member of that finite permutation
fiber.  This file connects those two descriptions without replacing the
finite orbit by one representative and without assuming that its values are
constant.

For every non-root configuration, the boundary below retains a genuine
collapsed physical tail family.  Its covariance data identify the value of
each permutation separately with the corresponding unweighted signed tail
integral on a common carrier.  The coefficient `1 / k!` is then inserted by
the exact linearity of the Penrose operator conjugated into the selected
physical chart.  A separate compatibility hypothesis commutes the resulting
pointwise series through that operator, and an integral--`tsum` boundary is
required for every permutation.

Only the regular branch is treated here.  No signed-error, upper-error, or
actual recurrence-error statement is asserted.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory
open scoped BigOperators

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

/-- Finite products of phase-space volume are sigma-finite on every
molecule non-root carrier. -/
private noncomputable instance moleculeNonrootVolume_sigmaFinite
    {d : ℕ} {moleculeData : MoleculeData} :
    SigmaFinite
      (volume : Measure (MoleculeNonrootConfiguration d moleculeData)) := by
  change SigmaFinite (Measure.pi
    (fun _ : NonrootLine moleculeData.layers ↦
      (volume : Measure (Boltzmann.PhasePoint d))))
  exact Measure.pi.sigmaFinite
    (fun _ : NonrootLine moleculeData.layers ↦
      (volume : Measure (Boltzmann.PhasePoint d)))

/-! ## Common carrier and permutationwise tail terms -/

/-- The common non-root configuration carrier of the chosen normalized
representative of one regular Definition-5.11 class.  Root-fixing non-root
relabelings change only labels, so every permutation orbit representative
has definitionally the same underlying molecule data. -/
abbrev Definition539RegularPostL1OrbitNonrootConfiguration
    {d s : ℕ} {parameters : Definition48Parameters}
    (i : Fin parameters.L)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s) :=
  MoleculeNonrootConfiguration d
    (definition511FRemark513ChosenNormalizedRepresentative
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class).1.data

/-- The unweighted `k`-particle signed tail value attached to one member of
the complete non-root permutation orbit.  In particular, this definition
does not contain `1 / k!` or the outer `1 / (|M|_p-s)!` coefficient. -/
noncomputable def definition539RegularPostL1OrbitUnweightedTailValue
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (z : PaperConfiguration d s)
    (permutation : NonrootLinePermutation
      (definition511FRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1)
    (k : ℕ)
    (nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
      (d := d) i definition511Class) : ℝ :=
  let index : Definition511FRemark513OrbitIndex
      (parameters.definition57ParametersAt i) (i.1 + 1) s :=
    ⟨definition511Class, permutation⟩
  let representative := definition539RegularOrbitExactRepresentative index
  let normalized :=
    definition539RegularOrbitExactRepresentative_normalized index
  let molecule := definition57ExactFToOneLayerMolecule
    (parameters.definition57ParametersAt i) (i.1 + 1) s representative
  definition57ChartedPenroseOperator penrose molecule
      (remark513PhysicalNormalizedLineLabeling representative.1 normalized)
    (fun configuration ↦
      definition48TruncatedSignedCorrelationTailIntegral data
        (definition48PreviousLayerOfFin i)
        molecule.molecule.data.incidence.lineCount configuration k)
    (assembleMoleculeConfiguration
      (remark513PhysicalNormalizedLineLabeling representative.1 normalized)
      (remark513PaperConfigurationToMoleculeRoot representative.1 s
        (definition57ExactFToOneLayerMolecule_rootLabelSet_eq_Icc
          (parameters.definition57ParametersAt i) (i.1 + 1) s representative)
        z,
      nonroot))

/-- The factorial-weighted `k`-th tail summand attached to one member of the
complete non-root permutation orbit. -/
noncomputable def definition539RegularPostL1OrbitTailSummand
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (z : PaperConfiguration d s)
    (permutation : NonrootLinePermutation
      (definition511FRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1)
    (k : ℕ)
    (nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
      (d := d) i definition511Class) : ℝ :=
  let index : Definition511FRemark513OrbitIndex
      (parameters.definition57ParametersAt i) (i.1 + 1) s :=
    ⟨definition511Class, permutation⟩
  let representative := definition539RegularOrbitExactRepresentative index
  let normalized :=
    definition539RegularOrbitExactRepresentative_normalized index
  let molecule := definition57ExactFToOneLayerMolecule
    (parameters.definition57ParametersAt i) (i.1 + 1) s representative
  definition57ChartedPenroseOperator penrose molecule
      (remark513PhysicalNormalizedLineLabeling representative.1 normalized)
    (fun configuration ↦
      definition48TruncatedSignedCorrelationSummand data
        (definition48PreviousLayerOfFin i)
        molecule.molecule.data.incidence.lineCount configuration k)
    (assembleMoleculeConfiguration
      (remark513PhysicalNormalizedLineLabeling representative.1 normalized)
      (remark513PaperConfigurationToMoleculeRoot representative.1 s
        (definition57ExactFToOneLayerMolecule_rootLabelSet_eq_Icc
          (parameters.definition57ParametersAt i) (i.1 + 1) s representative)
        z,
      nonroot))

/-- The literal post-`L1` Penrose integrand for one permutation orbit
representative, expressed on the common non-root carrier. -/
noncomputable def definition539RegularPostL1OrbitIntegrand
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (z : PaperConfiguration d s)
    (permutation : NonrootLinePermutation
      (definition511FRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1)
    (nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
      (d := d) i definition511Class) : ℝ :=
  let index : Definition511FRemark513OrbitIndex
      (parameters.definition57ParametersAt i) (i.1 + 1) s :=
    ⟨definition511Class, permutation⟩
  let representative := definition539RegularOrbitExactRepresentative index
  let normalized :=
    definition539RegularOrbitExactRepresentative_normalized index
  let molecule := definition57ExactFToOneLayerMolecule
    (parameters.definition57ParametersAt i) (i.1 + 1) s representative
  definition57ChartedPenroseOperator penrose molecule
      (remark513PhysicalNormalizedLineLabeling representative.1 normalized)
    (definition539PostL1MoleculeDensity data realBoundary i molecule)
    (assembleMoleculeConfiguration
      (remark513PhysicalNormalizedLineLabeling representative.1 normalized)
      (remark513PaperConfigurationToMoleculeRoot representative.1 s
        (definition57ExactFToOneLayerMolecule_rootLabelSet_eq_Icc
          (parameters.definition57ParametersAt i) (i.1 + 1) s representative)
        z,
      nonroot))

/-- Linearity inserts the exact `1 / k!` coefficient into each member of the
permutation fiber. -/
theorem definition539RegularPostL1OrbitTailSummand_eq_inverseFactorial_mul
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (z : PaperConfiguration d s)
    (permutation : NonrootLinePermutation
      (definition511FRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1)
    (k : ℕ)
    (nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
      (d := d) i definition511Class) :
    definition539RegularPostL1OrbitTailSummand data i penrose
        definition511Class z permutation k nonroot =
      definition48InverseFactorialReal k *
        definition539RegularPostL1OrbitUnweightedTailValue data i penrose
          definition511Class z permutation k nonroot := by
  unfold definition539RegularPostL1OrbitTailSummand
  unfold definition539RegularPostL1OrbitUnweightedTailValue
  simp only [definition48TruncatedSignedCorrelationSummand]
  let index : Definition511FRemark513OrbitIndex
      (parameters.definition57ParametersAt i) (i.1 + 1) s :=
    ⟨definition511Class, permutation⟩
  let representative := definition539RegularOrbitExactRepresentative index
  let normalized :=
    definition539RegularOrbitExactRepresentative_normalized index
  let molecule := definition57ExactFToOneLayerMolecule
    (parameters.definition57ParametersAt i) (i.1 + 1) s representative
  let labels := remark513PhysicalNormalizedLineLabeling
    representative.1 normalized
  let tail : Boltzmann.Configuration d
      molecule.molecule.data.incidence.lineCount → ℝ :=
    fun configuration ↦
      definition48TruncatedSignedCorrelationTailIntegral data
        (definition48PreviousLayerOfFin i)
        molecule.molecule.data.incidence.lineCount configuration k
  change
    definition57ChartedPenroseOperator penrose molecule labels
        (definition48InverseFactorialReal k • tail) _ =
      definition48InverseFactorialReal k *
        definition57ChartedPenroseOperator penrose molecule labels tail _
  rw [map_smul]
  rfl

/-! ## Exact bridge boundary -/

/-- The exact pointwise compatibility needed to pass the factorial tail
series through one permutation representative's Penrose operator. -/
def Definition539RegularPostL1OrbitPenroseTsumCompatibility
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (z : PaperConfiguration d s) : Prop :=
  ∀ (permutation : NonrootLinePermutation
      (definition511FRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1)
    (nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
      (d := d) i definition511Class),
    (∑' k,
      definition539RegularPostL1OrbitTailSummand data i penrose
        definition511Class z permutation k nonroot) =
      definition539RegularPostL1OrbitIntegrand data realBoundary i penrose
        definition511Class z permutation nonroot

/-- All non-algebraic data required to connect the physical collapsed tail
to the separate equation-(5.39) terms in one finite permutation fiber.

The collapsed-tail provenance and covariance data are supplied for every
point of the common non-root carrier.  The analytic integral--`tsum`
boundary is deliberately permutationwise: a boundary for a class aggregate
cannot justify the separate orbit integrals. -/
structure Definition539PhysicalRegularTailOrbitPostL1BridgeBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (z : PaperConfiguration d s) where
  /-- Literal retained configurations over every tail subset and residual
  placement, chosen separately at each non-root point. -/
  configurations :
    Definition539RegularPostL1OrbitNonrootConfiguration
        (d := d) i definition511Class →
      Definition538PhysicalRegularRetainedConfigurationFamily
        (d := d) i definition511Class
  /-- The chosen physical collapsed tail is genuine at every non-root
  point. -/
  collapsed_boundary : ∀ nonroot,
    Definition538PhysicalRegularCollapsedTailBoundary data i penrose
      definition511Class (configurations nonroot)
  /-- Exact finite-orbit covariance at every `k` and non-root point. -/
  covariance : ∀ nonroot k,
    Definition538PhysicalRegularTailOrbitCovarianceBoundaryData data i
      penrose definition511Class (configurations nonroot) k
  /-- Each covariance orbit value is the corresponding unweighted tail
  value, with no constancy assumption across permutations. -/
  orbitValue_eq_unweightedTailValue : ∀ nonroot k permutation,
    (covariance nonroot k).orbitValue permutation =
      definition539RegularPostL1OrbitUnweightedTailValue data i penrose
        definition511Class z permutation k nonroot
  /-- The factorial tail series is the post-`L1` Penrose integrand,
  permutation by permutation. -/
  penrose_tsum : Definition539RegularPostL1OrbitPenroseTsumCompatibility
    data realBoundary i penrose definition511Class z
  /-- Every separate permutation series can be interchanged with its
  non-root integral. -/
  integralTsumBoundary : ∀ permutation,
    Definition538IntegralTsumBoundary volume
      (fun k nonroot ↦
        definition539RegularPostL1OrbitTailSummand data i penrose
          definition511Class z permutation k nonroot)

namespace Definition539PhysicalRegularTailOrbitPostL1BridgeBoundary

variable {d s : ℕ} {parameters : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters}
  {realBoundary : Definition48Equation535RealCorrelationBoundary data}
  {i : Fin parameters.L}
  {penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1)}
  {definition511Class : Definition511F
    (parameters.definition57ParametersAt i) (i.1 + 1) s}
  {z : PaperConfiguration d s}

/-! ## Fixed-k decomposition -/

/-- At one shifted ambient index and one non-root point, the physical
collapsed term is exactly the finite sum of the separately
factorial-weighted permutation terms. -/
theorem fixedAmbient_eq_tailSummand_sum
    (bridge : Definition539PhysicalRegularTailOrbitPostL1BridgeBoundary data
      realBoundary i penrose definition511Class z)
    (k : ℕ)
    (nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
      (d := d) i definition511Class) :
    definition538PhysicalRegularCollapsedFixedAmbientTerm data i penrose
        definition511Class (bridge.configurations nonroot)
        (definition537Definition511FParticleCount definition511Class - s + k) =
      ∑ permutation,
        definition48InverseFactorialReal
            (definition537Definition511FParticleCount definition511Class - s) *
          definition539RegularPostL1OrbitTailSummand data i
            penrose definition511Class z permutation k nonroot := by
  rw [(bridge.covariance nonroot k).fixedAmbient_eq_permutationAverage]
  apply Finset.sum_congr rfl
  intro permutation _
  rw [bridge.orbitValue_eq_unweightedTailValue nonroot k permutation]
  rw [definition539RegularPostL1OrbitTailSummand_eq_inverseFactorial_mul]

/-! ## One permutation endpoint -/

/-- The intrinsic particle count of a Definition-5.11 class is the particle
count of the representative selected by `Quotient.out`. -/
private theorem particleCount_eq_quotientOutParticleCount :
    definition537Definition511FParticleCount definition511Class =
      (Quotient.out definition511Class).1.data.incidence.particleLineNumber := by
  rw [← definition537Definition511FParticleCount_mk
    (Quotient.out definition511Class)]
  exact congrArg definition537Definition511FParticleCount
    (Quotient.out_eq definition511Class).symm

/-- For one fixed non-root permutation, the exact `1 / k!` tail series and
its permutationwise integral--`tsum` boundary give precisely the
corresponding equation-(5.39) orbit term.  The outer coefficient remains
`1 / (|M|_p-s)!`, in the same order as in the paper. -/
theorem permutation_endpoint
    (bridge : Definition539PhysicalRegularTailOrbitPostL1BridgeBoundary data
      realBoundary i penrose definition511Class z)
    (permutation : NonrootLinePermutation
      (definition511FRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1) :
    definition48InverseFactorialReal
          (definition537Definition511FParticleCount definition511Class - s) *
        (parameters.epsilon ^ (s * (d - 1)) *
          ∑' k,
            ∫ nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
                (d := d) i definition511Class,
              definition539RegularPostL1OrbitTailSummand data i penrose
                definition511Class z permutation k nonroot ∂volume) =
      definition539RegularPostL1OrbitTerm data realBoundary i penrose z
        ⟨definition511Class, permutation⟩ := by
  rw [← (bridge.integralTsumBoundary permutation).integral_tsum_eq_tsum_integral]
  have integrand_ae :
      (fun nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
          (d := d) i definition511Class ↦
        ∑' k,
          definition539RegularPostL1OrbitTailSummand data i penrose
            definition511Class z permutation k nonroot) =ᵐ[volume]
        definition539RegularPostL1OrbitIntegrand data realBoundary i penrose
          definition511Class z permutation := by
    filter_upwards with nonroot
    exact bridge.penrose_tsum permutation nonroot
  rw [integral_congr_ae integrand_ae]
  unfold definition539RegularPostL1OrbitTerm
  unfold definition539RegularPostL1OrbitIntegrand
  rw [particleCount_eq_quotientOutParticleCount]
  rfl

/-! ## Recombining the complete finite permutation fiber -/

/-- Each shifted physical fixed-ambient term is integrable on the common
non-root carrier.  This is derived from the separate permutationwise
integrability hypotheses and the exact fixed-`k` decomposition. -/
theorem shiftedFixedAmbient_integrable
    (bridge : Definition539PhysicalRegularTailOrbitPostL1BridgeBoundary data
      realBoundary i penrose definition511Class z)
    (k : ℕ) :
    Integrable
      (fun nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
          (d := d) i definition511Class ↦
        definition538PhysicalRegularCollapsedFixedAmbientTerm data i penrose
          definition511Class (bridge.configurations nonroot)
          (definition537Definition511FParticleCount definition511Class - s + k))
      volume := by
  have orbitSum_integrable :
      Integrable
        (fun nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
            (d := d) i definition511Class ↦
          ∑ permutation,
            definition48InverseFactorialReal
                (definition537Definition511FParticleCount
                  definition511Class - s) *
              definition539RegularPostL1OrbitTailSummand data i penrose
                definition511Class z permutation k nonroot)
        volume := by
    exact integrable_finsetSum Finset.univ fun permutation _ ↦
      ((bridge.integralTsumBoundary permutation).term_integrable k).const_mul _
  exact orbitSum_integrable.congr <|
    Filter.Eventually.of_forall fun nonroot ↦
      (bridge.fixedAmbient_eq_tailSummand_sum k nonroot).symm

/-- Integration of one shifted physical term preserves the complete finite
permutation fiber. -/
theorem integral_shiftedFixedAmbient_eq_tailSummand_sum
    (bridge : Definition539PhysicalRegularTailOrbitPostL1BridgeBoundary data
      realBoundary i penrose definition511Class z)
    (k : ℕ) :
    (∫ nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
        (d := d) i definition511Class,
      definition538PhysicalRegularCollapsedFixedAmbientTerm data i penrose
        definition511Class (bridge.configurations nonroot)
        (definition537Definition511FParticleCount definition511Class - s + k)
      ∂volume) =
      ∑ permutation,
        definition48InverseFactorialReal
            (definition537Definition511FParticleCount definition511Class - s) *
          ∫ nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
              (d := d) i definition511Class,
            definition539RegularPostL1OrbitTailSummand data i penrose
              definition511Class z permutation k nonroot ∂volume := by
  calc
    _ = ∫ nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
          (d := d) i definition511Class,
        ∑ permutation,
          definition48InverseFactorialReal
              (definition537Definition511FParticleCount
                definition511Class - s) *
            definition539RegularPostL1OrbitTailSummand data i penrose
              definition511Class z permutation k nonroot ∂volume := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun nonroot ↦
        bridge.fixedAmbient_eq_tailSummand_sum k nonroot
    _ = ∑ permutation,
          ∫ nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
              (d := d) i definition511Class,
            definition48InverseFactorialReal
                (definition537Definition511FParticleCount
                  definition511Class - s) *
              definition539RegularPostL1OrbitTailSummand data i penrose
                definition511Class z permutation k nonroot ∂volume := by
      exact integral_finsetSum Finset.univ fun permutation _ ↦
        ((bridge.integralTsumBoundary permutation).term_integrable k).const_mul _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro permutation _
      exact integral_const_mul _ _

/-- The series of integrated shifted physical terms is exactly the finite
sum of the separate equation-(5.39) orbit terms.  This theorem sums the
already integrated fixed-`k` identities; it does not silently interchange
the source physical series with its non-root integral. -/
theorem classwise_tsumIntegral_endpoint
    (bridge : Definition539PhysicalRegularTailOrbitPostL1BridgeBoundary data
      realBoundary i penrose definition511Class z) :
    parameters.epsilon ^ (s * (d - 1)) *
        ∑' k,
          ∫ nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
              (d := d) i definition511Class,
            definition538PhysicalRegularCollapsedFixedAmbientTerm data i
              penrose definition511Class (bridge.configurations nonroot)
              (definition537Definition511FParticleCount definition511Class -
                s + k) ∂volume =
      ∑ permutation,
        definition539RegularPostL1OrbitTerm data realBoundary i penrose z
          ⟨definition511Class, permutation⟩ := by
  let qFactor := definition48InverseFactorialReal
    (definition537Definition511FParticleCount definition511Class - s)
  let rootFactor := parameters.epsilon ^ (s * (d - 1))
  let tailIntegral := fun
      (permutation : NonrootLinePermutation
        (definition511FRemark513ChosenNormalizedRepresentative
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          definition511Class).1)
      (k : ℕ) ↦
    ∫ nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
        (d := d) i definition511Class,
      definition539RegularPostL1OrbitTailSummand data i penrose
        definition511Class z permutation k nonroot ∂volume
  have tailIntegral_summable : ∀ permutation, Summable (tailIntegral permutation) :=
    fun permutation ↦
      (bridge.integralTsumBoundary permutation).summable_integral
  have weightedTailIntegral_summable : ∀ permutation,
      Summable (fun k ↦ qFactor * tailIntegral permutation k) :=
    fun permutation ↦ (tailIntegral_summable permutation).mul_left qFactor
  calc
    parameters.epsilon ^ (s * (d - 1)) *
          ∑' k,
            ∫ nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
                (d := d) i definition511Class,
              definition538PhysicalRegularCollapsedFixedAmbientTerm data i
                penrose definition511Class (bridge.configurations nonroot)
                (definition537Definition511FParticleCount
                    definition511Class - s + k) ∂volume =
        rootFactor *
          ∑' k, ∑ permutation, qFactor * tailIntegral permutation k := by
      dsimp only [rootFactor, qFactor, tailIntegral]
      congr 1
      apply tsum_congr
      intro k
      exact bridge.integral_shiftedFixedAmbient_eq_tailSummand_sum k
    _ = rootFactor *
          ∑ permutation, ∑' k, qFactor * tailIntegral permutation k := by
      rw [Summable.tsum_finsetSum
        (s := Finset.univ)
        (fun permutation _ ↦ weightedTailIntegral_summable permutation)]
    _ = ∑ permutation,
          qFactor * (rootFactor * ∑' k, tailIntegral permutation k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro permutation _
      rw [(tailIntegral_summable permutation).tsum_mul_left qFactor]
      ring
    _ = ∑ permutation,
          definition539RegularPostL1OrbitTerm data realBoundary i penrose z
            ⟨definition511Class, permutation⟩ := by
      apply Finset.sum_congr rfl
      intro permutation _
      dsimp only [qFactor, rootFactor, tailIntegral]
      exact bridge.permutation_endpoint permutation

/-- Fully integrated classwise endpoint.  Unlike the permutationwise target
boundaries, the displayed source boundary concerns the physical fixed-
ambient aggregate itself and is therefore exposed as a distinct premise. -/
theorem classwise_integrated_endpoint
    (bridge : Definition539PhysicalRegularTailOrbitPostL1BridgeBoundary data
      realBoundary i penrose definition511Class z)
    (sourceIntegralTsumBoundary :
      Definition538IntegralTsumBoundary volume
        (fun k
          (nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
            (d := d) i definition511Class) ↦
          definition538PhysicalRegularCollapsedFixedAmbientTerm data i penrose
            definition511Class (bridge.configurations nonroot)
            (definition537Definition511FParticleCount definition511Class -
              s + k))) :
    parameters.epsilon ^ (s * (d - 1)) *
        ∫ nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
            (d := d) i definition511Class,
          ∑' k,
            definition538PhysicalRegularCollapsedFixedAmbientTerm data i
              penrose definition511Class (bridge.configurations nonroot)
              (definition537Definition511FParticleCount definition511Class -
                s + k) ∂volume =
      ∑ permutation,
        definition539RegularPostL1OrbitTerm data realBoundary i penrose z
          ⟨definition511Class, permutation⟩ := by
  rw [sourceIntegralTsumBoundary.integral_tsum_eq_tsum_integral]
  exact bridge.classwise_tsumIntegral_endpoint

/-- The same classwise endpoint with the original, unshifted physical
fixed-ambient series displayed.  The per-point collapsed-tail provenance is
used here to perform the exact lower-bound shift before the analytic
integral--`tsum` interchange. -/
theorem classwise_fullCollapsedIntegrated_endpoint
    (bridge : Definition539PhysicalRegularTailOrbitPostL1BridgeBoundary data
      realBoundary i penrose definition511Class z)
    (shiftedSourceIntegralTsumBoundary :
      Definition538IntegralTsumBoundary volume
        (fun k
          (nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
            (d := d) i definition511Class) ↦
          definition538PhysicalRegularCollapsedFixedAmbientTerm data i penrose
            definition511Class (bridge.configurations nonroot)
            (definition537Definition511FParticleCount definition511Class -
              s + k))) :
    parameters.epsilon ^ (s * (d - 1)) *
        ∫ nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
            (d := d) i definition511Class,
          ∑' n,
            definition538PhysicalRegularCollapsedFixedAmbientTerm data i
              penrose definition511Class (bridge.configurations nonroot) n
          ∂volume =
      ∑ permutation,
        definition539RegularPostL1OrbitTerm data realBoundary i penrose z
          ⟨definition511Class, permutation⟩ := by
  calc
    _ = parameters.epsilon ^ (s * (d - 1)) *
          ∫ nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
              (d := d) i definition511Class,
            ∑' k,
              definition538PhysicalRegularCollapsedFixedAmbientTerm data i
                penrose definition511Class (bridge.configurations nonroot)
                (definition537Definition511FParticleCount
                    definition511Class - s + k) ∂volume := by
      congr 1
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun nonroot ↦
        (bridge.collapsed_boundary nonroot).tsum_fixedAmbient_eq_shifted
    _ = _ :=
      bridge.classwise_integrated_endpoint shiftedSourceIntegralTsumBoundary

end Definition539PhysicalRegularTailOrbitPostL1BridgeBoundary

end

end Boltzmann.HardSphere
