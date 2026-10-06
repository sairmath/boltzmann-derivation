module

public import Boltzmann.HardSphere.Proposition512Equation537Definition511TailResidualNormalization
public import Boltzmann.HardSphere.Proposition512Equation537PhysicalPaperRootRealizedSourceTailReindexing

/-!
# Realized placement orbits in equation (5.37)

The exact paper-root source support leaves a source-dependent subtype of the
regular residual-placement fiber.  A broad fixed-carrier permutation need not
remain in that subtype.  This module therefore first reindexes the realized
fiber by the honest restricted permutation carrier, containing only
permutations whose images are realized.

The full factorial orbit is exposed only behind an explicit boundary saying
that every fixed-carrier permutation stays realized and that the restricted
map is faithful.  Remark 5.13 warns that the Penrose term need not be constant
on this orbit, so the endpoint retains the complete permutation sum and its
inverse-factorial normalization.

No tail-subset covariance, analytic factorization, full complementary flow,
equation-(5.6) identity, or coverage theorem is used.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

/-! ## The restricted realized permutation carrier -/

/-- The canonical raw anchor underlying one realized paper-root placement. -/
noncomputable def
    definition537PhysicalPaperRootRealizedRegularPlacementAnchor
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {n : ℕ} {s_le_ambient : s ≤ s + n}
    {source : Definition536Equation517PhysicalAmbientSourceData
      data i family (s + n) s_le_ambient}
    {definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    {subset : Definition537PhysicalRegularAdmissibleTailSubset
      n definition511Class}
    (placement :
      Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
        source subset) :
    Definition537PhysicalRegularTailPlacementAnchor
      definition511Class subset :=
  Definition537PhysicalRegularTailPlacementAnchor.ofFiber placement.1

/-- The no-coverage carrier of precisely those fixed-carrier permutations
whose broad residual placements belong to the source-dependent realized
range. -/
abbrev Definition537PhysicalPaperRootRealizedRegularSupportedPermutation
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {n : ℕ} {s_le_ambient : s ≤ s + n}
    (source : Definition536Equation517PhysicalAmbientSourceData
      data i family (s + n) s_le_ambient)
    {definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    {subset : Definition537PhysicalRegularAdmissibleTailSubset
      n definition511Class}
    (placement :
      Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
        source subset) :=
  {permutation : NonrootLinePermutation
      (definition537PhysicalPaperRootRealizedRegularPlacementAnchor
        placement).representative.1 //
    (definition537PhysicalPaperRootRealizedRegularPlacementAnchor placement
      |>.permutationToFiber permutation).1.1 ∈
      Set.range
        (definition510Equation517PhysicalPaperRootRealizedRegularPairToRetained
          (N := s + n) (ell := i.1 + 1) (s := s)
          (parameters := parameters.definition57ParametersAt i)
          (s_le_N := s_le_ambient) source.core.two_le_Lambda)}

/-- A supported permutation maps tautologically to a realized placement. -/
noncomputable def
    definition537PhysicalPaperRootSupportedPermutationToRealizedPlacement
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {n : ℕ} {s_le_ambient : s ≤ s + n}
    {source : Definition536Equation517PhysicalAmbientSourceData
      data i family (s + n) s_le_ambient}
    {definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    {subset : Definition537PhysicalRegularAdmissibleTailSubset
      n definition511Class}
    {placement :
      Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
        source subset}
    (permutation :
      Definition537PhysicalPaperRootRealizedRegularSupportedPermutation
        source placement) :
    Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
      source subset :=
  ⟨(definition537PhysicalPaperRootRealizedRegularPlacementAnchor placement
      |>.permutationToFiber permutation.1),
    permutation.2⟩

private theorem
    supportedPermutationToRealizedPlacement_surjective
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {n : ℕ} {s_le_ambient : s ≤ s + n}
    {source : Definition536Equation517PhysicalAmbientSourceData
      data i family (s + n) s_le_ambient}
    {definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    {subset : Definition537PhysicalRegularAdmissibleTailSubset
      n definition511Class}
    (placement :
      Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
        source subset) :
    Function.Surjective
      (definition537PhysicalPaperRootSupportedPermutationToRealizedPlacement
        (source := source) (placement := placement)) := by
  intro target
  obtain ⟨permutation, permutation_eq⟩ :=
    (definition537PhysicalPaperRootRealizedRegularPlacementAnchor placement
      |>.permutationToFiber_surjective target.1)
  have supported :
      (definition537PhysicalPaperRootRealizedRegularPlacementAnchor placement
        |>.permutationToFiber permutation).1.1 ∈
        Set.range
          (definition510Equation517PhysicalPaperRootRealizedRegularPairToRetained
            (N := s + n) (ell := i.1 + 1) (s := s)
            (parameters := parameters.definition57ParametersAt i)
            (s_le_N := s_le_ambient) source.core.two_le_Lambda) := by
    rw [permutation_eq]
    exact target.2
  refine ⟨⟨permutation, supported⟩, ?_⟩
  exact Subtype.ext permutation_eq

/-- The minimal rigidity premise on the supported permutation subtype.  It
says nothing about unsupported permutations. -/
def Definition537PhysicalPaperRootRealizedRegularSupportedFaithful
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {n : ℕ} {s_le_ambient : s ≤ s + n}
    {source : Definition536Equation517PhysicalAmbientSourceData
      data i family (s + n) s_le_ambient}
    {definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    {subset : Definition537PhysicalRegularAdmissibleTailSubset
      n definition511Class}
    (placement :
      Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
        source subset) : Prop :=
  Function.Injective
    (definition537PhysicalPaperRootSupportedPermutationToRealizedPlacement
      (source := source) (placement := placement))

/-- Broad anchor faithfulness is a sufficient, but not necessary, source of
supported faithfulness. -/
theorem definition537PhysicalPaperRoot_supportedFaithful_of_anchorFaithful
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {n : ℕ} {s_le_ambient : s ≤ s + n}
    {source : Definition536Equation517PhysicalAmbientSourceData
      data i family (s + n) s_le_ambient}
    {definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    {subset : Definition537PhysicalRegularAdmissibleTailSubset
      n definition511Class}
    (placement :
      Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
        source subset)
    (faithful :
      (definition537PhysicalPaperRootRealizedRegularPlacementAnchor
        placement).Faithful) :
    Definition537PhysicalPaperRootRealizedRegularSupportedFaithful
      placement := by
  intro first second equal
  apply Subtype.ext
  apply faithful
  exact congrArg Subtype.val equal

private noncomputable def supportedPermutationEquivRealizedPlacement
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {n : ℕ} {s_le_ambient : s ≤ s + n}
    {source : Definition536Equation517PhysicalAmbientSourceData
      data i family (s + n) s_le_ambient}
    {definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    {subset : Definition537PhysicalRegularAdmissibleTailSubset
      n definition511Class}
    (placement :
      Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
        source subset)
    (faithful :
      Definition537PhysicalPaperRootRealizedRegularSupportedFaithful
        placement) :
    Definition537PhysicalPaperRootRealizedRegularSupportedPermutation
        source placement ≃
      Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
        source subset :=
  Equiv.ofBijective
    (definition537PhysicalPaperRootSupportedPermutationToRealizedPlacement
      (source := source) (placement := placement))
    ⟨faithful, supportedPermutationToRealizedPlacement_surjective placement⟩

/-- Exact realized-placement reindexing by the restricted permutation
carrier, with no all-orbit support premise. -/
theorem definition537_tsum_paperRootRealizedPlacement_eq_supportedPermutations
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {n : ℕ} {s_le_ambient : s ≤ s + n}
    {source : Definition536Equation517PhysicalAmbientSourceData
      data i family (s + n) s_le_ambient}
    {definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    {subset : Definition537PhysicalRegularAdmissibleTailSubset
      n definition511Class}
    (placement :
      Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
        source subset)
    (faithful :
      Definition537PhysicalPaperRootRealizedRegularSupportedFaithful
        placement)
    (term :
      Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
        source subset → ℝ) :
    (∑' realizedPlacement, term realizedPlacement) =
      ∑' supportedPermutation :
          Definition537PhysicalPaperRootRealizedRegularSupportedPermutation
            source placement,
        term
          (definition537PhysicalPaperRootSupportedPermutationToRealizedPlacement
            supportedPermutation) := by
  let equivalence :=
    supportedPermutationEquivRealizedPlacement placement faithful
  exact (equivalence.tsum_eq term).symm

/-! ## The explicitly supported full permutation orbit -/

/-- The exact support closure and rigidity data needed to upgrade the
restricted carrier to the complete fixed-carrier permutation orbit.

`orbit_stays_realized` is deliberately a range-membership field.  It is not
inferred from physical label support, quotient equivalence, or broad pair
coverage. -/
structure Definition537PhysicalPaperRootRealizedRegularPlacementOrbitBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {n : ℕ} {s_le_ambient : s ≤ s + n}
    (source : Definition536Equation517PhysicalAmbientSourceData
      data i family (s + n) s_le_ambient)
    {definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    {subset : Definition537PhysicalRegularAdmissibleTailSubset
      n definition511Class}
    (placement :
      Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
        source subset) : Prop where
  orbit_stays_realized :
    let anchor :=
      definition537PhysicalPaperRootRealizedRegularPlacementAnchor placement
    ∀ permutation : NonrootLinePermutation anchor.representative.1,
      (anchor.permutationToFiber permutation).1.1 ∈
        Set.range
          (definition510Equation517PhysicalPaperRootRealizedRegularPairToRetained
            (N := s + n) (ell := i.1 + 1) (s := s)
            (parameters := parameters.definition57ParametersAt i)
            (s_le_N := s_le_ambient) source.core.two_le_Lambda)
  supported_faithful :
    Definition537PhysicalPaperRootRealizedRegularSupportedFaithful placement

namespace Definition537PhysicalPaperRootRealizedRegularPlacementOrbitBoundary

variable {d s : ℕ} {parameters : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters}
  {i : Fin parameters.L}
  {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
  {n : ℕ} {s_le_ambient : s ≤ s + n}
  {source : Definition536Equation517PhysicalAmbientSourceData
    data i family (s + n) s_le_ambient}
  {definition511Class : Definition511F
    (parameters.definition57ParametersAt i) (i.1 + 1) s}
  {subset : Definition537PhysicalRegularAdmissibleTailSubset
    n definition511Class}
  {placement :
    Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
      source subset}

/-- Lift the broad permutation map through the explicit proof that this
particular orbit stays in the realized range. -/
noncomputable def permutationToRealizedPlacement
    (boundary :
      Definition537PhysicalPaperRootRealizedRegularPlacementOrbitBoundary
        source placement)
    (permutation : NonrootLinePermutation
      (definition537PhysicalPaperRootRealizedRegularPlacementAnchor
        placement).representative.1) :
    Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
      source subset :=
  ⟨(definition537PhysicalPaperRootRealizedRegularPlacementAnchor placement
      |>.permutationToFiber permutation),
    boundary.orbit_stays_realized permutation⟩

@[simp]
theorem permutationToRealizedPlacement_one
    (boundary :
      Definition537PhysicalPaperRootRealizedRegularPlacementOrbitBoundary
        source placement) :
    boundary.permutationToRealizedPlacement
        (1 : NonrootLinePermutation
          (definition537PhysicalPaperRootRealizedRegularPlacementAnchor
            placement).representative.1) =
      placement := by
  apply Subtype.ext
  change
    (definition537PhysicalPaperRootRealizedRegularPlacementAnchor placement
      |>.permutationToFiber 1) = placement.1
  rw [Definition537PhysicalRegularTailPlacementAnchor.permutationToFiber_one]
  exact Definition537PhysicalRegularTailPlacementAnchor.baseFiber_ofFiber
    placement.1

private theorem permutationToRealizedPlacement_surjective
    (boundary :
      Definition537PhysicalPaperRootRealizedRegularPlacementOrbitBoundary
        source placement) :
    Function.Surjective boundary.permutationToRealizedPlacement := by
  intro target
  obtain ⟨permutation, permutation_eq⟩ :=
    (definition537PhysicalPaperRootRealizedRegularPlacementAnchor placement
      |>.permutationToFiber_surjective target.1)
  refine ⟨permutation, ?_⟩
  exact Subtype.ext permutation_eq

private noncomputable def permutationEquiv
    (boundary :
      Definition537PhysicalPaperRootRealizedRegularPlacementOrbitBoundary
        source placement) :
    NonrootLinePermutation
        (definition537PhysicalPaperRootRealizedRegularPlacementAnchor
          placement).representative.1 ≃
      Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
        source subset :=
  Equiv.ofBijective boundary.permutationToRealizedPlacement
    ⟨by
      intro first second equal
      let firstSupported :
          Definition537PhysicalPaperRootRealizedRegularSupportedPermutation
            source placement :=
        ⟨first, boundary.orbit_stays_realized first⟩
      let secondSupported :
          Definition537PhysicalPaperRootRealizedRegularSupportedPermutation
            source placement :=
        ⟨second, boundary.orbit_stays_realized second⟩
      have supportedEqual :
          definition537PhysicalPaperRootSupportedPermutationToRealizedPlacement
              firstSupported =
            definition537PhysicalPaperRootSupportedPermutationToRealizedPlacement
              secondSupported := by
        exact equal
      exact congrArg Subtype.val
        (boundary.supported_faithful supportedEqual),
    boundary.permutationToRealizedPlacement_surjective⟩

/-- The finite full-orbit numerator, without any term-constancy assumption. -/
def permutationSum
    (boundary :
      Definition537PhysicalPaperRootRealizedRegularPlacementOrbitBoundary
        source placement)
    (term :
      Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
        source subset → ℝ) : ℝ :=
  ∑ permutation : NonrootLinePermutation
      (definition537PhysicalPaperRootRealizedRegularPlacementAnchor
        placement).representative.1,
    term (boundary.permutationToRealizedPlacement permutation)

/-- Reindex the genuine realized-placement sum by the complete faithful
fixed-carrier orbit.  No equality of orbit terms is asserted. -/
theorem tsum_eq_permutationSum
    (boundary :
      Definition537PhysicalPaperRootRealizedRegularPlacementOrbitBoundary
        source placement)
    (term :
      Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
        source subset → ℝ) :
    (∑' realizedPlacement, term realizedPlacement) =
      boundary.permutationSum term := by
  let equivalence := boundary.permutationEquiv
  letI : Fintype
      (Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
        source subset) :=
    Fintype.ofEquiv _ equivalence
  rw [tsum_fintype]
  exact (Equiv.sum_comp equivalence term).symm

/-- The Remark-5.13 normalized orbit average.  The inverse factorial is
retained because the Penrose term need not be constant on the orbit. -/
def normalizedOrbitAverage
    (boundary :
      Definition537PhysicalPaperRootRealizedRegularPlacementOrbitBoundary
        source placement)
    (term :
      Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
        source subset → ℝ) : ℝ :=
  definition48InverseFactorialReal
      (definition537Definition511FParticleCount definition511Class - s) *
    boundary.permutationSum term

/-- The inverse-factorial normalized realized-placement sum is exactly the
complete fixed-carrier permutation average. -/
theorem inverseFactorial_mul_tsum_eq_normalizedOrbitAverage
    (boundary :
      Definition537PhysicalPaperRootRealizedRegularPlacementOrbitBoundary
        source placement)
    (term :
      Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
        source subset → ℝ) :
    definition48InverseFactorialReal
        (definition537Definition511FParticleCount definition511Class - s) *
        (∑' realizedPlacement, term realizedPlacement) =
      boundary.normalizedOrbitAverage term := by
  rw [boundary.tsum_eq_permutationSum term]
  rfl

end Definition537PhysicalPaperRootRealizedRegularPlacementOrbitBoundary

end

end Boltzmann.HardSphere
