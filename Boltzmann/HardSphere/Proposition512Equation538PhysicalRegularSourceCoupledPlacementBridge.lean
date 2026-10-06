module

public import Boltzmann.HardSphere.Proposition512Equation537PhysicalRegularSourceFactorization
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalIntegratedNormalizedTailReindexing
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalTailOrbitCovarianceBoundary

/-!
# Regular source bridge to the coupled equation-(5.38) placement term

The concrete equation-(5.17) source has already been integrated over all
`n = (|M|_p-s)+k` tail particles.  The physical equation-(5.38) carrier first
integrates the `k` particles outside the retained molecule and leaves the
`|M|_p-s` retained nonroot coordinates for the associated integral in
equation (5.39).  This file proves the exact bridge between those two orders.

The first theorem is boundary-free after the supplied strict regular
factorization: it rewrites the normalized shifted source term as the exact
inverse-factorial coefficient times the genuine placement series of
factorized retained integrals.

The remaining physical content is isolated placementwise.  A boundary says
that each coupled placement term is integrable in the retained nonroot
coordinates and identifies its integral with the corresponding factorized
source integral.  Existing orbit covariance supplies a finite presentation
of the honest residual placement fiber and reconstructs the complete
fixed-ambient collapsed term.  Finite integration then yields the desired
source-to-collapsed equality.

The surviving coefficient is exactly

`1 / (|M|_p-s)! * 1 / k!`.

No placement constancy, Penrose-block construction, coordinate-transport
construction, equation-(5.32) identification, epsilon rescaling, actual-error
claim, or equation-(5.39) conclusion is asserted here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory
open scoped BigOperators

set_option maxHeartbeats 1000000

noncomputable section

/-! ## The retained nonroot carrier -/

/-- The common retained nonroot configuration carrier of the chosen
normalized representative of one regular Definition-5.11 class. -/
abbrev Definition538PhysicalRegularSourceNonrootConfiguration
    {d s : ℕ} {parameters : Definition48Parameters}
    (i : Fin parameters.L)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s) :=
  MoleculeNonrootConfiguration d
    (definition511FRemark513ChosenNormalizedRepresentative
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class).1.data

private noncomputable instance regularSourceNonrootVolume_sigmaFinite
    {d : ℕ} {moleculeData : MoleculeData} :
    SigmaFinite
      (volume : Measure (MoleculeNonrootConfiguration d moleculeData)) := by
  change SigmaFinite (Measure.pi
    (fun _ : NonrootLine moleculeData.layers ↦
      (volume : Measure (Boltzmann.PhasePoint d))))
  exact Measure.pi.sigmaFinite
    (fun _ : NonrootLine moleculeData.layers ↦
      (volume : Measure (Boltzmann.PhasePoint d)))

/-! ## The factorized normalized source -/

/-- The concrete shifted regular source term is the exact normalized
coefficient times the placement series of factorized retained integrals.

The discarded-complement series has already been collapsed by the strict
finite equation-(5.6) factorization.  The placement series itself remains
unchanged. -/
theorem
    definition538PhysicalRegularShiftedNormalizedIntegratedClassTerm_eq_factorizedPlacementIntegrals
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (k : ℕ)
    (integralBoundary :
      Definition537PhysicalEquation536IntegralReindexingBoundary
        data i family sources z
          (definition537Definition511FParticleCount definition511Class - s + k))
    (penroseBlock : Definition510Equation517PhysicalRegularRetainedClass
        (s + (definition537Definition511FParticleCount definition511Class - s + k))
        (i.1 + 1) s (parameters.definition57ParametersAt i) →
      Definition57LinearOperator
        (Definition51FullConfiguration d
          (s + (definition537Definition511FParticleCount
            definition511Class - s + k))))
    (factorization :
      Definition537PhysicalRegularSourceFactorizationFamilyBoundary
        data i family sources
          (definition537Definition511FParticleCount definition511Class - s + k)
          penroseBlock) :
    definition538PhysicalRegularShiftedNormalizedIntegratedClassTerm
        data i family sources z definition511Class k =
      (definition48InverseFactorialReal
          (definition537Definition511FParticleCount definition511Class - s) *
        definition48InverseFactorialReal k) *
        ∑' placement : Definition537PhysicalRegularTailPlacementFiber
            (definition537PhysicalRegularNormalizedAdmissibleTailSubset
              (definition537Definition511FParticleCount
                definition511Class - s + k)
              definition511Class (by omega)),
          ∫ tail,
            definition537PhysicalRegularFactorizedRetainedSourceTailTerm
              data i family sources z
                (definition537Definition511FParticleCount
                  definition511Class - s + k)
                penroseBlock factorization placement tail
            ∂volume := by
  dsimp only
    [definition538PhysicalRegularShiftedNormalizedIntegratedClassTerm]
  rw [definition537PhysicalRegularIntegratedSubsetSourceTerm_eq_factorizedPlacementIntegrals
    data i family sources z
      (definition537Definition511FParticleCount definition511Class - s + k)
      penroseBlock factorization
      integralBoundary]

/-! ## The remaining placementwise physical boundary -/

/-- The two exact placementwise inputs still needed to identify the concrete
factorized source with the coupled Penrose-marginal carrier.

The equality field contains the unresolved representative-specific Penrose
block identification and the exact split, normalization, Fubini, and
measure-preserving coordinate transports.  It is deliberately stated before
the placement sum, retained nonroot integral, and orbit collapse. -/
structure Definition538PhysicalRegularSourceCoupledPlacementBridgeBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (k : ℕ)
    (penroseBlock : Definition510Equation517PhysicalRegularRetainedClass
        (s + (definition537Definition511FParticleCount definition511Class - s + k))
        (i.1 + 1) s (parameters.definition57ParametersAt i) →
      Definition57LinearOperator
        (Definition51FullConfiguration d
          (s + (definition537Definition511FParticleCount
            definition511Class - s + k))))
    (factorization :
      Definition537PhysicalRegularSourceFactorizationFamilyBoundary
        data i family sources
          (definition537Definition511FParticleCount definition511Class - s + k)
          penroseBlock)
    (configurations :
      Definition538PhysicalRegularSourceNonrootConfiguration
          (d := d) i definition511Class →
        Definition538PhysicalRegularRetainedConfigurationFamily
          (d := d) i definition511Class) : Prop where
  /-- Every coupled placement value is genuinely Bochner integrable in the
  retained nonroot variables. -/
  coupled_term_integrable : ∀ placement :
      Definition537PhysicalRegularTailPlacementFiber
        (definition537PhysicalRegularNormalizedAdmissibleTailSubset
          (definition537Definition511FParticleCount definition511Class - s + k)
          definition511Class (by omega)),
    Integrable
      (fun nonroot : Definition538PhysicalRegularSourceNonrootConfiguration
          (d := d) i definition511Class ↦
        definition538PhysicalRegularCoupledPlacementValue data i penrose
          definition511Class (configurations nonroot)
          ⟨definition537Definition511FParticleCount definition511Class - s + k,
            definition537PhysicalRegularNormalizedAdmissibleTailSubset
              (definition537Definition511FParticleCount
                definition511Class - s + k)
              definition511Class (by omega)⟩ placement)
      volume
  /-- The full factorized source integral of one honest placement is exactly
  the retained-nonroot integral of the existing coupled placement value. -/
  factorized_integral_eq_coupled_integral : ∀ placement :
      Definition537PhysicalRegularTailPlacementFiber
        (definition537PhysicalRegularNormalizedAdmissibleTailSubset
          (definition537Definition511FParticleCount definition511Class - s + k)
          definition511Class (by omega)),
    (∫ tail,
      definition537PhysicalRegularFactorizedRetainedSourceTailTerm
        data i family sources z
          (definition537Definition511FParticleCount definition511Class - s + k)
          penroseBlock factorization placement tail
      ∂volume) =
      ∫ nonroot : Definition538PhysicalRegularSourceNonrootConfiguration
          (d := d) i definition511Class,
        definition538PhysicalRegularCoupledPlacementValue data i penrose
          definition511Class (configurations nonroot)
          ⟨definition537Definition511FParticleCount definition511Class - s + k,
            definition537PhysicalRegularNormalizedAdmissibleTailSubset
              (definition537Definition511FParticleCount
                definition511Class - s + k)
              definition511Class (by omega)⟩ placement
        ∂volume

namespace Definition538PhysicalRegularSourceCoupledPlacementBridgeBoundary

variable {d s : ℕ} {parameters : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters}
  {i : Fin parameters.L}
  {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
  {sources : Definition536Equation517PhysicalAmbientSourceFamily
    (s := s) data i family}
  {z : Boltzmann.Configuration d s}
  {penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1)}
  {definition511Class : Definition511F
    (parameters.definition57ParametersAt i) (i.1 + 1) s}
  {k : ℕ}
  {penroseBlock : Definition510Equation517PhysicalRegularRetainedClass
      (s + (definition537Definition511FParticleCount definition511Class - s + k))
      (i.1 + 1) s (parameters.definition57ParametersAt i) →
    Definition57LinearOperator
      (Definition51FullConfiguration d
        (s + (definition537Definition511FParticleCount
          definition511Class - s + k)))}
  {factorization :
    Definition537PhysicalRegularSourceFactorizationFamilyBoundary
      data i family sources
        (definition537Definition511FParticleCount definition511Class - s + k)
        penroseBlock}
  {configurations :
    Definition538PhysicalRegularSourceNonrootConfiguration
        (d := d) i definition511Class →
      Definition538PhysicalRegularRetainedConfigurationFamily
        (d := d) i definition511Class}

/-! ## Reconstructing the collapsed fixed-ambient value -/

/-- Existing orbit covariance identifies the complete fixed-ambient term
with the normalized-subset placement series, preserving both inverse
factorials and the complete nonconstant permutation orbit. -/
theorem collapsedFixedAmbient_eq_normalizedPlacementSeries
    (fixedConfigurations :
      Definition538PhysicalRegularRetainedConfigurationFamily
        (d := d) i definition511Class)
    (covariance : Definition538PhysicalRegularTailOrbitCovarianceBoundaryData
      data i penrose definition511Class
        fixedConfigurations k) :
    definition538PhysicalRegularCollapsedFixedAmbientTerm data i penrose
        definition511Class fixedConfigurations
        (definition537Definition511FParticleCount definition511Class - s + k) =
      (definition48InverseFactorialReal
          (definition537Definition511FParticleCount definition511Class - s) *
        definition48InverseFactorialReal k) *
        ∑' placement : Definition537PhysicalRegularTailPlacementFiber
            (definition537PhysicalRegularNormalizedAdmissibleTailSubset
              (definition537Definition511FParticleCount
                definition511Class - s + k)
              definition511Class (by omega)),
          definition538PhysicalRegularCoupledPlacementValue data i penrose
            definition511Class fixedConfigurations
            ⟨definition537Definition511FParticleCount definition511Class - s + k,
              definition537PhysicalRegularNormalizedAdmissibleTailSubset
                (definition537Definition511FParticleCount
                  definition511Class - s + k)
                definition511Class (by omega)⟩ placement := by
  let normalizedSubset :=
    definition537PhysicalRegularNormalizedAdmissibleTailSubset
      (definition537Definition511FParticleCount definition511Class - s + k)
      definition511Class (by omega)
  calc
    definition538PhysicalRegularCollapsedFixedAmbientTerm data i penrose
        definition511Class fixedConfigurations
        (definition537Definition511FParticleCount definition511Class - s + k) =
      ∑ permutation,
        definition48InverseFactorialReal
            (definition537Definition511FParticleCount definition511Class - s) *
          (definition48InverseFactorialReal k *
            covariance.orbitValue permutation) :=
      covariance.fixedAmbient_eq_permutationAverage
    _ = (definition48InverseFactorialReal
            (definition537Definition511FParticleCount definition511Class - s) *
          definition48InverseFactorialReal k) *
        ∑ permutation, covariance.orbitValue permutation := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro permutation _
      ring
    _ = (definition48InverseFactorialReal
            (definition537Definition511FParticleCount definition511Class - s) *
          definition48InverseFactorialReal k) *
        ∑' placement : Definition537PhysicalRegularTailPlacementFiber
            normalizedSubset,
          definition538PhysicalRegularCoupledPlacementValue data i penrose
            definition511Class fixedConfigurations
            ⟨definition537Definition511FParticleCount definition511Class - s + k,
              normalizedSubset⟩ placement := by
      exact congrArg
        (fun value ↦
          (definition48InverseFactorialReal
              (definition537Definition511FParticleCount
                definition511Class - s) *
            definition48InverseFactorialReal k) * value)
        (covariance.residual_tsum_eq_orbitValue_sum normalizedSubset).symm

/-! ## The source-to-coupled integral endpoint -/

/-- The concrete shifted regular source contribution is exactly the retained
nonroot integral of the existing collapsed fixed-ambient physical term.

The placement carrier is finite because one existing covariance boundary
supplies an anchored faithful equivalence with the finite nonroot-permutation
carrier.  Thus the integral and placement sum are exchanged by a literal
finite sum, using only the placementwise integrability field above. -/
theorem shiftedSourceTerm_eq_integral_collapsedFixedAmbient
    (bridge : Definition538PhysicalRegularSourceCoupledPlacementBridgeBoundary
      data i family sources z penrose definition511Class k penroseBlock
        factorization configurations)
    (integralBoundary :
      Definition537PhysicalEquation536IntegralReindexingBoundary
        data i family sources z
          (definition537Definition511FParticleCount definition511Class - s + k))
    (covariance : ∀ nonroot :
        Definition538PhysicalRegularSourceNonrootConfiguration
          (d := d) i definition511Class,
      Definition538PhysicalRegularTailOrbitCovarianceBoundaryData data i
        penrose definition511Class (configurations nonroot) k) :
    definition538PhysicalRegularShiftedNormalizedIntegratedClassTerm
        data i family sources z definition511Class k =
      ∫ nonroot : Definition538PhysicalRegularSourceNonrootConfiguration
          (d := d) i definition511Class,
        definition538PhysicalRegularCollapsedFixedAmbientTerm data i penrose
          definition511Class (configurations nonroot)
          (definition537Definition511FParticleCount definition511Class - s + k)
        ∂volume := by
  let normalizedSubset :=
    definition537PhysicalRegularNormalizedAdmissibleTailSubset
      (definition537Definition511FParticleCount definition511Class - s + k)
      definition511Class (by omega)
  let sample : Definition538PhysicalRegularSourceNonrootConfiguration
      (d := d) i definition511Class :=
    Classical.choice (inferInstance : Nonempty
      (Definition538PhysicalRegularSourceNonrootConfiguration
        (d := d) i definition511Class))
  let sampleCovariance := covariance sample
  let anchor := sampleCovariance.anchor normalizedSubset
  letI : Fintype
      (Definition537PhysicalRegularTailPlacementFiber normalizedSubset) :=
    Fintype.ofEquiv (NonrootLinePermutation anchor.representative.1)
      (anchor.permutationEquiv
        (sampleCovariance.faithful normalizedSubset))
  let coefficient :=
    definition48InverseFactorialReal
        (definition537Definition511FParticleCount definition511Class - s) *
      definition48InverseFactorialReal k
  let coupled := fun
      (placement : Definition537PhysicalRegularTailPlacementFiber
        normalizedSubset)
      (nonroot : Definition538PhysicalRegularSourceNonrootConfiguration
        (d := d) i definition511Class) ↦
    definition538PhysicalRegularCoupledPlacementValue data i penrose
      definition511Class (configurations nonroot)
      ⟨definition537Definition511FParticleCount definition511Class - s + k,
        normalizedSubset⟩ placement
  calc
    definition538PhysicalRegularShiftedNormalizedIntegratedClassTerm
        data i family sources z definition511Class k =
      coefficient *
        ∑' placement : Definition537PhysicalRegularTailPlacementFiber
            normalizedSubset,
          ∫ tail,
            definition537PhysicalRegularFactorizedRetainedSourceTailTerm
              data i family sources z
                (definition537Definition511FParticleCount
                  definition511Class - s + k)
                penroseBlock factorization placement tail
            ∂volume := by
      exact
        definition538PhysicalRegularShiftedNormalizedIntegratedClassTerm_eq_factorizedPlacementIntegrals
          data i family sources z definition511Class k integralBoundary
            penroseBlock factorization
    _ = coefficient *
        ∑' placement : Definition537PhysicalRegularTailPlacementFiber
            normalizedSubset,
          ∫ nonroot, coupled placement nonroot ∂volume := by
      congr 1
      apply tsum_congr
      intro placement
      exact bridge.factorized_integral_eq_coupled_integral placement
    _ = coefficient *
        ∑ placement : Definition537PhysicalRegularTailPlacementFiber
            normalizedSubset,
          ∫ nonroot, coupled placement nonroot ∂volume := by
      rw [tsum_fintype]
    _ = coefficient *
        ∫ nonroot,
          ∑ placement : Definition537PhysicalRegularTailPlacementFiber
              normalizedSubset,
            coupled placement nonroot
          ∂volume := by
      rw [integral_finsetSum]
      intro placement _
      exact bridge.coupled_term_integrable placement
    _ = ∫ nonroot,
        coefficient *
          ∑ placement : Definition537PhysicalRegularTailPlacementFiber
              normalizedSubset,
            coupled placement nonroot
        ∂volume := by
      rw [integral_const_mul]
    _ = ∫ nonroot,
        coefficient *
          ∑' placement : Definition537PhysicalRegularTailPlacementFiber
              normalizedSubset,
            coupled placement nonroot
        ∂volume := by
      apply integral_congr_ae
      filter_upwards with nonroot
      rw [tsum_fintype]
    _ = ∫ nonroot : Definition538PhysicalRegularSourceNonrootConfiguration
          (d := d) i definition511Class,
        definition538PhysicalRegularCollapsedFixedAmbientTerm data i penrose
          definition511Class (configurations nonroot)
          (definition537Definition511FParticleCount definition511Class - s + k)
        ∂volume := by
      apply integral_congr_ae
      filter_upwards with nonroot
      exact
        (collapsedFixedAmbient_eq_normalizedPlacementSeries
          (configurations nonroot) (covariance nonroot)).symm

end Definition538PhysicalRegularSourceCoupledPlacementBridgeBoundary

end

end Boltzmann.HardSphere
