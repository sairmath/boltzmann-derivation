module

public import Boltzmann.HardSphere.Proposition512Equation539PhysicalTailOrbitPostL1Bridge

/-!
# Global regular physical tail-orbit assembly for equation (5.39)

The classwise physical tail-orbit bridge identifies the original unshifted
collapsed tail integral of one regular Definition-5.11 class with the finite
sum over that class's complete non-root permutation fiber.  This file assembles
those identities over all regular classes.

The sole outer convergence assumption is summability of the flattened
dependent Remark-5.13 orbit family.  It implies summability of every finite
permutation fiber, of the family of fiber sums, and, by the exact classwise
endpoint, of the original physical source family.  The final theorem therefore
does not use fallback values of either outer `tsum`.

No equation-(5.34) class-term rewriting is used: each orbit index occurs
exactly once in the flattened dependent sum.  This module treats only the
regular branch and makes no signed-error, upper-error, or actual-error claim.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory
open scoped BigOperators

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

/-! ## Dependent class family -/

/-- The regular class family needed to assemble the original physical
equation-(5.38) tails into the single dependent post-`L1` orbit of equation
(5.39).

Every class carries its own exact tail-orbit bridge and the analytic boundary
for interchanging the shifted physical tail series with its non-root integral.
The only outer hypothesis is genuine summability of the flattened orbit
family. -/
structure Definition539PhysicalGlobalRegularTailOrbitBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (z : PaperConfiguration d s) where
  /-- The exact physical tail-to-post-`L1` bridge for every regular class. -/
  bridge : ∀ definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s,
    Definition539PhysicalRegularTailOrbitPostL1BridgeBoundary data
      realBoundary i penrose definition511Class z
  /-- The shifted source series can be interchanged with the non-root
  integral, separately for every regular class. -/
  shiftedSourceIntegralTsumBoundary :
    ∀ definition511Class : Definition511F
        (parameters.definition57ParametersAt i) (i.1 + 1) s,
      Definition538IntegralTsumBoundary volume
        (fun k
          (nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
            (d := d) i definition511Class) ↦
          definition538PhysicalRegularCollapsedFixedAmbientTerm data i penrose
            definition511Class ((bridge definition511Class).configurations nonroot)
            (definition537Definition511FParticleCount definition511Class - s + k))
  /-- Genuine summability of the single flattened dependent Remark-5.13
  orbit. -/
  orbit_summable : Summable
    (definition539RegularPostL1OrbitTerm data realBoundary i penrose z)

namespace Definition539PhysicalGlobalRegularTailOrbitBoundary

variable {d s : ℕ} {parameters : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters}
  {realBoundary : Definition48Equation535RealCorrelationBoundary data}
  {i : Fin parameters.L}
  {penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1)}
  {z : PaperConfiguration d s}

/-- The original, unshifted, fully integrated physical source contribution of
one regular Definition-5.11 class. -/
noncomputable def classwiseOriginalIntegratedSourceTerm
    (boundary : Definition539PhysicalGlobalRegularTailOrbitBoundary data
      realBoundary i penrose z)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s) : ℝ :=
  parameters.epsilon ^ (s * (d - 1)) *
    ∫ nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
        (d := d) i definition511Class,
      ∑' n,
        definition538PhysicalRegularCollapsedFixedAmbientTerm data i penrose
          definition511Class
          ((boundary.bridge definition511Class).configurations nonroot) n
      ∂volume

/-! ## Classwise endpoint and summability consequences -/

/-- The original unshifted pointwise source series is genuinely integrable.
This follows from the shifted analytic boundary and the exact per-point lower-
bound shift, so the source integral above is not Lean's fallback value for a
nonintegrable function. -/
theorem classwiseOriginalUnshiftedSource_integrable
    (boundary : Definition539PhysicalGlobalRegularTailOrbitBoundary data
      realBoundary i penrose z)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s) :
    Integrable
      (fun nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
          (d := d) i definition511Class ↦
        ∑' n,
          definition538PhysicalRegularCollapsedFixedAmbientTerm data i penrose
            definition511Class
            ((boundary.bridge definition511Class).configurations nonroot) n)
      volume := by
  apply
    (boundary.shiftedSourceIntegralTsumBoundary
      definition511Class).integrable_tsum.congr
  exact Filter.Eventually.of_forall fun nonroot ↦
    ((boundary.bridge definition511Class).collapsed_boundary
      nonroot).tsum_fixedAmbient_eq_shifted.symm

/-- One original physical class contribution is exactly the finite sum over
its own permutation fiber.  No class aggregate is copied into the fiber. -/
theorem classwiseOriginalIntegratedSourceTerm_eq_orbitFiberSum
    (boundary : Definition539PhysicalGlobalRegularTailOrbitBoundary data
      realBoundary i penrose z)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s) :
    boundary.classwiseOriginalIntegratedSourceTerm definition511Class =
      ∑ permutation : NonrootLinePermutation
          (definition511FRemark513ChosenNormalizedRepresentative
            (parameters.definition57ParametersAt i) (i.1 + 1) s
            definition511Class).1,
        definition539RegularPostL1OrbitTerm data realBoundary i penrose z
          ⟨definition511Class, permutation⟩ := by
  exact
    (boundary.bridge definition511Class).classwise_fullCollapsedIntegrated_endpoint
      (boundary.shiftedSourceIntegralTsumBoundary definition511Class)

/-- Every permutation fiber is genuinely summable because it is finite. -/
theorem orbitFiber_summable
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s) :
    Summable fun permutation : NonrootLinePermutation
        (definition511FRemark513ChosenNormalizedRepresentative
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          definition511Class).1 ↦
      definition539RegularPostL1OrbitTerm data realBoundary i penrose z
        ⟨definition511Class, permutation⟩ :=
  (hasSum_fintype _).summable

/-- The family of dependent permutation-fiber sums is genuinely summable. -/
theorem orbitFiberTsum_summable
    (boundary : Definition539PhysicalGlobalRegularTailOrbitBoundary data
      realBoundary i penrose z) :
    Summable fun definition511Class : Definition511F
        (parameters.definition57ParametersAt i) (i.1 + 1) s ↦
      ∑' permutation : NonrootLinePermutation
          (definition511FRemark513ChosenNormalizedRepresentative
            (parameters.definition57ParametersAt i) (i.1 + 1) s
            definition511Class).1,
        definition539RegularPostL1OrbitTerm data realBoundary i penrose z
          ⟨definition511Class, permutation⟩ :=
  boundary.orbit_summable.sigma

/-- The original classwise physical source family is genuinely summable;
this is derived rather than imposed as a second outer assumption. -/
theorem classwiseOriginalIntegratedSourceTerm_summable
    (boundary : Definition539PhysicalGlobalRegularTailOrbitBoundary data
      realBoundary i penrose z) :
    Summable boundary.classwiseOriginalIntegratedSourceTerm := by
  apply boundary.orbitFiberTsum_summable.congr
  intro definition511Class
  rw [tsum_fintype]
  exact
    (boundary.classwiseOriginalIntegratedSourceTerm_eq_orbitFiberSum
      definition511Class).symm

/-! ## Flattened global endpoint -/

/-- The outer sum of the original unshifted integrated physical class
contributions is exactly the single flattened dependent Remark-5.13 orbit
sum of post-`L1` terms. -/
theorem outerClassTsum_eq_flattenedPostL1OrbitTsum
    (boundary : Definition539PhysicalGlobalRegularTailOrbitBoundary data
      realBoundary i penrose z) :
    (∑' definition511Class : Definition511F
        (parameters.definition57ParametersAt i) (i.1 + 1) s,
      boundary.classwiseOriginalIntegratedSourceTerm definition511Class) =
      ∑' index : Definition511FRemark513OrbitIndex
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        definition539RegularPostL1OrbitTerm data realBoundary i penrose z
          index := by
  calc
    _ = ∑' definition511Class : Definition511F
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        ∑' permutation : NonrootLinePermutation
            (definition511FRemark513ChosenNormalizedRepresentative
              (parameters.definition57ParametersAt i) (i.1 + 1) s
              definition511Class).1,
          definition539RegularPostL1OrbitTerm data realBoundary i penrose z
            ⟨definition511Class, permutation⟩ := by
      apply tsum_congr
      intro definition511Class
      rw [tsum_fintype]
      exact boundary.classwiseOriginalIntegratedSourceTerm_eq_orbitFiberSum
        definition511Class
    _ = _ := boundary.orbit_summable.tsum_sigma.symm

end Definition539PhysicalGlobalRegularTailOrbitBoundary

end

end Boltzmann.HardSphere
