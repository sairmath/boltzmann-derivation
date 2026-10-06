module

public import Boltzmann.HardSphere.Proposition512Equation539PhysicalRegularSourceOrbitBridge

/-!
# Global regular source orbit endpoint for equation (5.39)

The fixed-class source-orbit bridge identifies the concrete shifted regular
source series of one Definition-5.11 class with that class's complete finite
nonroot-permutation fiber.  This file assembles those identities over every
regular class.

Source-side convergence is already supplied by the global integrated
equation-(5.38) reindexing boundary.  The only additional outer analytic
input is genuine summability of the single flattened dependent Remark-5.13
orbit.  This is necessary: signed cancellation inside a finite permutation
fiber does not let one infer flattened absolute summability from summability
of the classwise fiber sums.

The result treats only the regular source.  It preserves the unique root
factor `epsilon^(s(d-1))` and the surviving `1/(|M|_p-s)!` orbit
normalization.  No signed-error, actual-error, upper-error, or complete
Proposition-5.12 conclusion is asserted.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

set_option maxHeartbeats 1000000

noncomputable section

/-! ## Global regular source data -/

/-- Exact data needed to assemble the concrete regular source over all
Definition-5.11 classes.

The fixed-class bridges may store propositionally equal copies of the same
reindexing boundary.  No coherence field is needed: the global copy is used
only for source-side outer summability, while each local copy is consumed by
its fixed-class equality. -/
structure Definition539PhysicalGlobalRegularSourceOrbitBridgeBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : PaperConfiguration d s)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1)) where
  /-- Global source normalization, Fubini, and class-first shifted
  reindexing data. -/
  reindexing : Definition538PhysicalIntegratedNormalizedTailReindexingBoundary
    data i family sources (paperConfigurationToConfiguration z)
  /-- The exact source-to-orbit bridge for every regular class. -/
  classBridge : ∀ definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s,
    Definition539PhysicalRegularSourceOrbitBridgeBoundary data realBoundary i
      family sources z penrose definition511Class
  /-- Genuine summability of the complete flattened dependent regular
  Remark-5.13 orbit. -/
  orbit_summable : Summable
    (definition539RegularPostL1OrbitTerm data realBoundary i penrose z)

namespace Definition539PhysicalGlobalRegularSourceOrbitBridgeBoundary

variable {d s : ℕ} {parameters : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters}
  {realBoundary : Definition48Equation535RealCorrelationBoundary data}
  {i : Fin parameters.L}
  {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
  {sources : Definition536Equation517PhysicalAmbientSourceFamily
    (s := s) data i family}
  {z : PaperConfiguration d s}
  {penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1)}

/-! ## Flattened regular endpoint -/

/-- The outer class-first concrete regular source series is exactly the
single flattened dependent regular post-`L1` orbit of equation (5.39).

The root epsilon factor is moved through the genuinely summable class family,
each fixed class is rewritten by its source-orbit bridge, and the nested
finite permutation fibers are flattened using the explicit orbit summability
field. -/
theorem outerClassFirstShifted_eq_flattenedRegularPostL1Orbit
    (boundary : Definition539PhysicalGlobalRegularSourceOrbitBridgeBoundary
      data realBoundary i family sources z penrose) :
    parameters.epsilon ^ (s * (d - 1)) *
        (∑' definition511Class : Definition511F
            (parameters.definition57ParametersAt i) (i.1 + 1) s,
          ∑' k : ℕ,
            definition538PhysicalRegularShiftedNormalizedIntegratedClassTerm
              data i family sources (paperConfigurationToConfiguration z)
                definition511Class k) =
      ∑' index : Definition511FRemark513OrbitIndex
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        definition539RegularPostL1OrbitTerm data realBoundary i penrose z
          index := by
  calc
    parameters.epsilon ^ (s * (d - 1)) *
          (∑' definition511Class : Definition511F
              (parameters.definition57ParametersAt i) (i.1 + 1) s,
            ∑' k : ℕ,
              definition538PhysicalRegularShiftedNormalizedIntegratedClassTerm
                data i family sources (paperConfigurationToConfiguration z)
                  definition511Class k) =
        ∑' definition511Class : Definition511F
            (parameters.definition57ParametersAt i) (i.1 + 1) s,
          parameters.epsilon ^ (s * (d - 1)) *
            ∑' k : ℕ,
              definition538PhysicalRegularShiftedNormalizedIntegratedClassTerm
                data i family sources (paperConfigurationToConfiguration z)
                  definition511Class k :=
      (boundary.reindexing.regular_classFirstShifted_summable.tsum_mul_left
        (parameters.epsilon ^ (s * (d - 1)))).symm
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
      calc
        parameters.epsilon ^ (s * (d - 1)) *
              ∑' k : ℕ,
                definition538PhysicalRegularShiftedNormalizedIntegratedClassTerm
                  data i family sources (paperConfigurationToConfiguration z)
                    definition511Class k =
            ∑ permutation : NonrootLinePermutation
                (definition511FRemark513ChosenNormalizedRepresentative
                  (parameters.definition57ParametersAt i) (i.1 + 1) s
                  definition511Class).1,
              definition539RegularPostL1OrbitTerm data realBoundary i penrose z
                ⟨definition511Class, permutation⟩ :=
          (boundary.classBridge
            definition511Class).shiftedSourceSeries_eq_regularPostL1OrbitFiber
        _ = ∑' permutation : NonrootLinePermutation
              (definition511FRemark513ChosenNormalizedRepresentative
                (parameters.definition57ParametersAt i) (i.1 + 1) s
                definition511Class).1,
            definition539RegularPostL1OrbitTerm data realBoundary i penrose z
              ⟨definition511Class, permutation⟩ := by
          rw [tsum_fintype]
    _ = ∑' index : Definition511FRemark513OrbitIndex
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        definition539RegularPostL1OrbitTerm data realBoundary i penrose z
          index :=
      boundary.orbit_summable.tsum_sigma.symm

end Definition539PhysicalGlobalRegularSourceOrbitBridgeBoundary

end

end Boltzmann.HardSphere
