module

public import Boltzmann.HardSphere.Proposition512Equation533Conditional
public import Boltzmann.HardSphere.Proposition512Equation539PostL1Orbit

/-!
# Physical-orbit assembly boundary for equation (5.39)

The regular post-`L1` orbit term is now identified pointwise with the exact
chart-conjugated physical equation-(5.32) orbit term.  This file packages the
remaining global equation-(5.39) equality on that post-`L1` carrier and
transports it to the previously defined integrated boundary.

The residual is always a supplied actual equation-(5.17) `O1` orbit.  It is
not replaced by the signed exact-error post-`L1` orbit.  Both regular and
actual-error summability are fields of the boundary, so the displayed sums do
not rely on fallback `tsum` semantics.

Constructing this boundary still requires the full grand-canonical
reindexing, residual and subset orbit covariance, complement integration,
integral--series interchange, and concrete provenance of the actual `O1`
orbit.  Nothing in this file supplies those missing arguments or closes
Proposition 5.12.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

noncomputable section

/-! ## Explicit post-L1 physical-orbit boundary -/

/-- The exact global equality still required after the equation-(5.38)
collapse, stated on the regular post-`L1` orbit and the actual equation-(5.17)
error orbit. -/
structure Definition512Equation539PhysicalOrbitAssemblyBoundary
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (decomposition : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data decomposition)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L) (s : ℕ)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (actualOrbit : Definition512Equation533IntegratedActualErrorOrbit
      d (i.1 + 1) (parameters.definition57ParametersAt i) s)
    (z : PaperConfiguration d s) : Prop where
  /-- Genuine summability of the complete regular post-`L1` orbit. -/
  regularPostL1Orbit_summable : Summable
    (definition539RegularPostL1OrbitTerm data realBoundary i penrose z)
  /-- Genuine summability of the supplied actual recurrence-error orbit. -/
  actualOrbit_summable :
    Definition512Equation533ActualErrorOrbitSummable actualOrbit z
  /-- The still-missing global equation-(5.39) identity. -/
  equation539 :
    definition533TargetTruncatedCorrelation data decomposition analytic i s z =
      (∑' index : Definition511FRemark513OrbitIndex
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        definition539RegularPostL1OrbitTerm data realBoundary i penrose z
          index) +
        ∑' index : Definition511FErrorRemark513OrbitIndex
            (parameters.definition57ParametersAt i) (i.1 + 1) s,
          actualOrbit z index

namespace Definition512Equation539PhysicalOrbitAssemblyBoundary

variable {d : ℕ} {parameters : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters}
  {decomposition : Definition48GrandCanonicalDecompositionBoundary data}
  {analytic : Definition48CorrelationAnalyticBoundary data decomposition}
  {compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data}
  {realBoundary : Definition48Equation535RealCorrelationBoundary data}
  {i : Fin parameters.L} {s : ℕ}
  {penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1)}
  {actualOrbit : Definition512Equation533IntegratedActualErrorOrbit
    d (i.1 + 1) (parameters.definition57ParametersAt i) s}
  {z : PaperConfiguration d s}

/-- Pointwise post-`L1` identification transports genuine summability to the
regular physical equation-(5.32) orbit. -/
theorem regularPhysicalOrbit_summable
    (boundary : Definition512Equation539PhysicalOrbitAssemblyBoundary
      data decomposition analytic compatibility realBoundary i s penrose
        actualOrbit z)
    (integrableFamily :
      Definition57ExactFEquation532PhysicalChartedSignedIntegrableFamily
        (parameters.definition57ParametersAt i) s penrose
        parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data decomposition analytic i)) :
    Summable
      (definition511FEquation532PhysicalChartedOrbitTerm
        (parameters.definition57ParametersAt i) s penrose parameters.epsilon
        parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data decomposition analytic i)
        integrableFamily z) := by
  apply boundary.regularPostL1Orbit_summable.congr
  intro index
  exact
    definition539RegularPostL1OrbitTerm_eq_equation532PhysicalChartedOrbitTerm
      data decomposition analytic compatibility realBoundary i penrose
        integrableFamily z index

/-- The post-`L1` physical-orbit boundary gives the exact integrated boundary
consumed by the conditional equation-(5.33) assembly. -/
theorem toIntegratedBoundary
    (boundary : Definition512Equation539PhysicalOrbitAssemblyBoundary
      data decomposition analytic compatibility realBoundary i s penrose
        actualOrbit z)
    (integrableFamily :
      Definition57ExactFEquation532PhysicalChartedSignedIntegrableFamily
        (parameters.definition57ParametersAt i) s penrose
        parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data decomposition analytic i)) :
    Definition512Equation539IntegratedBoundary data decomposition analytic
      i s penrose integrableFamily actualOrbit z := by
  unfold Definition512Equation539IntegratedBoundary
  calc
    definition533TargetTruncatedCorrelation data decomposition analytic i s z =
        (∑' index : Definition511FRemark513OrbitIndex
            (parameters.definition57ParametersAt i) (i.1 + 1) s,
          definition539RegularPostL1OrbitTerm data realBoundary i penrose z
            index) +
          ∑' index : Definition511FErrorRemark513OrbitIndex
              (parameters.definition57ParametersAt i) (i.1 + 1) s,
            actualOrbit z index := boundary.equation539
    _ = (∑' index : Definition511FRemark513OrbitIndex
            (parameters.definition57ParametersAt i) (i.1 + 1) s,
          definition511FEquation532PhysicalChartedOrbitTerm
            (parameters.definition57ParametersAt i) s penrose
            parameters.epsilon parameters.positiveLayerWidth
            (definition533PreviousTruncatedDensity
              data decomposition analytic i)
            integrableFamily z index) +
          ∑' index : Definition511FErrorRemark513OrbitIndex
              (parameters.definition57ParametersAt i) (i.1 + 1) s,
            actualOrbit z index := by
      congr 1
      apply tsum_congr
      intro index
      exact
        definition539RegularPostL1OrbitTerm_eq_equation532PhysicalChartedOrbitTerm
          data decomposition analytic compatibility realBoundary i penrose
            integrableFamily z index

/-- The same boundary rewritten through equation (5.34) as the outer regular
Definition-5.11 class sum plus the unchanged actual-error orbit.  Its regular
descent uses only normalized physical equation-(5.15) covariance on exact
regular representatives. -/
theorem target_eq_regularClassTsum_add_actualOrbit
    (boundary : Definition512Equation539PhysicalOrbitAssemblyBoundary
      data decomposition analytic compatibility realBoundary i s penrose
        actualOrbit z)
    (equation515 :
      Definition57ExactFNormalizedPhysicalEquation515
        (parameters.definition57ParametersAt i) s penrose)
    (densityInvariant : Definition57RealDensityFinEquivInvariant
      (definition533PreviousTruncatedDensity data decomposition analytic i))
    (integrableFamily :
      Definition57ExactFEquation532PhysicalChartedSignedIntegrableFamily
        (parameters.definition57ParametersAt i) s penrose
        parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data decomposition analytic i)) :
    definition533TargetTruncatedCorrelation data decomposition analytic i s z =
      (∑' moleculeClass : Definition511F
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        definition511FEquation532PhysicalChartedSignedTerm
          (parameters.definition57ParametersAt i) s equation515
          parameters.epsilon parameters.positiveLayerWidth
          (definition533PreviousTruncatedDensity data decomposition analytic i)
          densityInvariant integrableFamily moleculeClass z) +
        ∑' index : Definition511FErrorRemark513OrbitIndex
            (parameters.definition57ParametersAt i) (i.1 + 1) s,
          actualOrbit z index := by
  calc
    _ = (∑' index : Definition511FRemark513OrbitIndex
            (parameters.definition57ParametersAt i) (i.1 + 1) s,
          definition539RegularPostL1OrbitTerm data realBoundary i penrose z
            index) +
          ∑' index : Definition511FErrorRemark513OrbitIndex
              (parameters.definition57ParametersAt i) (i.1 + 1) s,
            actualOrbit z index := boundary.equation539
    _ = _ := by
      rw [definition539RegularPostL1OrbitSum_eq_equation532PhysicalClassSum
        data decomposition analytic compatibility realBoundary i equation515
        densityInvariant integrableFamily z
        (boundary.regularPhysicalOrbit_summable integrableFamily)]

end Definition512Equation539PhysicalOrbitAssemblyBoundary

end

end Boltzmann.HardSphere
