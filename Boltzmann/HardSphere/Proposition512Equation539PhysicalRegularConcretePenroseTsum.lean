module

public import Boltzmann.HardSphere.Proposition512Equation539PhysicalTailOrbitPostL1Bridge
public import Boltzmann.HardSphere.ExactPenroseEquation529CarrierExactFlowNaturality

/-!
# Concrete equation-(5.29) Penrose/tsum compatibility

The regular equation-(5.39) orbit bridge requires the signed factorial tail
series from equation (5.35) to pass through the retained Penrose operator.
This is not a consequence of algebraic linearity for an arbitrary
`Module.End`.

For the concrete factorized equation-(5.29) realization, however, the legacy
`rawSummable` field of each associated transport is universal over all
real-valued inputs.  Testing that field on the constant function `1` forces
every complete prescribed-flow preimage fiber to be finite.  A finite fiber
sum commutes with the genuine pointwise signed series supplied by the
equation-(5.35) real-correlation boundary.  The two equation-(5.29)
multipliers, the O-atom sign, and conjugation into the selected normalized
chart then preserve the resulting `HasSum` exactly.

This finite-whole-fiber route is a consequence of the current concrete
realization interface.  It is distinct from the paper-facing
support-injectivity route used to commute tail integrals, and it does not
assert infinite-sum continuity for an arbitrary linear operator.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

namespace Definition57AssociatedTransportRealization

private theorem transportOperator_hasSum_of_pointwise
    {d ell : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth}
    {M : Definition57OneLayerMolecule ell}
    (realization : Definition57AssociatedTransportRealization
      d ell M epsilon tau)
    (terms : ℕ → Definition57Function
      (Boltzmann.Configuration d
        M.molecule.data.incidence.lineCount))
    (sum : Definition57Function
      (Boltzmann.Configuration d
        M.molecule.data.incidence.lineCount))
    (pointwise_hasSum : ∀ configuration,
      HasSum (fun index : ℕ ↦ terms index configuration)
        (sum configuration))
    (output : Boltzmann.Configuration d
      M.molecule.data.incidence.lineCount) :
    HasSum
      (fun index : ℕ ↦ realization.transportOperator (terms index) output)
      (realization.transportOperator sum output) := by
  let Fiber := ModifiedFlowPreimage realization.flow.dynamics.realization
    (associatedTransportTime M.molecule.data tau.1) output
  letI : Finite Fiber := by
    apply Finite.of_summable_const (b := (1 : ℝ)) zero_lt_one
    exact realization.rawSummable (fun _ ↦ (1 : ℝ)) output
  letI : Fintype Fiber := Fintype.ofFinite Fiber
  have transport_eq_sum : ∀
      (f : Definition57Function
        (Boltzmann.Configuration d
          M.molecule.data.incidence.lineCount)),
      realization.transportOperator f output =
        ∑ input : Fiber, f input.1 := by
    intro f
    change modifiedFlowOperator realization.flow.dynamics.realization
        (associatedTransportTime M.molecule.data tau.1) f
          (realization.rawSummable f) output = _
    rw [modifiedFlowOperator_eq_tsum, tsum_fintype]
  have finite_hasSum :
      HasSum
        (fun index : ℕ ↦ ∑ input : Fiber, terms index input.1)
        (∑ input : Fiber, sum input.1) := by
    classical
    have aux : ∀ inputs : Finset Fiber,
        HasSum
          (fun index : ℕ ↦ ∑ input ∈ inputs, terms index input.1)
          (∑ input ∈ inputs, sum input.1) := by
      intro inputs
      induction inputs using Finset.induction_on with
      | empty => simp
      | @insert input inputs input_not_mem induction_hypothesis =>
          simpa [Finset.sum_insert, input_not_mem] using
            (pointwise_hasSum input.1).add induction_hypothesis
    simpa using aux Finset.univ
  simpa only [transport_eq_sum] using finite_hasSum

end Definition57AssociatedTransportRealization

namespace Definition510Equation529CarrierExactFactorizedRealization

private theorem artificialPenroseOperator_hasSum_of_pointwise
    {d ell : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realization : Definition510Equation529CarrierExactFactorizedRealization
      d ell epsilon tau)
    (M : Definition57OneLayerMolecule ell)
    (terms : ℕ → Definition57Function
      (Boltzmann.Configuration d
        M.molecule.data.incidence.lineCount))
    (sum : Definition57Function
      (Boltzmann.Configuration d
        M.molecule.data.incidence.lineCount))
    (pointwise_hasSum : ∀ configuration,
      HasSum (fun index : ℕ ↦ terms index configuration)
        (sum configuration))
    (output : Boltzmann.Configuration d
      M.molecule.data.incidence.lineCount) :
    HasSum
      (fun index : ℕ ↦
        realization.toPresentation.artificialPenroseOperator M
          (terms index) output)
      (realization.toPresentation.artificialPenroseOperator M sum output) := by
  let truncated := realization.truncatedFactors.multiplier M
  let allowed := realization.allowedPrimeFactors.multiplier M
  let multipliedTerms : ℕ → Definition57Function
      (Boltzmann.Configuration d
        M.molecule.data.incidence.lineCount) :=
    fun index configuration ↦
      truncated configuration * (allowed configuration *
        terms index configuration)
  let multipliedSum : Definition57Function
      (Boltzmann.Configuration d
        M.molecule.data.incidence.lineCount) :=
    fun configuration ↦
      truncated configuration * (allowed configuration * sum configuration)
  have multiplied_hasSum : ∀ configuration,
      HasSum (fun index : ℕ ↦ multipliedTerms index configuration)
        (multipliedSum configuration) := by
    intro configuration
    exact ((pointwise_hasSum configuration).mul_left
      (allowed configuration)).mul_left (truncated configuration)
  have transported :=
    (realization.associated M).transportOperator_hasSum_of_pointwise
      multipliedTerms multipliedSum multiplied_hasSum output
  simpa [Definition510Equation529CarrierExactPresentation.artificialPenroseOperator_apply,
    Definition510Equation529CarrierExactFactorizedRealization.toPresentation,
    multipliedTerms, multipliedSum, truncated, allowed] using
      transported.mul_left (overlapAtomSign M.molecule.data)

private theorem chartedArtificialPenroseOperator_hasSum_of_pointwise
    {d ell : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realization : Definition510Equation529CarrierExactFactorizedRealization
      d ell epsilon tau)
    (M : Definition57OneLayerMolecule ell)
    (labels : NormalizedLineLabeling M.molecule.data.incidence)
    (terms : ℕ → Definition57Function
      (Boltzmann.Configuration d
        M.molecule.data.incidence.lineCount))
    (sum : Definition57Function
      (Boltzmann.Configuration d
        M.molecule.data.incidence.lineCount))
    (pointwise_hasSum : ∀ configuration,
      HasSum (fun index : ℕ ↦ terms index configuration)
        (sum configuration))
    (output : Boltzmann.Configuration d
      M.molecule.data.incidence.lineCount) :
    HasSum
      (fun index : ℕ ↦
        definition57ChartedPenroseOperator
          realization.toPresentation.artificialPenroseOperator M labels
            (terms index) output)
      (definition57ChartedPenroseOperator
        realization.toPresentation.artificialPenroseOperator M labels
          sum output) := by
  let chart :=
    (MoleculeDataIso.refl M.molecule.data).normalizedLineConfigurationEquiv d
      labels (MoleculeDataIso.canonicalNormalizedLineLabeling M.molecule.data)
  change HasSum
    (fun index : ℕ ↦
      realization.toPresentation.artificialPenroseOperator M
        (fun targetConfiguration ↦ terms index (chart targetConfiguration))
        (chart.symm output))
    (realization.toPresentation.artificialPenroseOperator M
      (fun targetConfiguration ↦ sum (chart targetConfiguration))
      (chart.symm output))
  exact realization.artificialPenroseOperator_hasSum_of_pointwise M
    (fun index targetConfiguration ↦
      terms index (chart targetConfiguration))
    (fun targetConfiguration ↦ sum (chart targetConfiguration))
    (fun targetConfiguration ↦ pointwise_hasSum (chart targetConfiguration))
    (chart.symm output)

/-- The concrete factorized equation-(5.29) operator has the full regular
post-`L1` Penrose/`tsum` compatibility.  The equation-(5.35) boundary gives
the genuine signed pointwise series, while the stored universal raw-fiber
summability makes the concrete transport fiber finite. -/
theorem definition539RegularPostL1OrbitPenroseTsumCompatibility_of_finiteFiber
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (realization : Definition510Equation529CarrierExactFactorizedRealization
      d (i.1 + 1) parameters.epsilon parameters.positiveLayerWidth)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (z : PaperConfiguration d s) :
    Definition539RegularPostL1OrbitPenroseTsumCompatibility data realBoundary
      i realization.toPresentation.artificialPenroseOperator
        definition511Class z := by
  intro permutation nonroot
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
  let output := assembleMoleculeConfiguration labels
    (remark513PaperConfigurationToMoleculeRoot representative.1 s
      (definition57ExactFToOneLayerMolecule_rootLabelSet_eq_Icc
        (parameters.definition57ParametersAt i) (i.1 + 1) s representative)
      z,
    nonroot)
  change (∑' k,
      definition57ChartedPenroseOperator
        realization.toPresentation.artificialPenroseOperator molecule labels
        (fun configuration ↦
          definition48TruncatedSignedCorrelationSummand data
            (definition48PreviousLayerOfFin i)
            molecule.molecule.data.incidence.lineCount configuration k)
        output) =
    definition57ChartedPenroseOperator
      realization.toPresentation.artificialPenroseOperator molecule labels
      (definition539PostL1MoleculeDensity data realBoundary i molecule)
      output
  have pointwise_hasSum : ∀ configuration,
      HasSum
        (fun k : ℕ ↦
          definition48TruncatedSignedCorrelationSummand data
            (definition48PreviousLayerOfFin i)
            molecule.molecule.data.incidence.lineCount configuration k)
        (definition539PostL1MoleculeDensity data realBoundary i molecule
          configuration) := by
    intro configuration
    exact realBoundary.seriesHasSum (definition48PreviousLayerOfFin i)
      molecule.molecule.data.incidence.lineCount configuration
  exact (realization.chartedArtificialPenroseOperator_hasSum_of_pointwise
    molecule labels
    (fun k configuration ↦
      definition48TruncatedSignedCorrelationSummand data
        (definition48PreviousLayerOfFin i)
        molecule.molecule.data.incidence.lineCount configuration k)
    (definition539PostL1MoleculeDensity data realBoundary i molecule)
    pointwise_hasSum output).tsum_eq

end Definition510Equation529CarrierExactFactorizedRealization

end

end Boltzmann.HardSphere
