import Boltzmann.HardSphere.Proposition512Equation539LinearOperatorPostL1
import Boltzmann.HardSphere.Remark513Equation534PhysicalDefinition511
import Boltzmann.HardSphere.Remark513Equation532PhysicalChartedDefinition511

/-!
# Equation-(5.39) post-L1 endpoint on the Remark-5.13 physical orbit

Equation (5.34) does not replace a Definition-5.11 class by one raw Penrose
term.  It averages the complete orbit of the chosen normalized representative
under all non-root label permutations.  This file defines the post-`L1`
integral on exactly that dependent orbit index and identifies each of its
summands with the corresponding physical-coordinate equation-(5.32) orbit
summand.

The regular outer theorem then identifies the post-`L1` orbit `tsum` with the
outer sum of regular Definition-5.11 class terms.  The second branch is named
`SignedError` throughout: it is the signed exact-error family entering the
same algebraic identity, not the unsigned upper error or the actual recurrence
error.

The regular result remains conditional on the decomposition, analytic,
positivity, carrier-exactness, finite-coordinate density covariance,
charted integrability, and outer summability boundaries displayed in its
theorem signature; it has no raw-index chart-compatibility premise.  The
legacy signed exact-error branch retains its explicit compatibility inputs.
Both branches begin after the equation-(5.38) tail collapse; this file does
not identify the original coupled placement series with the post-`L1` orbit.
-/

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory
open scoped BigOperators

noncomputable section

/-! ## Canonical exact representatives of dependent orbit indices -/

/-- The exact regular representative attached to one equation-(5.34) orbit
index: first choose the normalized carrier of the Definition-5.11 class, then
apply the index's non-root label permutation. -/
noncomputable def definition539RegularOrbitExactRepresentative
    {parameters : Definition57Parameters} {ell s : ℕ}
    (index : Definition511FRemark513OrbitIndex parameters ell s) :
    Definition57ExactF parameters ell s :=
  definition57ExactFRelabelByNonrootPermutation parameters ell s
    (definition511FRemark513ChosenNormalizedRepresentative
      parameters ell s index.1)
    index.2

/-- The signed exact-error representative attached to one error orbit index. -/
noncomputable def definition539SignedErrorOrbitExactRepresentative
    {parameters : Definition57Parameters} {ell s : ℕ}
    (index : Definition511FErrorRemark513OrbitIndex parameters ell s) :
    Definition57ExactFError parameters ell s :=
  definition57ExactFErrorRelabelByNonrootPermutation parameters ell s
    (definition511FErrorRemark513ChosenNormalizedRepresentative
      parameters ell s index.1)
    index.2

/-- Every regular orbit representative retains the normalized physical label
set of the chosen class representative. -/
theorem definition539RegularOrbitExactRepresentative_normalized
    {parameters : Definition57Parameters} {ell s : ℕ}
    (index : Definition511FRemark513OrbitIndex parameters ell s) :
    Remark513NormalizedLabelSet
      (definition539RegularOrbitExactRepresentative index).1 := by
  unfold definition539RegularOrbitExactRepresentative
  change Remark513NormalizedLabelSet
    ((definition511FRemark513ChosenNormalizedRepresentative
      parameters ell s index.1).1.relabelByNonrootPermutation index.2)
  rw [remark513NormalizedLabelSet_relabelByNonrootPermutation_iff]
  exact definition57ExactFRemark513NormalizedRepresentative_isNormalized
    parameters ell s (Quotient.out index.1)

/-- Every signed exact-error orbit representative is normalized as well. -/
theorem definition539SignedErrorOrbitExactRepresentative_normalized
    {parameters : Definition57Parameters} {ell s : ℕ}
    (index : Definition511FErrorRemark513OrbitIndex parameters ell s) :
    Remark513NormalizedLabelSet
      (definition539SignedErrorOrbitExactRepresentative index).1 := by
  unfold definition539SignedErrorOrbitExactRepresentative
  change Remark513NormalizedLabelSet
    ((definition511FErrorRemark513ChosenNormalizedRepresentative
      parameters ell s index.1).1.relabelByNonrootPermutation index.2)
  rw [remark513NormalizedLabelSet_relabelByNonrootPermutation_iff]
  exact definition57ExactFErrorRemark513NormalizedRepresentative_isNormalized
    parameters ell s (Quotient.out index.1)

@[simp]
theorem definition539RegularOrbitExactRepresentative_data
    {parameters : Definition57Parameters} {ell s : ℕ}
    (index : Definition511FRemark513OrbitIndex parameters ell s) :
    (definition539RegularOrbitExactRepresentative index).1.data =
      (Quotient.out index.1).1.data :=
  rfl

@[simp]
theorem definition539SignedErrorOrbitExactRepresentative_data
    {parameters : Definition57Parameters} {ell s : ℕ}
    (index : Definition511FErrorRemark513OrbitIndex parameters ell s) :
    (definition539SignedErrorOrbitExactRepresentative index).1.data =
      (Quotient.out index.1).1.data :=
  rfl

/-! ## Post-L1 orbit summands -/

/-- One regular equation-(5.39) post-`L1` summand on the exact dependent
orbit index of Remark 5.13.  The printed factor
`1 / (|M|_p-s)!` is retained outside the root-rescaled non-root integral. -/
noncomputable def definition539RegularPostL1OrbitTerm
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (z : PaperConfiguration d s)
    (index : Definition511FRemark513OrbitIndex
      (parameters.definition57ParametersAt i) (i.1 + 1) s) : ℝ :=
  let representative := definition539RegularOrbitExactRepresentative index
  let normalized :=
    definition539RegularOrbitExactRepresentative_normalized index
  let molecule := definition57ExactFToOneLayerMolecule
    (parameters.definition57ParametersAt i) (i.1 + 1) s representative
  definition48InverseFactorialReal
      ((Quotient.out index.1).1.data.incidence.particleLineNumber - s) *
    (parameters.epsilon ^ (s * (d - 1)) *
      ∫ nonroot : MoleculeNonrootConfiguration d representative.1.data,
        definition57ChartedPenroseOperator penrose molecule
          (remark513PhysicalNormalizedLineLabeling
            representative.1 normalized)
          (definition539PostL1MoleculeDensity data realBoundary i molecule)
          (assembleMoleculeConfiguration
            (remark513PhysicalNormalizedLineLabeling
              representative.1 normalized)
            (remark513PaperConfigurationToMoleculeRoot representative.1 s
              (definition57ExactFToOneLayerMolecule_rootLabelSet_eq_Icc
                (parameters.definition57ParametersAt i) (i.1 + 1) s
                representative)
              z,
            nonroot)) ∂volume)

/-- One signed exact-error post-`L1` orbit summand.  This definition is not an
upper-error majorant and does not denote the actual recurrence error. -/
noncomputable def definition539SignedErrorPostL1OrbitTerm
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (z : PaperConfiguration d s)
    (index : Definition511FErrorRemark513OrbitIndex
      (parameters.definition57ParametersAt i) (i.1 + 1) s) : ℝ :=
  let representative := definition539SignedErrorOrbitExactRepresentative index
  let normalized :=
    definition539SignedErrorOrbitExactRepresentative_normalized index
  let molecule := definition57ExactFErrorToOneLayerMolecule
    (parameters.definition57ParametersAt i) (i.1 + 1) s representative
  definition48InverseFactorialReal
      ((Quotient.out index.1).1.data.incidence.particleLineNumber - s) *
    (parameters.epsilon ^ (s * (d - 1)) *
      ∫ nonroot : MoleculeNonrootConfiguration d representative.1.data,
        penrose molecule
          (definition539PostL1MoleculeDensity data realBoundary i molecule)
          (assembleMoleculeConfiguration
            (remark513PhysicalNormalizedLineLabeling
              representative.1 normalized)
            (remark513PaperConfigurationToMoleculeRoot representative.1 s
              (definition57ExactFErrorToOneLayerMolecule_rootLabelSet_eq_Icc
                (parameters.definition57ParametersAt i) (i.1 + 1) s
                representative)
              z,
            nonroot)) ∂volume)

/-! ## Pointwise identification with equation (5.32) orbit terms -/

/-- The regular post-`L1` integral on one normalized orbit representative is
exactly the corresponding chart-correct physical equation-(5.32) orbit
term. -/
theorem
    definition539RegularPostL1OrbitTerm_eq_equation532PhysicalChartedOrbitTerm
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (decomposition : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data decomposition)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (integrableFamily :
      Definition57ExactFEquation532PhysicalChartedSignedIntegrableFamily
        (parameters.definition57ParametersAt i) s penrose
        parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data decomposition analytic i))
    (z : PaperConfiguration d s)
    (index : Definition511FRemark513OrbitIndex
      (parameters.definition57ParametersAt i) (i.1 + 1) s) :
    definition539RegularPostL1OrbitTerm data realBoundary i penrose z index =
      definition511FEquation532PhysicalChartedOrbitTerm
        (parameters.definition57ParametersAt i) s penrose parameters.epsilon
        parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data decomposition analytic i)
        integrableFamily z index := by
  classical
  let representative := definition539RegularOrbitExactRepresentative index
  let normalized : Remark513NormalizedLabelSet representative.1 :=
    definition539RegularOrbitExactRepresentative_normalized index
  let molecule := definition57ExactFToOneLayerMolecule
    (parameters.definition57ParametersAt i) (i.1 + 1) s representative
  let labels := remark513PhysicalNormalizedLineLabeling
    representative.1 normalized
  let root := remark513PaperConfigurationToMoleculeRoot representative.1 s
    (definition57ExactFToOneLayerMolecule_rootLabelSet_eq_Icc
      (parameters.definition57ParametersAt i) (i.1 + 1) s representative) z
  have scaledIntegral_eq_raw :
      parameters.epsilon ^ (s * (d - 1)) *
          ∫ nonroot : MoleculeNonrootConfiguration d representative.1.data,
            definition57ChartedPenroseOperator penrose molecule labels
              (definition539PostL1MoleculeDensity data realBoundary i molecule)
              (assembleMoleculeConfiguration labels (root, nonroot)) ∂volume =
        definition57ExactFEquation532PhysicalChartedSignedRawTerm
          (parameters.definition57ParametersAt i) s penrose
          parameters.epsilon parameters.positiveLayerWidth
          (definition533PreviousTruncatedDensity data decomposition analytic i)
          integrableFamily representative z := by
    calc
      _ = definition57Equation532ChartedSignedTerm penrose molecule
          parameters.epsilon parameters.positiveLayerWidth
          (definition533PreviousTruncatedDensity data decomposition analytic i)
          labels (integrableFamily representative normalized) root :=
        definition539_rootRescaling_mul_integral_linearOperatorPostL1_eq_associatedFactor_mul_integral_linearOperatorPreviousInput
          data decomposition analytic compatibility realBoundary i molecule
          (definition57ChartedPenroseOperator penrose molecule labels) s
          (definition57ExactFToOneLayerMolecule_rootLabelSet_eq_Icc
            (parameters.definition57ParametersAt i) (i.1 + 1) s
            representative)
          labels root
      _ = definition57Equation532PhysicalChartedPaperSignedTerm penrose
          molecule s normalized
          (definition57ExactFToOneLayerMolecule_rootLabelSet_eq_Icc
            (parameters.definition57ParametersAt i) (i.1 + 1) s
            representative)
          parameters.epsilon parameters.positiveLayerWidth
          (definition533PreviousTruncatedDensity data decomposition analytic i)
          (integrableFamily representative normalized) z := rfl
      _ = definition57ExactFEquation532PhysicalChartedSignedRawTerm
          (parameters.definition57ParametersAt i) s penrose
          parameters.epsilon parameters.positiveLayerWidth
          (definition533PreviousTruncatedDensity data decomposition analytic i)
          integrableFamily representative z :=
        (definition57ExactFEquation532PhysicalChartedSignedRawTerm_eq_of_normalized
          (parameters.definition57ParametersAt i) s penrose
          parameters.epsilon parameters.positiveLayerWidth
          (definition533PreviousTruncatedDensity data decomposition analytic i)
          integrableFamily representative normalized z).symm
  have orbitTerm_eq_raw_div :
      definition511FEquation532PhysicalChartedOrbitTerm
          (parameters.definition57ParametersAt i) s penrose
          parameters.epsilon parameters.positiveLayerWidth
          (definition533PreviousTruncatedDensity data decomposition analytic i)
          integrableFamily z index =
        definition57ExactFEquation532PhysicalChartedSignedRawTerm
            (parameters.definition57ParametersAt i) s penrose
            parameters.epsilon parameters.positiveLayerWidth
            (definition533PreviousTruncatedDensity data decomposition analytic i)
            integrableFamily representative z /
          (↑((Quotient.out index.1).1.data.incidence.particleLineNumber -
            s).factorial : ℝ) := by
    unfold definition511FEquation532PhysicalChartedOrbitTerm
    unfold definition511FRemark513OrbitTerm
    unfold definition57ExactFRemark513ExtendedPointwiseTerm
    change
      (if exactRepresentative : Definition57ExactIsFRepresentative
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          representative.1 then
        definition57ExactFEquation532PhysicalChartedSignedRawTerm
          (parameters.definition57ParametersAt i) s penrose
          parameters.epsilon parameters.positiveLayerWidth
          (definition533PreviousTruncatedDensity data decomposition analytic i)
          integrableFamily ⟨representative.1, exactRepresentative⟩ z
      else 0) /
          (↑((Quotient.out index.1).1.data.incidence.particleLineNumber -
            s).factorial : ℝ) = _
    rw [dif_pos representative.2]
  change
    definition48InverseFactorialReal
        ((Quotient.out index.1).1.data.incidence.particleLineNumber - s) *
      (parameters.epsilon ^ (s * (d - 1)) *
        ∫ nonroot : MoleculeNonrootConfiguration d representative.1.data,
          definition57ChartedPenroseOperator penrose molecule labels
            (definition539PostL1MoleculeDensity data realBoundary i molecule)
            (assembleMoleculeConfiguration labels (root, nonroot)) ∂volume) = _
  rw [scaledIntegral_eq_raw, orbitTerm_eq_raw_div,
    definition48InverseFactorialReal_eq]
  simp only [div_eq_mul_inv, mul_comm]

/-- The signed exact-error post-`L1` integral on one canonical orbit
representative is the corresponding signed exact-error equation-(5.32) orbit
term. -/
theorem
    definition539SignedErrorPostL1OrbitTerm_eq_equation532PhysicalOrbitTerm
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (decomposition : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data decomposition)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (integrableFamily :
      Definition57ExactFErrorEquation532PhysicalSignedIntegrableFamily
        (parameters.definition57ParametersAt i) s penrose
        parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data decomposition analytic i))
    (z : PaperConfiguration d s)
    (index : Definition511FErrorRemark513OrbitIndex
      (parameters.definition57ParametersAt i) (i.1 + 1) s) :
    definition539SignedErrorPostL1OrbitTerm data realBoundary i penrose z
        index =
      definition511FErrorEquation532PhysicalOrbitTerm
        (parameters.definition57ParametersAt i) s penrose parameters.epsilon
        parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data decomposition analytic i)
        integrableFamily z index := by
  classical
  let representative := definition539SignedErrorOrbitExactRepresentative index
  let normalized : Remark513NormalizedLabelSet representative.1 :=
    definition539SignedErrorOrbitExactRepresentative_normalized index
  let molecule := definition57ExactFErrorToOneLayerMolecule
    (parameters.definition57ParametersAt i) (i.1 + 1) s representative
  let labels := remark513PhysicalNormalizedLineLabeling
    representative.1 normalized
  let root := remark513PaperConfigurationToMoleculeRoot representative.1 s
    (definition57ExactFErrorToOneLayerMolecule_rootLabelSet_eq_Icc
      (parameters.definition57ParametersAt i) (i.1 + 1) s representative) z
  have scaledIntegral_eq_raw :
      parameters.epsilon ^ (s * (d - 1)) *
          ∫ nonroot : MoleculeNonrootConfiguration d representative.1.data,
            penrose molecule
              (definition539PostL1MoleculeDensity data realBoundary i molecule)
              (assembleMoleculeConfiguration labels (root, nonroot)) ∂volume =
        definition57ExactFErrorEquation532PhysicalSignedRawTerm
          (parameters.definition57ParametersAt i) s penrose
          parameters.epsilon parameters.positiveLayerWidth
          (definition533PreviousTruncatedDensity data decomposition analytic i)
          integrableFamily representative z := by
    calc
      _ = definition57Equation532SignedTerm penrose molecule
          parameters.epsilon parameters.positiveLayerWidth
          (definition533PreviousTruncatedDensity data decomposition analytic i)
          labels (integrableFamily representative normalized) root :=
        definition539_rootRescaling_mul_integral_penrosePostL1_eq_equation532SignedTerm
          data decomposition analytic compatibility realBoundary i penrose
          molecule s
          (definition57ExactFErrorToOneLayerMolecule_rootLabelSet_eq_Icc
            (parameters.definition57ParametersAt i) (i.1 + 1) s
            representative)
          labels (integrableFamily representative normalized) root
      _ = definition57Equation532PaperSignedTerm penrose molecule s normalized
          (definition57ExactFErrorToOneLayerMolecule_rootLabelSet_eq_Icc
            (parameters.definition57ParametersAt i) (i.1 + 1) s
            representative)
          parameters.epsilon parameters.positiveLayerWidth
          (definition533PreviousTruncatedDensity data decomposition analytic i)
          (integrableFamily representative normalized) z := rfl
      _ = definition57ExactFErrorEquation532PhysicalSignedRawTerm
          (parameters.definition57ParametersAt i) s penrose
          parameters.epsilon parameters.positiveLayerWidth
          (definition533PreviousTruncatedDensity data decomposition analytic i)
          integrableFamily representative z :=
        (definition57ExactFErrorEquation532PhysicalSignedRawTerm_eq_of_normalized
          (parameters.definition57ParametersAt i) s penrose
          parameters.epsilon parameters.positiveLayerWidth
          (definition533PreviousTruncatedDensity data decomposition analytic i)
          integrableFamily representative normalized z).symm
  have orbitTerm_eq_raw_div :
      definition511FErrorEquation532PhysicalOrbitTerm
          (parameters.definition57ParametersAt i) s penrose
          parameters.epsilon parameters.positiveLayerWidth
          (definition533PreviousTruncatedDensity data decomposition analytic i)
          integrableFamily z index =
        definition57ExactFErrorEquation532PhysicalSignedRawTerm
            (parameters.definition57ParametersAt i) s penrose
            parameters.epsilon parameters.positiveLayerWidth
            (definition533PreviousTruncatedDensity data decomposition analytic i)
            integrableFamily representative z /
          (↑((Quotient.out index.1).1.data.incidence.particleLineNumber -
            s).factorial : ℝ) := by
    unfold definition511FErrorEquation532PhysicalOrbitTerm
    unfold definition511FErrorRemark513OrbitTerm
    unfold definition57ExactFErrorRemark513ExtendedPointwiseTerm
    change
      (if exactRepresentative : Definition57ExactIsFErrorRepresentative
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          representative.1 then
        definition57ExactFErrorEquation532PhysicalSignedRawTerm
          (parameters.definition57ParametersAt i) s penrose
          parameters.epsilon parameters.positiveLayerWidth
          (definition533PreviousTruncatedDensity data decomposition analytic i)
          integrableFamily ⟨representative.1, exactRepresentative⟩ z
      else 0) /
          (↑((Quotient.out index.1).1.data.incidence.particleLineNumber -
            s).factorial : ℝ) = _
    rw [dif_pos representative.2]
  change
    definition48InverseFactorialReal
        ((Quotient.out index.1).1.data.incidence.particleLineNumber - s) *
      (parameters.epsilon ^ (s * (d - 1)) *
        ∫ nonroot : MoleculeNonrootConfiguration d representative.1.data,
          penrose molecule
            (definition539PostL1MoleculeDensity data realBoundary i molecule)
            (assembleMoleculeConfiguration labels (root, nonroot)) ∂volume) = _
  rw [scaledIntegral_eq_raw, orbitTerm_eq_raw_div,
    definition48InverseFactorialReal_eq]
  simp only [div_eq_mul_inv, mul_comm]

/-! ## Summability and outer class sums -/

/-- Summability of the chart-correct physical equation-(5.32) orbit transfers
exactly to the regular post-`L1` endpoint family. -/
theorem definition539RegularPostL1OrbitTerm_summable
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (decomposition : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data decomposition)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (integrableFamily :
      Definition57ExactFEquation532PhysicalChartedSignedIntegrableFamily
        (parameters.definition57ParametersAt i) s penrose
        parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data decomposition analytic i))
    (z : PaperConfiguration d s)
    (summable : Summable
      (definition511FEquation532PhysicalChartedOrbitTerm
        (parameters.definition57ParametersAt i) s penrose parameters.epsilon
        parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data decomposition analytic i)
        integrableFamily z)) :
    Summable
      (definition539RegularPostL1OrbitTerm data realBoundary i penrose z) := by
  exact summable.congr fun index ↦
    (definition539RegularPostL1OrbitTerm_eq_equation532PhysicalChartedOrbitTerm
      data decomposition analytic compatibility realBoundary i penrose
      integrableFamily z index).symm

/-- Summability transfers to the signed exact-error post-`L1` endpoint
family.  No statement about the actual error is implied. -/
theorem definition539SignedErrorPostL1OrbitTerm_summable
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (decomposition : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data decomposition)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (integrableFamily :
      Definition57ExactFErrorEquation532PhysicalSignedIntegrableFamily
        (parameters.definition57ParametersAt i) s penrose
        parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data decomposition analytic i))
    (z : PaperConfiguration d s)
    (summable : Summable
      (definition511FErrorEquation532PhysicalOrbitTerm
        (parameters.definition57ParametersAt i) s penrose parameters.epsilon
        parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data decomposition analytic i)
        integrableFamily z)) :
    Summable
      (definition539SignedErrorPostL1OrbitTerm data realBoundary i penrose z) := by
  exact summable.congr fun index ↦
    (definition539SignedErrorPostL1OrbitTerm_eq_equation532PhysicalOrbitTerm
      data decomposition analytic compatibility realBoundary i penrose
      integrableFamily z index).symm

/-- The complete regular post-`L1` physical orbit equals the outer sum of
Definition-5.11 equation-(5.32) class terms.  Each dependent orbit index is
used once; no class-level aggregate is repeated over its permutations. -/
theorem
    definition539RegularPostL1OrbitSum_eq_equation532PhysicalClassSum
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (decomposition : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data decomposition)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    {penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1)}
    (equation515 : Definition57Equation515CarrierExact d (i.1 + 1) penrose)
    (densityInvariant : Definition57RealDensityFinEquivInvariant
      (definition533PreviousTruncatedDensity data decomposition analytic i))
    (integrableFamily :
      Definition57ExactFEquation532PhysicalChartedSignedIntegrableFamily
        (parameters.definition57ParametersAt i) s penrose
        parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data decomposition analytic i))
    (z : PaperConfiguration d s)
    (summable : Summable
      (definition511FEquation532PhysicalChartedOrbitTerm
        (parameters.definition57ParametersAt i) s penrose parameters.epsilon
        parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data decomposition analytic i)
        integrableFamily z)) :
    (∑' index : Definition511FRemark513OrbitIndex
        (parameters.definition57ParametersAt i) (i.1 + 1) s,
      definition539RegularPostL1OrbitTerm data realBoundary i penrose z index) =
      ∑' moleculeClass : Definition511F
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        definition511FEquation532PhysicalChartedSignedTerm
          (parameters.definition57ParametersAt i) s equation515
          parameters.epsilon parameters.positiveLayerWidth
          (definition533PreviousTruncatedDensity data decomposition analytic i)
          densityInvariant integrableFamily moleculeClass z := by
  calc
    _ = ∑' index : Definition511FRemark513OrbitIndex
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        definition511FEquation532PhysicalChartedOrbitTerm
          (parameters.definition57ParametersAt i) s penrose
          parameters.epsilon parameters.positiveLayerWidth
          (definition533PreviousTruncatedDensity data decomposition analytic i)
          integrableFamily z index := by
      apply tsum_congr
      intro index
      exact
        definition539RegularPostL1OrbitTerm_eq_equation532PhysicalChartedOrbitTerm
          data decomposition analytic compatibility realBoundary i penrose
          integrableFamily z index
    _ = _ :=
      (definition511FEquation532PhysicalChartedSignedTerm_equation534_orbitSum
        (parameters.definition57ParametersAt i) s equation515
        parameters.epsilon parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data decomposition analytic i)
        densityInvariant integrableFamily z summable).symm

/-- Signed exact-error analogue of the complete post-`L1` orbit endpoint.
This is not an outer upper-error or actual-error identity. -/
theorem
    definition539SignedErrorPostL1OrbitSum_eq_equation532PhysicalClassSum
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (decomposition : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data decomposition)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    {penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1)}
    (equation515 : Definition57Equation515CarrierExact d (i.1 + 1) penrose)
    (densityInvariant : Definition57RealDensityMoleculeDataIsoInvariant
      (definition533PreviousTruncatedDensity data decomposition analytic i))
    (compatibleFamily :
      Definition57ExactFErrorEquation532PhysicalChartCompatibleFamily
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (integrableFamily :
      Definition57ExactFErrorEquation532PhysicalSignedIntegrableFamily
        (parameters.definition57ParametersAt i) s penrose
        parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data decomposition analytic i))
    (z : PaperConfiguration d s)
    (summable : Summable
      (definition511FErrorEquation532PhysicalOrbitTerm
        (parameters.definition57ParametersAt i) s penrose parameters.epsilon
        parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data decomposition analytic i)
        integrableFamily z)) :
    (∑' index : Definition511FErrorRemark513OrbitIndex
        (parameters.definition57ParametersAt i) (i.1 + 1) s,
      definition539SignedErrorPostL1OrbitTerm data realBoundary i penrose z
        index) =
      ∑' moleculeClass : Definition511FError
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        definition511FErrorEquation532PhysicalSignedTerm
          (parameters.definition57ParametersAt i) s equation515
          parameters.epsilon parameters.positiveLayerWidth
          (definition533PreviousTruncatedDensity data decomposition analytic i)
          densityInvariant compatibleFamily integrableFamily moleculeClass z := by
  calc
    _ = ∑' index : Definition511FErrorRemark513OrbitIndex
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        definition511FErrorEquation532PhysicalOrbitTerm
          (parameters.definition57ParametersAt i) s penrose
          parameters.epsilon parameters.positiveLayerWidth
          (definition533PreviousTruncatedDensity data decomposition analytic i)
          integrableFamily z index := by
      apply tsum_congr
      intro index
      exact
        definition539SignedErrorPostL1OrbitTerm_eq_equation532PhysicalOrbitTerm
          data decomposition analytic compatibility realBoundary i penrose
          integrableFamily z index
    _ = _ :=
      (definition511FErrorEquation532PhysicalSignedTerm_equation534_orbitSum
        (parameters.definition57ParametersAt i) s equation515
        parameters.epsilon parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data decomposition analytic i)
        densityInvariant compatibleFamily integrableFamily z summable).symm

end

end Boltzmann.HardSphere
