import Boltzmann.HardSphere.Remark513Equation532UpperDefinition511
import Boltzmann.HardSphere.Remark513Equation532PhysicalDefinition511

/-!
# Classwise signed-Penrose domination on Definition-5.11 error classes

Equation (5.12) bounds the pointwise absolute value of the artificial
Penrose operator by the unsigned associated-transport operator applied to
the pointwise absolute value of the input.  This file carries that bound
through the non-root integral and through the Remark-5.13 finite orbit
average.

All analytic and coordinate premises remain explicit.  On each exact error
representative, the canonical chart used by the signed term must be
compatible with the chart stored by the concrete unsigned realization.
Both signed and upper integrability are hypotheses, and positivity of
`epsilon` is required when the common integer-power prefactor is pulled
through an absolute value.

To descend the upper term directly to a Definition-5.11 error class, a
concrete unsigned realization is supplied for every exact error
representative.  Its operator and chart must be natural under every
Definition-3.3 isomorphism.  The signed term retains the non-root-label orbit
average from Remark 5.13; the invariant upper average collapses to its direct
quotient lift.

The results compare equation-(5.32) signed Penrose terms with equation-(5.32)
upper terms on the `Definition511FError` carrier.  That carrier must not be
confused with the actual recurrence error `Err` in equation (5.33), which is
produced by the equation-(5.17) O1 error orbit.  No identification of that
actual error with the signed error-class term, no bridge dominating the
equation-(5.17) orbit, and no form of equation (5.33) is asserted here.
-/

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory
open scoped BigOperators

noncomputable section

universe u

/-! ## A finite-average domination lemma -/

/-- A pointwise bound on a fixed non-root relabeling orbit passes to the
normalized Remark-5.13 average.  The factorial denominator is strictly
positive, including when there are no non-root lines. -/
theorem remark513FixedCarrierOrbitAverage_abs_le
    (M : LabeledMolecule) (signed upper : LabeledMolecule → ℝ)
    (bound : ∀ permutation : NonrootLinePermutation M,
      |signed (M.relabelByNonrootPermutation permutation)| ≤
        upper (M.relabelByNonrootPermutation permutation)) :
    |remark513FixedCarrierOrbitAverage M signed| ≤
      remark513FixedCarrierOrbitAverage M upper := by
  unfold remark513FixedCarrierOrbitAverage remark513FixedCarrierOrbitSum
  have denominatorPositive :
      0 < (M.data.layers.nonrootLineNumber.factorial : ℝ) := by
    positivity
  rw [abs_div, abs_of_pos denominatorPositive]
  apply div_le_div_of_nonneg_right _ denominatorPositive.le
  calc
    |∑ permutation : NonrootLinePermutation M,
        signed (M.relabelByNonrootPermutation permutation)| ≤
        ∑ permutation : NonrootLinePermutation M,
          |signed (M.relabelByNonrootPermutation permutation)| := by
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ permutation : NonrootLinePermutation M,
          upper (M.relabelByNonrootPermutation permutation) := by
      exact Finset.sum_le_sum fun permutation _ ↦ bound permutation

/-- On Definition-5.11 error classes, an orbit-averaged term is dominated
by the direct quotient lift of a Definition-3.3 invariant upper term whenever
the representative inequality holds pointwise. -/
theorem
    definition511FErrorRemark513SubtypePointwiseAverage_abs_le_invariantLift
    {α : Type u} (parameters : Definition57Parameters) (ell s : ℕ)
    (signed upper : Definition57ExactFError parameters ell s → α → ℝ)
    (signedInvariant :
      Definition57ExactFErrorPointwisePhysicalInvariant signed)
    (upperInvariant :
      Definition57ExactFErrorPointwiseLabeledInvariant upper)
    (bound : ∀ parameter M, |signed M parameter| ≤ upper M parameter)
    (moleculeClass : Definition511FError parameters ell s)
    (parameter : α) :
    |definition511FErrorRemark513SubtypePointwiseAverage parameters ell s
        signed signedInvariant moleculeClass parameter| ≤
      definition511FErrorSubtypePointwiseInvariantLift parameters ell s
        upper upperInvariant moleculeClass parameter := by
  rw [← definition511FErrorRemark513SubtypePointwiseAverage_eq_invariantLift
    parameters ell s upper upperInvariant]
  refine Quotient.inductionOn moleculeClass ?_
  intro M
  let normalized :=
    definition57ExactFErrorRemark513NormalizedRepresentative
      parameters ell s M
  change
    |remark513FixedCarrierOrbitAverage normalized.1
        (fun N ↦ definition57ExactFErrorRemark513ExtendedPointwiseTerm
          parameters ell s signed N parameter)| ≤
      remark513FixedCarrierOrbitAverage normalized.1
        (fun N ↦ definition57ExactFErrorRemark513ExtendedPointwiseTerm
          parameters ell s upper N parameter)
  apply remark513FixedCarrierOrbitAverage_abs_le
  intro permutation
  let relabeled := definition57ExactFErrorRelabelByNonrootPermutation
    parameters ell s normalized permutation
  change
    |definition57ExactFErrorRemark513ExtendedPointwiseTerm parameters ell s
        signed relabeled.1 parameter| ≤
      definition57ExactFErrorRemark513ExtendedPointwiseTerm parameters ell s
        upper relabeled.1 parameter
  rw [definition57ExactFErrorRemark513ExtendedPointwiseTerm_coe,
    definition57ExactFErrorRemark513ExtendedPointwiseTerm_coe]
  exact bound parameter relabeled

/-! ## Representative-level equation-(5.32) domination -/

/-- Compatibility with the identity molecule-data isomorphism is exactly
equality of two normalized charts on the same molecule data. -/
theorem normalizedLineLabeling_eq_of_refl_compatible
    {data : MoleculeData}
    (sourceLabels targetLabels : NormalizedLineLabeling data.incidence)
    (compatible : (MoleculeDataIso.refl data).NormalizedLineLabelingCompatible
      sourceLabels targetLabels) :
    sourceLabels = targetLabels := by
  apply Equiv.ext
  intro line
  exact (compatible line).symm

/-- Equation (5.12), the Bochner-integral triangle inequality, and the common
positive epsilon prefactor give the exact signed-to-upper bound on one
representative.  The chart compatibility premise is stated through the
identity molecule-data isomorphism so no hidden chart identification is used.
-/
theorem definition57Equation532SignedTerm_abs_le_upperTerm
    {d ell : ℕ} {M : Definition57OneLayerMolecule ell}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (base : Definition57AssociatedTransportRealization
      d ell M epsilon tau)
    (equation512 : Definition57Equation512ForAssociatedTransport
      base (penrose M))
    (density : Definition57RealDensityEvolution d)
    (labels : NormalizedLineLabeling M.molecule.data.incidence)
    (chartCompatible :
      (MoleculeDataIso.refl M.molecule.data).NormalizedLineLabelingCompatible
        labels base.flow.dynamics.labels)
    (signedIntegrable : Definition57Equation532SignedIntegrable
      penrose M tau density labels)
    (upperIntegrable : Definition57Equation532UpperIntegrable base density)
    (hepsilon : 0 < epsilon)
    (root : MoleculeRootConfiguration d M.molecule.data) :
    |definition57Equation532SignedTerm penrose M epsilon tau density labels
        signedIntegrable root| ≤
      definition57Equation532UpperTerm base density upperIntegrable root := by
  have labelsEquality : labels = base.flow.dynamics.labels :=
    normalizedLineLabeling_eq_of_refl_compatible labels
      base.flow.dynamics.labels chartCompatible
  subst labels
  let signedIntegrand :
      MoleculeNonrootConfiguration d M.molecule.data → ℝ :=
    fun nonroot ↦
      penrose M (definition57Equation532Input density M tau)
        (assembleMoleculeConfiguration base.flow.dynamics.labels
          (root, nonroot))
  let upperIntegrand :
      MoleculeNonrootConfiguration d M.molecule.data → ℝ :=
    fun nonroot ↦
      base.unsignedOperator
        (fun zPrime ↦ |definition57Equation532Input density M tau zPrime|)
        (assembleMoleculeConfiguration base.flow.dynamics.labels
          (root, nonroot))
  have integralBound :
      |∫ nonroot : MoleculeNonrootConfiguration d M.molecule.data,
          signedIntegrand nonroot ∂volume| ≤
        ∫ nonroot : MoleculeNonrootConfiguration d M.molecule.data,
          upperIntegrand nonroot ∂volume := by
    have pointwiseBound : ∀ᵐ nonroot ∂volume,
        ‖signedIntegrand nonroot‖ ≤ upperIntegrand nonroot := by
      filter_upwards [] with nonroot
      simpa only [signedIntegrand, upperIntegrand, Real.norm_eq_abs] using
        equation512 (definition57Equation532Input density M tau)
          (assembleMoleculeConfiguration base.flow.dynamics.labels
            (root, nonroot))
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_of_norm_le (f := signedIntegrand)
        (upperIntegrable root) pointwiseBound)
  have factorPositive :
      0 < associatedIntegralEpsilonFactor d M.molecule.data epsilon :=
    associatedIntegralEpsilonFactor_pos hepsilon
  unfold definition57Equation532SignedTerm definition57Equation532UpperTerm
  rw [abs_mul, abs_of_pos factorPositive]
  exact mul_le_mul_of_nonneg_left integralBound factorPositive.le

/-! ## Exact error-representative bridge hypotheses -/

/-- Equation (5.12) for every exact error representative. -/
def Definition57ExactFErrorEquation532Equation512Family
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau) : Prop :=
  ∀ M, Definition57Equation512ForAssociatedTransport
    (realizations M)
    (penrose (definition57ExactFErrorToOneLayerMolecule
      parameters ell s M))

/-- The canonical signed chart agrees, in the explicit compatibility sense,
with every stored upper-realization chart. -/
def Definition57ExactFErrorEquation532CanonicalUpperChartCompatibleFamily
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau) : Prop :=
  ∀ M,
    (MoleculeDataIso.refl
      (definition57ExactFErrorToOneLayerMolecule
        parameters ell s M).molecule.data).NormalizedLineLabelingCompatible
      (MoleculeDataIso.canonicalNormalizedLineLabeling
        (definition57ExactFErrorToOneLayerMolecule
          parameters ell s M).molecule.data)
      (realizations M).flow.dynamics.labels

/-- On every normalized exact error representative, the literal physical
chart `j |-> j - 1` agrees, in the explicit compatibility sense, with the
chart stored by the corresponding upper realization. -/
def Definition57ExactFErrorEquation532PhysicalUpperChartCompatibleFamily
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau) : Prop :=
  ∀ (M : Definition57ExactFError parameters ell s)
    (normalized : Remark513NormalizedLabelSet M.1),
    (MoleculeDataIso.refl M.1.data).NormalizedLineLabelingCompatible
      (remark513PhysicalNormalizedLineLabeling M.1 normalized)
      (realizations M).flow.dynamics.labels

/-- The normalized physical-coordinate signed raw term is bounded by the
upper raw term on every exact error representative.  The non-normalized
branch is zero and uses nonnegativity of the upper term; the normalized
branch is the representative integral inequality above. -/
theorem
    definition57ExactFErrorEquation532PhysicalSignedRawTerm_abs_le_upperRawTerm
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    {epsilon : ℝ} (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (signedIntegrableFamily :
      Definition57ExactFErrorEquation532PhysicalSignedIntegrableFamily
        parameters s penrose tau density)
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau)
    (equation512 : Definition57ExactFErrorEquation532Equation512Family
      parameters s penrose realizations)
    (physicalChartCompatible :
      Definition57ExactFErrorEquation532PhysicalUpperChartCompatibleFamily
        parameters s realizations)
    (upperIntegrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d ell parameters s realizations density)
    (hepsilon : 0 < epsilon)
    (M : Definition57ExactFError parameters ell s)
    (z : PaperConfiguration d s) :
    |definition57ExactFErrorEquation532PhysicalSignedRawTerm parameters s
        penrose epsilon tau density signedIntegrableFamily M z| ≤
      definition57ExactFErrorEquation532UpperRawTerm parameters s
        realizations density upperIntegrableFamily M z := by
  classical
  by_cases normalized : Remark513NormalizedLabelSet M.1
  · rw [
      definition57ExactFErrorEquation532PhysicalSignedRawTerm_eq_of_normalized
        parameters s penrose epsilon tau density signedIntegrableFamily M
          normalized z,
      definition57Equation532PaperSignedTerm_eq]
    unfold definition57ExactFErrorEquation532UpperRawTerm
    unfold definition57Equation532PaperUpperTerm
    exact definition57Equation532SignedTerm_abs_le_upperTerm penrose
      (realizations M) (equation512 M) density
      (remark513PhysicalNormalizedLineLabeling M.1 normalized)
      (physicalChartCompatible M normalized)
      (signedIntegrableFamily M normalized) (upperIntegrableFamily M)
      hepsilon
      (remark513PaperConfigurationToMoleculeRoot M.1 s
        (definition57ExactFErrorToOneLayerMolecule_rootLabelSet_eq_Icc
          parameters ell s M) z)
  · rw [definition57ExactFErrorEquation532PhysicalSignedRawTerm_eq_zero
      parameters s penrose epsilon tau density signedIntegrableFamily M
        normalized z,
      abs_zero]
    exact definition57ExactFErrorEquation532UpperRawTerm_nonneg parameters s
      realizations density upperIntegrableFamily hepsilon M z

/-! ## Classwise signed-to-upper domination -/

/-- On every Definition-5.11 error class, the absolute value of the canonical
internal-coordinate signed Penrose average is bounded by the directly
descended upper term.  This is an equation-(5.12) comparison; it does not
identify the signed average with the actual recurrence error in equation
(5.33). -/
theorem definition511FErrorEquation532CanonicalSignedTerm_abs_le_upperTerm
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    {epsilon : ℝ} (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (signedIntegrableFamily :
      Definition57ExactFErrorEquation532CanonicalSignedIntegrableFamily
        parameters s penrose tau density)
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau)
    (equation512 : Definition57ExactFErrorEquation532Equation512Family
      parameters s penrose realizations)
    (canonicalChartCompatible :
      Definition57ExactFErrorEquation532CanonicalUpperChartCompatibleFamily
        parameters s realizations)
    (naturality : Definition57ExactFErrorEquation532UpperNaturalityFamily
      d ell parameters s realizations)
    (upperIntegrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d ell parameters s realizations density)
    (hepsilon : 0 < epsilon)
    (moleculeClass : Definition511FError parameters ell s)
    (z : PaperConfiguration d s) :
    |definition511FErrorEquation532CanonicalSignedTerm parameters s
        equation515 epsilon tau density densityInvariant
        signedIntegrableFamily moleculeClass z| ≤
      definition511FErrorEquation532UpperTerm parameters s realizations
        naturality density densityInvariant
        upperIntegrableFamily moleculeClass z := by
  apply
    definition511FErrorRemark513SubtypePointwiseAverage_abs_le_invariantLift
  intro parameter M
  exact definition57Equation532SignedTerm_abs_le_upperTerm penrose
    (realizations M)
    (equation512 M) density
    (MoleculeDataIso.canonicalNormalizedLineLabeling
      (definition57ExactFErrorToOneLayerMolecule
        parameters ell s M).molecule.data)
    (canonicalChartCompatible M) (signedIntegrableFamily M)
    (upperIntegrableFamily M) hepsilon
    (remark513PaperConfigurationToMoleculeRoot
      (definition57ExactFErrorToOneLayerMolecule
        parameters ell s M).molecule s
      (definition57ExactFErrorToOneLayerMolecule_rootLabelSet_eq_Icc
        parameters ell s M) parameter)

/-- The analogous classwise comparison for the literal normalized physical
chart `j |-> j - 1`.  The signed raw term is zero off the normalized branch,
as in `definition511FErrorEquation532PhysicalSignedTerm`.  This theorem still
does not identify that error-class signed term with the equation-(5.17) O1
orbit which produces the actual `Err` in equation (5.33). -/
theorem definition511FErrorEquation532PhysicalSignedTerm_abs_le_upperTerm
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    {epsilon : ℝ} (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (signedPhysicalChartCompatible :
      Definition57ExactFErrorEquation532PhysicalChartCompatibleFamily
        parameters ell s)
    (signedIntegrableFamily :
      Definition57ExactFErrorEquation532PhysicalSignedIntegrableFamily
        parameters s penrose tau density)
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau)
    (equation512 : Definition57ExactFErrorEquation532Equation512Family
      parameters s penrose realizations)
    (physicalUpperChartCompatible :
      Definition57ExactFErrorEquation532PhysicalUpperChartCompatibleFamily
        parameters s realizations)
    (naturality : Definition57ExactFErrorEquation532UpperNaturalityFamily
      d ell parameters s realizations)
    (upperIntegrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d ell parameters s realizations density)
    (hepsilon : 0 < epsilon)
    (moleculeClass : Definition511FError parameters ell s)
    (z : PaperConfiguration d s) :
    |definition511FErrorEquation532PhysicalSignedTerm parameters s
        equation515 epsilon tau density densityInvariant
        signedPhysicalChartCompatible signedIntegrableFamily moleculeClass z| ≤
      definition511FErrorEquation532UpperTerm parameters s realizations
        naturality density densityInvariant upperIntegrableFamily
        moleculeClass z := by
  apply
    definition511FErrorRemark513SubtypePointwiseAverage_abs_le_invariantLift
  intro parameter M
  exact
    definition57ExactFErrorEquation532PhysicalSignedRawTerm_abs_le_upperRawTerm
      parameters s penrose tau density signedIntegrableFamily realizations
      equation512 physicalUpperChartCompatible upperIntegrableFamily
      hepsilon M parameter

end

end Boltzmann.HardSphere
