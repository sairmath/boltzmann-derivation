module

public import Boltzmann.HardSphere.Proposition512Equation537PhysicalIntegratedSubsetNormalization
public import Boltzmann.HardSphere.Proposition512Equation538TailShift

/-!
# Class-first shifted reindexing of the integrated physical source

The conditional equation-(5.37) endpoint is a series over the ambient tail
number `n`.  At each `n`, its regular and actual-error branches are series
over Definition-5.11 classes.  This file supplies the analytic boundary
needed to switch those two infinite sums and then replaces the supported
range `|M|_p-s <= n` by the zero-based complementary-particle number

`n = (|M|_p-s) + k`.

The boundary contains the fixed-`n` integration and aggregate subset-
covariance inputs used in equation (5.37).  In addition, it requires global
summability of the norms of the two weighted `(n,class)` families.  Every
Fubini-style `tsum` interchange below is derived from those explicit norm
summability fields.  Unsupported ambient indices are removed only after
proving that the corresponding conditional class term is zero.

The shifted coefficient is exactly

`1 / (|M|_p-s)! * 1 / k!`.

The first inverse factorial remains in the summand as the Remark-5.13 orbit
normalization.  No Penrose factorization, subset-covariance construction,
complement-flow `L1` argument, equation-(5.32) identification, or orbit
equality is asserted here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open MeasureTheory
open scoped BigOperators

set_option maxHeartbeats 1000000

noncomputable section

/-! ## Shifted regular and actual-error class terms -/

/-- The supported regular equation-(5.37) class term after the exact change
of index `n = (|M|_p-s)+k`. -/
def definition538PhysicalRegularShiftedNormalizedIntegratedClassTerm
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
    (k : ℕ) : ℝ :=
  let q := definition537Definition511FParticleCount definition511Class - s
  (definition48InverseFactorialReal q *
      definition48InverseFactorialReal k) *
    definition537PhysicalRegularIntegratedSubsetSourceTerm
      data i family sources z (q + k) definition511Class
        (definition537PhysicalRegularNormalizedAdmissibleTailSubset
          (q + k) definition511Class (by omega))

/-- The actual equation-(5.17) error class term under the same honest lower-
bound shift. -/
def definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s)
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (k : ℕ) : ℝ :=
  let q :=
    definition537Definition511FErrorParticleCount definition511Class - s
  (definition48InverseFactorialReal q *
      definition48InverseFactorialReal k) *
    definition537PhysicalActualErrorIntegratedSubsetSourceTerm
      data i family sources z (q + k) definition511Class
        (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
          (q + k) definition511Class (by omega))

/-- Evaluation of the supported regular class term at the shifted ambient
index.  This theorem changes only the natural-number index and its factorial;
the complete normalized-subset aggregate is unchanged. -/
theorem definition537PhysicalRegularNormalizedIntegratedClassTerm_shifted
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
    (k : ℕ) :
    definition537PhysicalRegularNormalizedIntegratedClassTerm
        data i family sources z
          (definition537Definition511FParticleCount definition511Class - s + k)
          definition511Class =
      definition538PhysicalRegularShiftedNormalizedIntegratedClassTerm
        data i family sources z definition511Class k := by
  let q := definition537Definition511FParticleCount definition511Class - s
  have q_le : q ≤ q + k := by omega
  unfold definition537PhysicalRegularNormalizedIntegratedClassTerm
  rw [dite_eq_left q_le]
  unfold definition538PhysicalRegularShiftedNormalizedIntegratedClassTerm
  change
    (definition48InverseFactorialReal q *
        definition48InverseFactorialReal ((q + k) - q)) * _ =
      (definition48InverseFactorialReal q *
        definition48InverseFactorialReal k) * _
  rw [definition538_shifted_nonrootComplement]

/-- Shifted evaluation of the actual-error normalized class term. -/
theorem definition537PhysicalActualErrorNormalizedIntegratedClassTerm_shifted
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s)
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (k : ℕ) :
    definition537PhysicalActualErrorNormalizedIntegratedClassTerm
        data i family sources z
          (definition537Definition511FErrorParticleCount
            definition511Class - s + k)
          definition511Class =
      definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
        data i family sources z definition511Class k := by
  let q :=
    definition537Definition511FErrorParticleCount definition511Class - s
  have q_le : q ≤ q + k := by omega
  unfold definition537PhysicalActualErrorNormalizedIntegratedClassTerm
  rw [dite_eq_left q_le]
  unfold
    definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
  change
    (definition48InverseFactorialReal q *
        definition48InverseFactorialReal ((q + k) - q)) * _ =
      (definition48InverseFactorialReal q *
        definition48InverseFactorialReal k) * _
  rw [definition538_shifted_nonrootComplement]

/-! ## Global analytic and covariance boundary -/

/-- Exact global inputs needed to pass from the integrated equation-(5.36)
source series through equation (5.37) and then switch the two infinite sums
in equation (5.38).

The last two fields are norm summability on the complete product carriers.
They are deliberately stronger than separate rowwise summability and are the
precise hypotheses from which both orders of summation are derived. -/
structure Definition538PhysicalIntegratedNormalizedTailReindexingBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) : Prop where
  integration : ∀ n,
    Definition537PhysicalEquation536IntegralReindexingBoundary
      data i family sources z n
  regularCovariance : ∀ n,
    Definition537PhysicalRegularIntegratedSubsetCovarianceBoundary
      data i family sources z n
  actualErrorCovariance : ∀ n,
    Definition537PhysicalActualErrorIntegratedSubsetCovarianceBoundary
      data i family sources z n
  regular_product_norm_summable : Summable fun indexed :
      ℕ × Definition511F
        (parameters.definition57ParametersAt i) (i.1 + 1) s ↦
    ‖definition537PhysicalRegularNormalizedIntegratedClassTerm
      data i family sources z indexed.1 indexed.2‖
  actualError_product_norm_summable : Summable fun indexed :
      ℕ × Definition511FError
        (parameters.definition57ParametersAt i) (i.1 + 1) s ↦
    ‖definition537PhysicalActualErrorNormalizedIntegratedClassTerm
      data i family sources z indexed.1 indexed.2‖

namespace Definition538PhysicalIntegratedNormalizedTailReindexingBoundary

variable {d s : ℕ} {parameters : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters}
  {i : Fin parameters.L}
  {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
  {sources : Definition536Equation517PhysicalAmbientSourceFamily
    (s := s) data i family}
  {z : Boltzmann.Configuration d s}

/-- Genuine unconditional summability of the complete regular
`(ambient,class)` family. -/
theorem regular_product_summable
    (boundary : Definition538PhysicalIntegratedNormalizedTailReindexingBoundary
      data i family sources z) :
    Summable fun indexed : ℕ × Definition511F
        (parameters.definition57ParametersAt i) (i.1 + 1) s ↦
      definition537PhysicalRegularNormalizedIntegratedClassTerm
        data i family sources z indexed.1 indexed.2 :=
  boundary.regular_product_norm_summable.of_norm

/-- Genuine summability of the complete actual-error product family. -/
theorem actualError_product_summable
    (boundary : Definition538PhysicalIntegratedNormalizedTailReindexingBoundary
      data i family sources z) :
    Summable fun indexed : ℕ × Definition511FError
        (parameters.definition57ParametersAt i) (i.1 + 1) s ↦
      definition537PhysicalActualErrorNormalizedIntegratedClassTerm
        data i family sources z indexed.1 indexed.2 :=
  boundary.actualError_product_norm_summable.of_norm

/-- The regular series is genuinely summable with the ambient index outermost. -/
theorem regular_ambientFirst_summable
    (boundary : Definition538PhysicalIntegratedNormalizedTailReindexingBoundary
      data i family sources z) :
    Summable fun n : ℕ ↦
      ∑' definition511Class : Definition511F
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        definition537PhysicalRegularNormalizedIntegratedClassTerm
          data i family sources z n definition511Class :=
  boundary.regular_product_summable.prod

/-- The actual-error series is genuinely summable with `n` outermost. -/
theorem actualError_ambientFirst_summable
    (boundary : Definition538PhysicalIntegratedNormalizedTailReindexingBoundary
      data i family sources z) :
    Summable fun n : ℕ ↦
      ∑' definition511Class : Definition511FError
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        definition537PhysicalActualErrorNormalizedIntegratedClassTerm
          data i family sources z n definition511Class :=
  boundary.actualError_product_summable.prod

/-- For a fixed regular class, the unsupported prefix is identically zero,
so the complete ambient series is exactly its lower-bounded subtype series. -/
theorem regular_classSeries_eq_lowerBounded
    (_boundary : Definition538PhysicalIntegratedNormalizedTailReindexingBoundary
      data i family sources z)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s) :
    (∑' n : ℕ,
      definition537PhysicalRegularNormalizedIntegratedClassTerm
        data i family sources z n definition511Class) =
      ∑' n : {n : ℕ //
          definition537Definition511FParticleCount definition511Class - s ≤ n},
        definition537PhysicalRegularNormalizedIntegratedClassTerm
          data i family sources z n.1 definition511Class := by
  let term := fun n : ℕ ↦
    definition537PhysicalRegularNormalizedIntegratedClassTerm
      data i family sources z n definition511Class
  let q := definition537Definition511FParticleCount definition511Class - s
  have support_subset : Function.support term ⊆ {n : ℕ | q ≤ n} := by
    intro n nonzero
    by_contra not_le
    have q_not_le : ¬ q ≤ n := by simpa using not_le
    apply nonzero
    dsimp only [term]
    unfold definition537PhysicalRegularNormalizedIntegratedClassTerm
    rw [dite_eq_right q_not_le]
  exact (tsum_subtype_eq_of_support_subset support_subset).symm

/-- The actual-error unsupported prefix is removed by the same support
argument, not by a silent value convention. -/
theorem actualError_classSeries_eq_lowerBounded
    (_boundary : Definition538PhysicalIntegratedNormalizedTailReindexingBoundary
      data i family sources z)
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s) :
    (∑' n : ℕ,
      definition537PhysicalActualErrorNormalizedIntegratedClassTerm
        data i family sources z n definition511Class) =
      ∑' n : {n : ℕ //
          definition537Definition511FErrorParticleCount
            definition511Class - s ≤ n},
        definition537PhysicalActualErrorNormalizedIntegratedClassTerm
          data i family sources z n.1 definition511Class := by
  let term := fun n : ℕ ↦
    definition537PhysicalActualErrorNormalizedIntegratedClassTerm
      data i family sources z n definition511Class
  let q :=
    definition537Definition511FErrorParticleCount definition511Class - s
  have support_subset : Function.support term ⊆ {n : ℕ | q ≤ n} := by
    intro n nonzero
    by_contra not_le
    have q_not_le : ¬ q ≤ n := by simpa using not_le
    apply nonzero
    dsimp only [term]
    unfold definition537PhysicalActualErrorNormalizedIntegratedClassTerm
    rw [dite_eq_right q_not_le]
  exact (tsum_subtype_eq_of_support_subset support_subset).symm

/-- One fixed regular class is reindexed by the zero-based number `k` of
complementary particles. -/
theorem regular_classSeries_eq_shifted
    (boundary : Definition538PhysicalIntegratedNormalizedTailReindexingBoundary
      data i family sources z)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s) :
    (∑' n : ℕ,
      definition537PhysicalRegularNormalizedIntegratedClassTerm
        data i family sources z n definition511Class) =
      ∑' k : ℕ,
        definition538PhysicalRegularShiftedNormalizedIntegratedClassTerm
          data i family sources z definition511Class k := by
  let q := definition537Definition511FParticleCount definition511Class - s
  let term := fun n : ℕ ↦
    definition537PhysicalRegularNormalizedIntegratedClassTerm
      data i family sources z n definition511Class
  calc
    (∑' n : ℕ, term n) =
        ∑' n : {n : ℕ // q ≤ n}, term n.1 :=
      boundary.regular_classSeries_eq_lowerBounded definition511Class
    _ = ∑' k : ℕ, term (q + k) :=
      definition538_tsum_tailIndex q term
    _ = ∑' k : ℕ,
        definition538PhysicalRegularShiftedNormalizedIntegratedClassTerm
          data i family sources z definition511Class k := by
      apply tsum_congr
      intro k
      exact definition537PhysicalRegularNormalizedIntegratedClassTerm_shifted
        data i family sources z definition511Class k

/-- Fixed-class shifted reindexing for the actual-error branch. -/
theorem actualError_classSeries_eq_shifted
    (boundary : Definition538PhysicalIntegratedNormalizedTailReindexingBoundary
      data i family sources z)
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s) :
    (∑' n : ℕ,
      definition537PhysicalActualErrorNormalizedIntegratedClassTerm
        data i family sources z n definition511Class) =
      ∑' k : ℕ,
        definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
          data i family sources z definition511Class k := by
  let q :=
    definition537Definition511FErrorParticleCount definition511Class - s
  let term := fun n : ℕ ↦
    definition537PhysicalActualErrorNormalizedIntegratedClassTerm
      data i family sources z n definition511Class
  calc
    (∑' n : ℕ, term n) =
        ∑' n : {n : ℕ // q ≤ n}, term n.1 :=
      boundary.actualError_classSeries_eq_lowerBounded definition511Class
    _ = ∑' k : ℕ, term (q + k) :=
      definition538_tsum_tailIndex q term
    _ = ∑' k : ℕ,
        definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
          data i family sources z definition511Class k := by
      apply tsum_congr
      intro k
      exact
        definition537PhysicalActualErrorNormalizedIntegratedClassTerm_shifted
          data i family sources z definition511Class k

/-- For each fixed regular class, the shifted complementary-particle series
is genuinely summable.  This is transported from the corresponding factor of
the globally summable product family. -/
theorem regular_shiftedClass_summable
    (boundary : Definition538PhysicalIntegratedNormalizedTailReindexingBoundary
      data i family sources z)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s) :
    Summable fun k : ℕ ↦
      definition538PhysicalRegularShiftedNormalizedIntegratedClassTerm
        data i family sources z definition511Class k := by
  let q := definition537Definition511FParticleCount definition511Class - s
  let term := fun n : ℕ ↦
    definition537PhysicalRegularNormalizedIntegratedClassTerm
      data i family sources z n definition511Class
  have ambientSummable : Summable term :=
    boundary.regular_product_summable.prod_symm.prod_factor
      definition511Class
  have lowerBoundedSummable : Summable
      (fun n : {n : ℕ // q ≤ n} ↦ term n.1) :=
    ambientSummable.subtype (fun n ↦ q ≤ n)
  have shiftedSummable : Summable (fun k : ℕ ↦ term (q + k)) :=
    (definition538_summable_tailIndex_iff q term).1 lowerBoundedSummable
  exact shiftedSummable.congr fun k ↦
    definition537PhysicalRegularNormalizedIntegratedClassTerm_shifted
      data i family sources z definition511Class k

/-- Genuine fixed-class shifted summability for the actual-error branch. -/
theorem actualError_shiftedClass_summable
    (boundary : Definition538PhysicalIntegratedNormalizedTailReindexingBoundary
      data i family sources z)
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s) :
    Summable fun k : ℕ ↦
      definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
        data i family sources z definition511Class k := by
  let q :=
    definition537Definition511FErrorParticleCount definition511Class - s
  let term := fun n : ℕ ↦
    definition537PhysicalActualErrorNormalizedIntegratedClassTerm
      data i family sources z n definition511Class
  have ambientSummable : Summable term :=
    boundary.actualError_product_summable.prod_symm.prod_factor
      definition511Class
  have lowerBoundedSummable : Summable
      (fun n : {n : ℕ // q ≤ n} ↦ term n.1) :=
    ambientSummable.subtype (fun n ↦ q ≤ n)
  have shiftedSummable : Summable (fun k : ℕ ↦ term (q + k)) :=
    (definition538_summable_tailIndex_iff q term).1 lowerBoundedSummable
  exact shiftedSummable.congr fun k ↦
    definition537PhysicalActualErrorNormalizedIntegratedClassTerm_shifted
      data i family sources z definition511Class k

/-- The class-first shifted regular series is genuinely summable. -/
theorem regular_classFirstShifted_summable
    (boundary : Definition538PhysicalIntegratedNormalizedTailReindexingBoundary
      data i family sources z) :
    Summable fun definition511Class : Definition511F
        (parameters.definition57ParametersAt i) (i.1 + 1) s ↦
      ∑' k : ℕ,
        definition538PhysicalRegularShiftedNormalizedIntegratedClassTerm
          data i family sources z definition511Class k := by
  have classFirst : Summable fun definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s ↦
      ∑' n : ℕ,
        definition537PhysicalRegularNormalizedIntegratedClassTerm
          data i family sources z n definition511Class :=
    boundary.regular_product_summable.prod_symm.prod
  exact classFirst.congr fun definition511Class ↦
    boundary.regular_classSeries_eq_shifted definition511Class

/-- The class-first shifted actual-error series is genuinely summable. -/
theorem actualError_classFirstShifted_summable
    (boundary : Definition538PhysicalIntegratedNormalizedTailReindexingBoundary
      data i family sources z) :
    Summable fun definition511Class : Definition511FError
        (parameters.definition57ParametersAt i) (i.1 + 1) s ↦
      ∑' k : ℕ,
        definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
          data i family sources z definition511Class k := by
  have classFirst : Summable fun definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s ↦
      ∑' n : ℕ,
        definition537PhysicalActualErrorNormalizedIntegratedClassTerm
          data i family sources z n definition511Class :=
    boundary.actualError_product_summable.prod_symm.prod
  exact classFirst.congr fun definition511Class ↦
    boundary.actualError_classSeries_eq_shifted definition511Class

/-- Exact equation-(5.38) change of order for the regular branch. -/
theorem regular_ambientFirst_eq_classFirstShifted
    (boundary : Definition538PhysicalIntegratedNormalizedTailReindexingBoundary
      data i family sources z) :
    (∑' n : ℕ,
      ∑' definition511Class : Definition511F
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        definition537PhysicalRegularNormalizedIntegratedClassTerm
          data i family sources z n definition511Class) =
      ∑' definition511Class : Definition511F
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        ∑' k : ℕ,
          definition538PhysicalRegularShiftedNormalizedIntegratedClassTerm
            data i family sources z definition511Class k := by
  calc
    (∑' n : ℕ,
      ∑' definition511Class : Definition511F
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        definition537PhysicalRegularNormalizedIntegratedClassTerm
          data i family sources z n definition511Class) =
        ∑' definition511Class : Definition511F
            (parameters.definition57ParametersAt i) (i.1 + 1) s,
          ∑' n : ℕ,
            definition537PhysicalRegularNormalizedIntegratedClassTerm
              data i family sources z n definition511Class :=
      boundary.regular_product_summable.tsum_comm.symm
    _ = ∑' definition511Class,
        ∑' k : ℕ,
          definition538PhysicalRegularShiftedNormalizedIntegratedClassTerm
            data i family sources z definition511Class k := by
      apply tsum_congr
      intro definition511Class
      exact boundary.regular_classSeries_eq_shifted definition511Class

/-- Exact equation-(5.38) change of order for the actual source error. -/
theorem actualError_ambientFirst_eq_classFirstShifted
    (boundary : Definition538PhysicalIntegratedNormalizedTailReindexingBoundary
      data i family sources z) :
    (∑' n : ℕ,
      ∑' definition511Class : Definition511FError
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        definition537PhysicalActualErrorNormalizedIntegratedClassTerm
          data i family sources z n definition511Class) =
      ∑' definition511Class : Definition511FError
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        ∑' k : ℕ,
          definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
            data i family sources z definition511Class k := by
  calc
    (∑' n : ℕ,
      ∑' definition511Class : Definition511FError
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        definition537PhysicalActualErrorNormalizedIntegratedClassTerm
          data i family sources z n definition511Class) =
        ∑' definition511Class : Definition511FError
            (parameters.definition57ParametersAt i) (i.1 + 1) s,
          ∑' n : ℕ,
            definition537PhysicalActualErrorNormalizedIntegratedClassTerm
              data i family sources z n definition511Class :=
      boundary.actualError_product_summable.tsum_comm.symm
    _ = ∑' definition511Class,
        ∑' k : ℕ,
          definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
            data i family sources z definition511Class k := by
      apply tsum_congr
      intro definition511Class
      exact boundary.actualError_classSeries_eq_shifted definition511Class

/-! ## Complete source and current-layer equations -/

/-- The complete physical equation-(5.36) source series, after the conditional
equation-(5.37) normalization, is exactly the class-first shifted regular
series plus the class-first shifted actual-error series. -/
theorem sourceCorrelationSeries_eq_classFirstShifted
    (boundary : Definition538PhysicalIntegratedNormalizedTailReindexingBoundary
      data i family sources z) :
    (∑' n : ℕ,
      definition537PhysicalEquation517SourceCorrelationSummand
        data i family sources z n) =
      (∑' definition511Class : Definition511F
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        ∑' k : ℕ,
          definition538PhysicalRegularShiftedNormalizedIntegratedClassTerm
            data i family sources z definition511Class k) +
      ∑' definition511Class : Definition511FError
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        ∑' k : ℕ,
          definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
            data i family sources z definition511Class k := by
  calc
    (∑' n : ℕ,
      definition537PhysicalEquation517SourceCorrelationSummand
        data i family sources z n) =
        ∑' n : ℕ,
          definition537PhysicalEquation517NormalizedIntegratedSourceCorrelationSummand
            data i family sources z n := by
      apply tsum_congr
      intro n
      exact definition537PhysicalEquation517SourceCorrelationSummand_eq_normalized
        data i family sources z n (boundary.integration n)
          (boundary.regularCovariance n)
          (boundary.actualErrorCovariance n)
    _ = (∑' n : ℕ,
          ∑' definition511Class : Definition511F
              (parameters.definition57ParametersAt i) (i.1 + 1) s,
            definition537PhysicalRegularNormalizedIntegratedClassTerm
              data i family sources z n definition511Class) +
        ∑' n : ℕ,
          ∑' definition511Class : Definition511FError
              (parameters.definition57ParametersAt i) (i.1 + 1) s,
            definition537PhysicalActualErrorNormalizedIntegratedClassTerm
              data i family sources z n definition511Class := by
      unfold
        definition537PhysicalEquation517NormalizedIntegratedSourceCorrelationSummand
      exact boundary.regular_ambientFirst_summable.tsum_add
        boundary.actualError_ambientFirst_summable
    _ = _ := by
      rw [boundary.regular_ambientFirst_eq_classFirstShifted,
        boundary.actualError_ambientFirst_eq_classFirstShifted]

/-- Equation (5.35) through the class-first, shifted equation-(5.38) source
form.  The unique exterior factor `epsilon^(s(d-1))` is unchanged. -/
theorem currentLayerCorrelation_eq_classFirstShifted
    (boundary : Definition538PhysicalIntegratedNormalizedTailReindexingBoundary
      data i family sources z)
    (decomposition : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data decomposition)
    (positiveSigned : Definition48GrandCanonicalPositiveSignedCompatibility
      data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data) :
    definition48TruncatedCorrelation data decomposition analytic
        (definition48CurrentLayerOfFin i) s z =
      parameters.epsilon ^ (s * (d - 1)) *
        ((∑' definition511Class : Definition511F
            (parameters.definition57ParametersAt i) (i.1 + 1) s,
          ∑' k : ℕ,
            definition538PhysicalRegularShiftedNormalizedIntegratedClassTerm
              data i family sources z definition511Class k) +
        ∑' definition511Class : Definition511FError
            (parameters.definition57ParametersAt i) (i.1 + 1) s,
          ∑' k : ℕ,
            definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
              data i family sources z definition511Class k) := by
  rw [definition537_currentLayerCorrelation_eq_physicalEquation517SourceSeries
    data decomposition analytic positiveSigned realBoundary i family sources z]
  rw [boundary.sourceCorrelationSeries_eq_classFirstShifted]

end Definition538PhysicalIntegratedNormalizedTailReindexingBoundary

end

end Boltzmann.HardSphere
