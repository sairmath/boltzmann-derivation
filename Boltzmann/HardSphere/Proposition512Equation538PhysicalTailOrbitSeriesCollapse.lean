module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalTailOrbitCovarianceBoundary

/-!
# Finite-orbit series collapse after equation (5.38)

For every shifted tail index `k`, the physical orbit covariance boundary
writes the complete fixed-ambient contribution as a finite sum over the
non-root permutations of the chosen normalized Definition-5.11
representative.  This file carries that identity through the genuine
infinite `k`-series and exchanges the finite permutation sum with the
convergent tail series.

The resulting expression is a finite family of per-permutation `k`-series,
each with the exact coefficient

`(1 / (|M|_p-s)!) * (1 / k!)`.

This is the correct intermediate carrier before identifying each
permutation series and its non-root integral with one post-L1 orbit term.
No class-level aggregate is copied once per permutation.  The convergence,
covariance, and faithfulness data remain explicit, and the signed exact-error
branch is not an actual or upper error statement.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

set_option maxHeartbeats 1000000

noncomputable section

/-! ## Finite/infinite sum exchange -/

private theorem summable_finset_sum
    {ι κ : Type*}
    (term : ι → κ → ℝ)
    (summable : ∀ index, Summable (term index))
    (indices : Finset ι) :
    Summable (fun k ↦ ∑ index ∈ indices, term index k) := by
  classical
  induction indices using Finset.induction_on with
  | empty => simp
  | @insert index indices not_mem inductionHypothesis =>
      simpa [Finset.sum_insert not_mem] using
        (summable index).add inductionHypothesis

private theorem summable_fintype_sum
    {ι κ : Type*} [Fintype ι]
    (term : ι → κ → ℝ)
    (summable : ∀ index, Summable (term index)) :
    Summable (fun k ↦ ∑ index, term index k) := by
  simpa using summable_finset_sum term summable Finset.univ

private theorem tsum_fintype_sum_eq_sum_tsum
    {ι κ : Type*} [Fintype ι]
    (term : ι → κ → ℝ)
    (summable : ∀ index, Summable (term index)) :
    (∑' k, ∑ index, term index k) =
      ∑ index, ∑' k, term index k := by
  classical
  have exchange : ∀ indices : Finset ι,
      (∑' k, ∑ index ∈ indices, term index k) =
        ∑ index ∈ indices, ∑' k, term index k := by
    intro indices
    induction indices using Finset.induction_on with
    | empty => simp
    | @insert index indices not_mem inductionHypothesis =>
        calc
          (∑' k, ∑ item ∈ insert index indices, term item k) =
              ∑' k, (term index k +
                ∑ item ∈ indices, term item k) := by
            apply tsum_congr
            intro k
            rw [Finset.sum_insert not_mem]
          _ = (∑' k, term index k) +
              ∑' k, ∑ item ∈ indices, term item k :=
            (summable index).tsum_add
              (summable_finset_sum term summable indices)
          _ = ∑ item ∈ insert index indices, ∑' k, term item k := by
            rw [inductionHypothesis, Finset.sum_insert not_mem]
  simpa using exchange Finset.univ

/-! ## Regular orbit series -/

/-- Exact data for turning the complete regular collapsed tail series into
finite per-permutation tail series. -/
structure Definition538PhysicalRegularTailOrbitSeriesCollapseData
    {d s : ℕ} {parameters48 : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters48)
    (i : Fin parameters48.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (definition511Class : Definition511F
      (parameters48.definition57ParametersAt i) (i.1 + 1) s)
    (configurations : Definition538PhysicalRegularRetainedConfigurationFamily
      (d := d) i definition511Class) where
  /-- Analytic convergence of the original physical collapsed series. -/
  collapsedBoundary : Definition538PhysicalRegularCollapsedTailBoundary
    data i penrose definition511Class configurations
  /-- Exact finite orbit covariance at every shifted tail index. -/
  covariance : ∀ k,
    Definition538PhysicalRegularTailOrbitCovarianceBoundaryData
      data i penrose definition511Class configurations k
  /-- Every fixed permutation gives a genuine factorial tail series. -/
  orbit_summable : ∀ permutation : NonrootLinePermutation
      (definition511FRemark513ChosenNormalizedRepresentative
        (parameters48.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1,
    Summable fun k ↦
      definition48InverseFactorialReal
          (definition537Definition511FParticleCount definition511Class - s) *
        (definition48InverseFactorialReal k *
          (covariance k).orbitValue permutation)

namespace Definition538PhysicalRegularTailOrbitSeriesCollapseData

variable {d s : ℕ} {parameters48 : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters48}
  {i : Fin parameters48.L}
  {penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1)}
  {definition511Class : Definition511F
    (parameters48.definition57ParametersAt i) (i.1 + 1) s}
  {configurations : Definition538PhysicalRegularRetainedConfigurationFamily
    (d := d) i definition511Class}

/-- One regular permutation-resolved shifted tail summand. -/
def orbitSeriesSummand
    (boundary : Definition538PhysicalRegularTailOrbitSeriesCollapseData
      data i penrose definition511Class configurations)
    (permutation : NonrootLinePermutation
      (definition511FRemark513ChosenNormalizedRepresentative
        (parameters48.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1)
    (k : ℕ) : ℝ :=
  definition48InverseFactorialReal
      (definition537Definition511FParticleCount definition511Class - s) *
    (definition48InverseFactorialReal k *
      (boundary.covariance k).orbitValue permutation)

/-- Each shifted fixed-ambient term is exactly its finite permutation sum. -/
theorem shiftedFixedAmbient_eq_orbitSum
    (boundary : Definition538PhysicalRegularTailOrbitSeriesCollapseData
      data i penrose definition511Class configurations)
    (k : ℕ) :
    definition538PhysicalRegularCollapsedFixedAmbientTerm data i penrose
        definition511Class configurations
        (definition537Definition511FParticleCount definition511Class - s + k) =
      ∑ permutation, boundary.orbitSeriesSummand permutation k := by
  exact (boundary.covariance k).fixedAmbient_eq_permutationAverage

/-- The finite permutation sum is a genuine shifted tail series. -/
theorem orbitSum_summable
    (boundary : Definition538PhysicalRegularTailOrbitSeriesCollapseData
      data i penrose definition511Class configurations) :
    Summable fun k ↦ ∑ permutation, boundary.orbitSeriesSummand permutation k :=
  summable_fintype_sum boundary.orbitSeriesSummand boundary.orbit_summable

/-- The full regular collapsed tail series is the finite sum of genuine
per-permutation factorial tail series. -/
theorem fullCollapsedTailSeries_eq_sum_orbitSeries
    (boundary : Definition538PhysicalRegularTailOrbitSeriesCollapseData
      data i penrose definition511Class configurations) :
    (∑' n,
      definition538PhysicalRegularCollapsedFixedAmbientTerm data i penrose
        definition511Class configurations n) =
      ∑ permutation, ∑' k, boundary.orbitSeriesSummand permutation k := by
  calc
    _ = ∑' k,
        definition538PhysicalRegularCollapsedFixedAmbientTerm data i penrose
          definition511Class configurations
          (definition537Definition511FParticleCount definition511Class - s +
            k) := boundary.collapsedBoundary.tsum_fixedAmbient_eq_shifted
    _ = ∑' k, ∑ permutation,
          boundary.orbitSeriesSummand permutation k := by
      apply tsum_congr
      exact boundary.shiftedFixedAmbient_eq_orbitSum
    _ = ∑ permutation, ∑' k,
          boundary.orbitSeriesSummand permutation k :=
      tsum_fintype_sum_eq_sum_tsum boundary.orbitSeriesSummand
        boundary.orbit_summable

end Definition538PhysicalRegularTailOrbitSeriesCollapseData

/-! ## Signed exact-error orbit series -/

/-- Signed exact-error analogue of the finite orbit series data.  It does
not model the actual equation-(5.17) `O1` residual. -/
structure Definition538PhysicalErrorTailOrbitSeriesCollapseData
    {d s : ℕ} {parameters48 : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters48)
    (i : Fin parameters48.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (definition511Class : Definition511FError
      (parameters48.definition57ParametersAt i) (i.1 + 1) s)
    (configurations : Definition538PhysicalErrorRetainedConfigurationFamily
      (d := d) i definition511Class) where
  collapsedBoundary : Definition538PhysicalErrorCollapsedTailBoundary
    data i penrose definition511Class configurations
  covariance : ∀ k,
    Definition538PhysicalErrorTailOrbitCovarianceBoundaryData
      data i penrose definition511Class configurations k
  orbit_summable : ∀ permutation : NonrootLinePermutation
      (definition511FErrorRemark513ChosenNormalizedRepresentative
        (parameters48.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1,
    Summable fun k ↦
      definition48InverseFactorialReal
          (definition537Definition511FErrorParticleCount definition511Class - s) *
        (definition48InverseFactorialReal k *
          (covariance k).orbitValue permutation)

namespace Definition538PhysicalErrorTailOrbitSeriesCollapseData

variable {d s : ℕ} {parameters48 : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters48}
  {i : Fin parameters48.L}
  {penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1)}
  {definition511Class : Definition511FError
    (parameters48.definition57ParametersAt i) (i.1 + 1) s}
  {configurations : Definition538PhysicalErrorRetainedConfigurationFamily
    (d := d) i definition511Class}

/-- One permutation-resolved signed exact-error shifted tail summand. -/
def orbitSeriesSummand
    (boundary : Definition538PhysicalErrorTailOrbitSeriesCollapseData
      data i penrose definition511Class configurations)
    (permutation : NonrootLinePermutation
      (definition511FErrorRemark513ChosenNormalizedRepresentative
        (parameters48.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1)
    (k : ℕ) : ℝ :=
  definition48InverseFactorialReal
      (definition537Definition511FErrorParticleCount definition511Class - s) *
    (definition48InverseFactorialReal k *
      (boundary.covariance k).orbitValue permutation)

/-- Each signed exact-error shifted term is its finite permutation sum. -/
theorem shiftedFixedAmbient_eq_orbitSum
    (boundary : Definition538PhysicalErrorTailOrbitSeriesCollapseData
      data i penrose definition511Class configurations)
    (k : ℕ) :
    definition538PhysicalErrorCollapsedFixedAmbientTerm data i penrose
        definition511Class configurations
        (definition537Definition511FErrorParticleCount definition511Class - s +
          k) =
      ∑ permutation, boundary.orbitSeriesSummand permutation k := by
  exact (boundary.covariance k).fixedAmbient_eq_permutationAverage

/-- The signed exact-error finite permutation sum is genuinely summable in
the shifted tail index. -/
theorem orbitSum_summable
    (boundary : Definition538PhysicalErrorTailOrbitSeriesCollapseData
      data i penrose definition511Class configurations) :
    Summable fun k ↦ ∑ permutation, boundary.orbitSeriesSummand permutation k :=
  summable_fintype_sum boundary.orbitSeriesSummand boundary.orbit_summable

/-- The complete signed exact-error collapsed series is the finite family of
per-permutation tail series.  It remains an auxiliary signed statement. -/
theorem fullCollapsedTailSeries_eq_sum_orbitSeries
    (boundary : Definition538PhysicalErrorTailOrbitSeriesCollapseData
      data i penrose definition511Class configurations) :
    (∑' n,
      definition538PhysicalErrorCollapsedFixedAmbientTerm data i penrose
        definition511Class configurations n) =
      ∑ permutation, ∑' k, boundary.orbitSeriesSummand permutation k := by
  calc
    _ = ∑' k,
        definition538PhysicalErrorCollapsedFixedAmbientTerm data i penrose
          definition511Class configurations
          (definition537Definition511FErrorParticleCount definition511Class - s +
            k) := boundary.collapsedBoundary.tsum_fixedAmbient_eq_shifted
    _ = ∑' k, ∑ permutation,
          boundary.orbitSeriesSummand permutation k := by
      apply tsum_congr
      exact boundary.shiftedFixedAmbient_eq_orbitSum
    _ = ∑ permutation, ∑' k,
          boundary.orbitSeriesSummand permutation k :=
      tsum_fintype_sum_eq_sum_tsum boundary.orbitSeriesSummand
        boundary.orbit_summable

end Definition538PhysicalErrorTailOrbitSeriesCollapseData

end

end Boltzmann.HardSphere
