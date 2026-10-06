module

public import Boltzmann.Estimates.Proposition518Equation580IntegratedCardinality
public import Boltzmann.Statistical.GrandCanonicalNonoverlapRepresentation

/-!
# Empty retained-set branch of the equation-(5.80) candidate

Equation (5.80) on printed page 55 isolates a finite candidate over subsets
of the tail labels.  When the retained set `H1` is empty, the exact candidate
subset sum is one.  Consequently its integrated version is precisely the
product-density integral over the hard-sphere nonoverlap domain.  Combining
that representation with the grand-canonical sector formula and the
partition normalization from Definition 1.3, equation (1.8), shows that the
complete grand-canonical weighted candidate series is exactly one.

The pointwise and integrated identities hold for arbitrary `d`, `s`, `n`,
and `epsilon`; in particular they retain the `n = 0` sector and require no
positivity or smallness assumption.  The normalized-series identity requires
`0 < epsilon` and a normalized `OneParticleProbabilityDensity`, exactly as
needed by the activity representation and partition-function cancellation.
The paper configuration remains an explicit argument even though an empty
retained set makes its coordinates irrelevant to this candidate.

This is the exact empty branch of the library's auxiliary equation-(5.80)
candidate, not a repair of the printed `k = 0` factorial-tail step near
equation (5.82) on page 56.  It proves no factorial-tail inequality or
smallness threshold.  It also does not identify the candidate with the full
integrand in (5.79) or with `f_A(0)`, supply the external retained factor,
Penrose or forest expansion, cumulant, signs, or pointwise-to-correlation
bridge, prove Proposition 5.18, or establish the zero-time correlation bound.
The formal identities include dimensions outside the paper's range, but make
no geometric or all-dimensional analytic claim.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Molecule Boltzmann.Statistical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false

/-- With no retained labels, the exact finite equation-(5.80) candidate
subset sum is one. -/
theorem equation580PaperCandidateSubsetSum_eq_one_of_empty
    {d s n : ℕ} (H1 : PaperLabelSubset s) (hH1 : H1.1 = ∅)
    (z : PaperConfiguration d s) (zTail : Boltzmann.Configuration d n)
    (epsilon : ℝ) :
    equation580PaperCandidateSubsetSum H1 z zTail epsilon = 1 := by
  rw [equation580PaperCandidateSubsetSum_eq]
  simp [hH1, Finset.sum_powerset_apply_card]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro m hm hm0
    simp [hm0]
  · simp

/-- With no retained labels, the integrated equation-(5.80) candidate is
exactly the residual nonoverlap-sector product-density integral. -/
theorem equation580PaperCandidateIntegral_eq_lintegral_nonoverlap_of_empty
    {d s n : ℕ} (H1 : PaperLabelSubset s) (hH1 : H1.1 = ∅)
    (z : PaperConfiguration d s) (epsilon : ℝ)
    (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) :
    equation580PaperCandidateIntegral (n := n) H1 z epsilon f₀ =
      ∫⁻ zTail : Boltzmann.Configuration d n in
          Boltzmann.nonoverlapSet d n epsilon,
        productDensity f₀ zTail ∂volume := by
  unfold equation580PaperCandidateIntegral
  simp_rw [equation580PaperCandidateSubsetSum_eq_one_of_empty
    H1 hH1 z]
  simp

/-- For positive diameter and normalized initial density, the complete
grand-canonical weighted empty-retained-set candidate series is one. -/
theorem grandCanonicalWeightedEquation580PaperCandidateSeries_eq_one_of_empty
    {d s : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (f₀ : OneParticleProbabilityDensity d)
    (H1 : PaperLabelSubset s) (hH1 : H1.1 = ∅)
    (z : PaperConfiguration d s) :
    (grandCanonicalPartitionFunction d epsilon f₀)⁻¹ *
        (∑' n : ℕ,
          inverseFactorial n *
            (boltzmannGradActivity d epsilon ^ n *
              equation580PaperCandidateIntegral
                (n := n) H1 z epsilon (fun w ↦ f₀ w))) = 1 := by
  rw [← inv_mul_tsum_partitionSectorTerm_eq_one hepsilon f₀]
  congr 1
  apply tsum_congr
  intro n
  rw [partitionSectorTerm_eq_activity_mul_lintegral_nonoverlapSet
    d hepsilon (fun w ↦ f₀ w) n]
  rw [equation580PaperCandidateIntegral_eq_lintegral_nonoverlap_of_empty
    H1 hH1 z epsilon (fun w ↦ f₀ w)]
  ac_rfl

end

end Boltzmann.Estimates
