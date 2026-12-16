module

public import Boltzmann.HardSphere.Section15FiniteCorrelation
public import Boltzmann.Molecule.IntegrableBranchSeries

/-!
# Summable actual signed-error correlation tails

Source: equations (4.17)--(4.18) and the bad-mass step before (5.98).
Only weighted summability of the genuine layer bad masses is supplied.
Integrability and almost-everywhere absolute summability of the actual
signed-error tails follow from the finite estimate. No convergence of the
separate E and causal correlation series is inferred from convergence of
their difference. The separate endpoint series require an independent
initial-series argument. This is an actual signed-density analytic transfer,
not a molecular majorant or a proof of equation (3.20).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open MeasureTheory Filter
open scoped NNReal Topology
noncomputable section

variable {d : ℕ} {parameters : Definition48Parameters} (hd : 0 < d)
  (sector : ∀ N : ℕ, Section15FiniteAELayerDynamics d N parameters)
  (initial : ∀ N : ℕ, Definition48IntegrableSectorDensity d N)

/-- The literal nth tail summand, including the original epsilon scale. -/
def section15ActualErrorCorrelationTerm (s n : ℕ) : Configuration d s → ℝ :=
  section15ActualErrorCorrelationPartial hd sector initial s {n}

/-- The numerical weighted mass is exactly the original 1/n! times the
sum of genuine previous-density masses on the actual bad-word domains. -/
def section15ActualWeightedTailBadMass (s n : ℕ) : ℝ :=
  definition48InverseFactorialReal n * ∑ i : Fin parameters.L,
    ∫ point in (sector (s + n)).layerBadDomain i,
      |(sector (s + n)).orderedDensity hd (initial (s + n))
        (definition48PreviousLayerOfFin i) point|

/-- The literal series of actual signed error tails. Theorems below
derive genuine AE convergence from weighted bad-mass summability. -/
def section15ActualErrorCorrelation (s : ℕ) (head : Configuration d s) : ℝ :=
  ∑' n : ℕ, section15ActualErrorCorrelationTerm hd sector initial s n head

private theorem term_integrable (s n : ℕ) :
    Integrable (section15ActualErrorCorrelationTerm hd sector initial s n) :=
  section15ActualErrorCorrelationPartial_integrable hd sector initial s {n}

private theorem term_bound (s n : ℕ) :
    (∫ head, ‖section15ActualErrorCorrelationTerm hd sector initial s n head‖) ≤
      (2 * parameters.epsilon ^ (s * (d - 1))) *
        section15ActualWeightedTailBadMass hd sector initial s n := by
  simpa only [section15ActualErrorCorrelationTerm, Real.norm_eq_abs,
    Finset.sum_singleton, section15ActualWeightedTailBadMass] using
    section15ActualErrorCorrelationPartial_integral_abs_le_badMass hd sector initial s {n}

/-- Numerical summability of original weighted bad masses derives
summability of the actual tail terms' L1 norms. -/
theorem section15ActualErrorCorrelationTerm_summable_integral_norm (s : ℕ)
    (summable : Summable (section15ActualWeightedTailBadMass hd sector initial s)) :
    Summable (fun n : ℕ => ∫ head, ‖section15ActualErrorCorrelationTerm hd sector initial s n head‖) :=
  Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    (term_bound hd sector initial s) (summable.mul_left _)

/-- Actual AE absolute convergence, integrability of the literal signed
series, and the source-normalized bad-mass bound all follow internally. -/
theorem section15ActualErrorCorrelation_summable_spec (s : ℕ)
    (summable : Summable (section15ActualWeightedTailBadMass hd sector initial s)) :
    (∀ᵐ head : Configuration d s, Summable
      (fun n : ℕ => ‖section15ActualErrorCorrelationTerm hd sector initial s n head‖)) ∧
    Integrable (section15ActualErrorCorrelation hd sector initial s) ∧
    (∫ head, |section15ActualErrorCorrelation hd sector initial s head|) ≤
      2 * parameters.epsilon ^ (s * (d - 1)) *
        ∑' n : ℕ, section15ActualWeightedTailBadMass hd sector initial s n := by
  have norms := section15ActualErrorCorrelationTerm_summable_integral_norm hd sector initial s summable
  obtain ⟨pointwise, integrable, _⟩ :=
    Molecule.ae_summable_norm_and_integrable_tsum_of_integral_norm volume
      (section15ActualErrorCorrelationTerm hd sector initial s)
      (term_integrable hd sector initial s) norms
  have absNorms : Summable (fun n : ℕ => ∫ head,
      ‖‖section15ActualErrorCorrelationTerm hd sector initial s n head‖‖) := by
    simpa only [norm_norm] using norms
  obtain ⟨_, normIntegrable, normIntegral⟩ :=
    Molecule.ae_summable_norm_and_integrable_tsum_of_integral_norm volume
      (fun n head => ‖section15ActualErrorCorrelationTerm hd sector initial s n head‖)
      (fun n => (term_integrable hd sector initial s n).norm) absNorms
  refine ⟨pointwise, integrable, ?_⟩
  calc
    _ ≤ ∫ head : Configuration d s,
        ∑' n : ℕ, ‖section15ActualErrorCorrelationTerm hd sector initial s n head‖ := by
      apply integral_mono_ae integrable.abs normIntegrable
      filter_upwards [pointwise] with head converges
      exact (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm converges)
    _ = ∑' n : ℕ, ∫ head : Configuration d s,
        ‖section15ActualErrorCorrelationTerm hd sector initial s n head‖ := normIntegral
    _ ≤ ∑' n : ℕ, (2 * parameters.epsilon ^ (s * (d - 1))) *
        section15ActualWeightedTailBadMass hd sector initial s n :=
      Summable.tsum_le_tsum (term_bound hd sector initial s) norms (summable.mul_left _)
    _ = _ := tsum_mul_left

private theorem partial_eq_sum (s : ℕ) (tails : Finset ℕ) (head : Configuration d s) :
    section15ActualErrorCorrelationPartial hd sector initial s tails head =
      ∑ n ∈ tails, section15ActualErrorCorrelationTerm hd sector initial s n head := by
  simp only [section15ActualErrorCorrelationTerm, section15ActualErrorCorrelationPartial,
    section15FiniteSignedCorrelation, Finset.sum_singleton, Finset.mul_sum]

/-- The same literal finite partials converge to the genuine signed series
in L1, not merely through their scalar integrals. -/
theorem section15ActualErrorCorrelationPartial_tendsto_L1 (s : ℕ)
    (summable : Summable (section15ActualWeightedTailBadMass hd sector initial s)) :
    Tendsto (fun cutoff : ℕ => ∫ head : Configuration d s,
      |section15ActualErrorCorrelationPartial hd sector initial s (Finset.range cutoff) head -
        section15ActualErrorCorrelation hd sector initial s head|) atTop (𝓝 0) := by
  have norms := section15ActualErrorCorrelationTerm_summable_integral_norm hd sector initial s summable
  obtain ⟨pointwise, integrable, _⟩ :=
    section15ActualErrorCorrelation_summable_spec hd sector initial s summable
  have absNorms : Summable (fun n : ℕ => ∫ head,
      ‖‖section15ActualErrorCorrelationTerm hd sector initial s n head‖‖) := by
    simpa only [norm_norm] using norms
  obtain ⟨_, normIntegrable, _⟩ :=
    Molecule.ae_summable_norm_and_integrable_tsum_of_integral_norm volume
      (fun n head => ‖section15ActualErrorCorrelationTerm hd sector initial s n head‖)
      (fun n => (term_integrable hd sector initial s n).norm) absNorms
  have converges := tendsto_integral_of_dominated_convergence
    (fun head : Configuration d s => 2 * ∑' n : ℕ,
      ‖section15ActualErrorCorrelationTerm hd sector initial s n head‖)
    (F := fun cutoff head =>
      |section15ActualErrorCorrelationPartial hd sector initial s (Finset.range cutoff) head -
        section15ActualErrorCorrelation hd sector initial s head|)
    (f := fun _ => (0 : ℝ))
    (fun cutoff => ((section15ActualErrorCorrelationPartial_integrable hd sector initial s
      (Finset.range cutoff)).sub integrable).abs.aestronglyMeasurable)
    (normIntegrable.const_mul 2) ?_ ?_
  · simpa only [integral_zero] using converges
  · intro cutoff
    filter_upwards [pointwise] with head converges
    rw [Real.norm_eq_abs, abs_abs, partial_eq_sum]
    have finiteBound := converges.sum_le_tsum (Finset.range cutoff) (fun _ _ => norm_nonneg _)
    have totalBound := norm_tsum_le_tsum_norm converges
    have finiteTriangle := norm_sum_le (Finset.range cutoff)
      (fun n => section15ActualErrorCorrelationTerm hd sector initial s n head)
    have subTriangle := norm_sub_le
      (∑ n ∈ Finset.range cutoff, section15ActualErrorCorrelationTerm hd sector initial s n head)
      (section15ActualErrorCorrelation hd sector initial s head)
    simp only [Real.norm_eq_abs] at finiteBound totalBound finiteTriangle subTriangle
    change |∑ n ∈ Finset.range cutoff, section15ActualErrorCorrelationTerm hd sector initial s n head -
      section15ActualErrorCorrelation hd sector initial s head| ≤ _
    change |section15ActualErrorCorrelation hd sector initial s head| ≤ _ at totalBound
    simp only [Real.norm_eq_abs]
    linarith
  · filter_upwards [pointwise] with head converges
    have actual := converges.of_norm.hasSum.tendsto_sum_nat
    have difference := (actual.sub_const
      (section15ActualErrorCorrelation hd sector initial s head)).abs
    simpa only [partial_eq_sum, section15ActualErrorCorrelation, sub_self, abs_zero] using difference

end
end Boltzmann.HardSphere


