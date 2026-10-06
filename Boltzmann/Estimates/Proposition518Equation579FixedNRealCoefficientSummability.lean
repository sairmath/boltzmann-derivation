module

public import Boltzmann.Estimates.Proposition518Equation579FixedNRealCoefficient
public import Boltzmann.Molecule.Proposition325InitialDensityBridge
public import Boltzmann.Molecule.Proposition325RepresentationNeutralConsumerView

/-!
# Pointwise particle-number summability for the equation-(5.79) coefficient

Equation (5.79) on printed page 55 sums over the tail particle number `n`.
The predecessor module constructs its exact fixed-`n` real common
coefficient: the independent retained tensor on `H`, the true partition,
factorial, and Boltzmann--Grad activity normalization, the full ambient
external factor, and the literal tail coverage integral over the nonoverlap
domain.  This module proves that those real coefficients are summable in
`n` for every fixed `H`, `H1`, and full ambient configuration `z`.
The only Proposition 3.25 input used by the proof is the initial-value
clause of equation (3.16), printed page 34.  The representation-neutral
endpoints therefore consume `Proposition325InitialApproximation` directly.
The five established equation-(3.16) endpoints retain their complete
signatures and pass only `h316.1` to the neutral cores.
The sector weight, separated factors, and resulting particle-number sum are
the expressions in equations (5.74), (5.75), and (5.79), all printed on
page 55.

The proof first bounds the literal tail coverage integral by the unit mass
of the normalized finite-product density.  This gives the termwise real
majorant

`tensor(H) * Z^{-1} * external(H1,z) * activity^n / n!`.

The usual exponential series then proves pointwise summability and the
corresponding explicit `Real.exp activity` bound.  No normalization is
silently cancelled: the real inverse partition factor and the complete
external factor remain visible.

More strongly, nonnegativity and the fixed-`n` native recovery theorem
identify `ENNReal.ofReal` of the complete real `tsum` exactly with the
native initial-density tensor times
`grandCanonicalWeightedEquation579PaperExternalCoverageSeries`.  This is
only countable-sum algebra on the already defined sector integrals; it does
not interchange a sum and an integral.  The real companion deliberately
takes `toReal` of that complete native product as a whole.

The three direct imports record the owners of the fixed-`n` coefficient,
the exact initial-density rewrite, and the representation-neutral premise
type.  No full Proposition 3.25 formula package is reconstructed, no
equivalence or reverse bridge is asserted, and no termwise conclusion is
inferred from an aggregate identity.

All statements are pointwise in `z`.  They prove no ambient measurability,
joint integrability, dominated-convergence boundary, or sum--integral
interchange.  There is no uniform bound in `z`, `H`, or `H1`.  The tensor
carrier `H` remains independent of `H0` and `H1`; it is not chosen or
identified with either, and the full ambient expression is not proved to
factor through `z_H0`.  The module inserts no signed Penrose multiplier,
does not sum over certified outputs or retained subsets, and proves no
individual cumulant identity or equivalence with all paper forests.

Consequently, this is not full signed equation (5.79), estimate (5.71),
printed (5.81), full printed (5.82), Proposition 5.18, the zero-time
correlation bound, or Theorem 1.  No termwise conclusion is inferred from an
aggregate identity.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Molecule Boltzmann.Statistical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false
set_option warningAsError true

private theorem retainedTailCoverageIndicator_le_one
    {d : ℕ} {P Q : Type*} [Fintype P] [Fintype Q]
    (retained : P → Boltzmann.Position d)
    (tail : Q → Boltzmann.Position d) (epsilon : ℝ) :
    retainedTailCoverageIndicator retained tail epsilon ≤ 1 := by
  classical
  unfold retainedTailCoverageIndicator
  apply Finset.prod_le_one₀
  · intro p _
    split_ifs <;> simp
  · intro p _
    split_ifs <;> simp

private theorem equation579FixedNTailCoverageIntegral_le_one
    {d s n : ℕ} (H1 : PaperLabelSubset s) (z : PaperConfiguration d s)
    (epsilon : ℝ) (f0 : OneParticleProbabilityDensity d) :
    equation579FixedNTailCoverageIntegral
        (n := n) H1 z epsilon f0 ≤ 1 := by
  unfold equation579FixedNTailCoverageIntegral
  calc
    (∫⁻ zTail : Boltzmann.Configuration d n in
        Boltzmann.nonoverlapSet d n epsilon,
      retainedTailCoverageIndicator
        (fun retainedLabel : Equation580RetainedLabel H1 ↦
          Boltzmann.position
            (restrictPaperConfiguration H1 z retainedLabel))
        (fun tailLabel : Equation580TailLabel s n ↦
          Boltzmann.position
            (zTail (equation580TailLabelEquivFin s n tailLabel)))
        epsilon * productDensity (fun w ↦ f0 w) zTail ∂volume) ≤
      ∫⁻ zTail : Boltzmann.Configuration d n in
          Boltzmann.nonoverlapSet d n epsilon,
        productDensity (fun w ↦ f0 w) zTail ∂volume := by
          apply setLIntegral_mono'
            (Boltzmann.measurableSet_nonoverlapSet d n epsilon)
          intro zTail _
          calc
            retainedTailCoverageIndicator
                  (fun retainedLabel : Equation580RetainedLabel H1 ↦
                    Boltzmann.position
                      (restrictPaperConfiguration H1 z retainedLabel))
                  (fun tailLabel : Equation580TailLabel s n ↦
                    Boltzmann.position
                      (zTail (equation580TailLabelEquivFin s n tailLabel)))
                  epsilon * productDensity (fun w ↦ f0 w) zTail ≤
                1 * productDensity (fun w ↦ f0 w) zTail :=
              mul_le_mul_left
                (retainedTailCoverageIndicator_le_one
                  (fun retainedLabel : Equation580RetainedLabel H1 ↦
                    Boltzmann.position
                      (restrictPaperConfiguration H1 z retainedLabel))
                  (fun tailLabel : Equation580TailLabel s n ↦
                    Boltzmann.position
                      (zTail (equation580TailLabelEquivFin s n tailLabel)))
                  epsilon) _
            _ = productDensity (fun w ↦ f0 w) zTail := one_mul _
    _ ≤ ∫⁻ zTail : Boltzmann.Configuration d n,
        productDensity (fun w ↦ f0 w) zTail ∂volume :=
      setLIntegral_le_lintegral _ _
    _ = 1 := lintegral_productDensity_eq_one f0

private theorem equation579FixedNRealCoefficient_eq_initialDensity
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    (hinitial : Proposition325InitialApproximation data)
    (H : PaperLabelSubset s) (n : ℕ)
    (H1 : PaperLabelSubset s)
    (z : PaperConfiguration d s) :
    equation579FixedNRealCoefficient data H n H1 z =
      (∏ label : {label : ℕ // label ∈ H.1},
          (data.initialOneParticleDensity
            (restrictPaperConfiguration H z label)).toReal) *
        equation579FixedNRealGrandCanonicalWeight
          d parameters.epsilon data.initialOneParticleDensity n *
        (equation579PaperExternalIndicator
          H1 z parameters.epsilon).toReal *
        (equation579FixedNTailCoverageIntegral
          (n := n) H1 z parameters.epsilon
            data.initialOneParticleDensity).toReal := by
  unfold equation579FixedNRealCoefficient
  congr 4
  funext label
  exact
    (initialOneParticleDensity_toReal_eq_fA_zero_of_initialApproximation
      hinitial (restrictPaperConfiguration H z label)).symm

private theorem
    equation579FixedNRealCoefficient_le_factorialMajorant_of_initialApproximation
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    (hinitial : Proposition325InitialApproximation data)
    (H : PaperLabelSubset s) (H1 : PaperLabelSubset s)
    (z : PaperConfiguration d s) (n : ℕ) :
    equation579FixedNRealCoefficient data H n H1 z ≤
      ((∏ label : {label : ℕ // label ∈ H.1},
          (data.initialOneParticleDensity
            (restrictPaperConfiguration H z label)).toReal) *
        (grandCanonicalPartitionFunction d parameters.epsilon
          data.initialOneParticleDensity).toReal⁻¹ *
        (equation579PaperExternalIndicator
          H1 z parameters.epsilon).toReal) *
      ((boltzmannGradActivity d parameters.epsilon).toReal ^ n /
        (n.factorial : ℝ)) := by
  rw [equation579FixedNRealCoefficient_eq_initialDensity
    hinitial H n H1 z]
  have htail :
      (equation579FixedNTailCoverageIntegral
        (n := n) H1 z parameters.epsilon
          data.initialOneParticleDensity).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top
      (equation579FixedNTailCoverageIntegral_le_one
        (n := n) H1 z parameters.epsilon
          data.initialOneParticleDensity)
  have htensor : 0 ≤
      ∏ label : {label : ℕ // label ∈ H.1},
        (data.initialOneParticleDensity
          (restrictPaperConfiguration H z label)).toReal :=
    Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hweight : 0 ≤ equation579FixedNRealGrandCanonicalWeight
      d parameters.epsilon data.initialOneParticleDensity n :=
    ENNReal.toReal_nonneg
  have hexternal : 0 ≤
      (equation579PaperExternalIndicator
        H1 z parameters.epsilon).toReal :=
    ENNReal.toReal_nonneg
  calc
    (∏ label : {label : ℕ // label ∈ H.1},
          (data.initialOneParticleDensity
            (restrictPaperConfiguration H z label)).toReal) *
        equation579FixedNRealGrandCanonicalWeight
          d parameters.epsilon data.initialOneParticleDensity n *
        (equation579PaperExternalIndicator
          H1 z parameters.epsilon).toReal *
        (equation579FixedNTailCoverageIntegral
          (n := n) H1 z parameters.epsilon
            data.initialOneParticleDensity).toReal ≤
      (∏ label : {label : ℕ // label ∈ H.1},
          (data.initialOneParticleDensity
            (restrictPaperConfiguration H z label)).toReal) *
        equation579FixedNRealGrandCanonicalWeight
          d parameters.epsilon data.initialOneParticleDensity n *
        (equation579PaperExternalIndicator
          H1 z parameters.epsilon).toReal * 1 := by
      exact mul_le_mul_of_nonneg_left htail
        (mul_nonneg (mul_nonneg htensor hweight) hexternal)
    _ = ((∏ label : {label : ℕ // label ∈ H.1},
          (data.initialOneParticleDensity
            (restrictPaperConfiguration H z label)).toReal) *
        (grandCanonicalPartitionFunction d parameters.epsilon
          data.initialOneParticleDensity).toReal⁻¹ *
        (equation579PaperExternalIndicator
          H1 z parameters.epsilon).toReal) *
      ((boltzmannGradActivity d parameters.epsilon).toReal ^ n /
        (n.factorial : ℝ)) := by
      rw [equation579FixedNRealGrandCanonicalWeight_eq]
      ring

theorem equation579FixedNRealCoefficient_le_factorialMajorant
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (H : PaperLabelSubset s) (H1 : PaperLabelSubset s)
    (z : PaperConfiguration d s) (n : ℕ) :
    equation579FixedNRealCoefficient data H n H1 z ≤
      ((∏ label : {label : ℕ // label ∈ H.1},
          (data.initialOneParticleDensity
            (restrictPaperConfiguration H z label)).toReal) *
        (grandCanonicalPartitionFunction d parameters.epsilon
          data.initialOneParticleDensity).toReal⁻¹ *
        (equation579PaperExternalIndicator
          H1 z parameters.epsilon).toReal) *
      ((boltzmannGradActivity d parameters.epsilon).toReal ^ n /
        (n.factorial : ℝ)) := by
  exact
    equation579FixedNRealCoefficient_le_factorialMajorant_of_initialApproximation
      h316.1 H H1 z n

/-- The representation-neutral summability core retains the exact tensor,
retained-subset, and full ambient-configuration carriers. -/
theorem summable_equation579FixedNRealCoefficient_of_initialApproximation
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    (hinitial : Proposition325InitialApproximation data)
    (H : PaperLabelSubset s) (H1 : PaperLabelSubset s)
    (z : PaperConfiguration d s) :
    Summable (fun n : ℕ ↦
      equation579FixedNRealCoefficient data H n H1 z) := by
  let prefactor : ℝ :=
    (∏ label : {label : ℕ // label ∈ H.1},
        (data.initialOneParticleDensity
          (restrictPaperConfiguration H z label)).toReal) *
      (grandCanonicalPartitionFunction d parameters.epsilon
        data.initialOneParticleDensity).toReal⁻¹ *
      (equation579PaperExternalIndicator
        H1 z parameters.epsilon).toReal
  have hmajorant : Summable (fun n : ℕ ↦
      prefactor *
        ((boltzmannGradActivity d parameters.epsilon).toReal ^ n /
          (n.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial
      (boltzmannGradActivity d parameters.epsilon).toReal).mul_left prefactor
  apply Summable.of_nonneg_of_le
    (fun n ↦
      equation579FixedNRealCoefficient_nonnegative_of_initialApproximation
        hinitial H n H1 z)
    (fun n ↦ ?_) hmajorant
  simpa only [prefactor] using
    equation579FixedNRealCoefficient_le_factorialMajorant_of_initialApproximation
      hinitial H H1 z n

theorem summable_equation579FixedNRealCoefficient
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (H : PaperLabelSubset s) (H1 : PaperLabelSubset s)
    (z : PaperConfiguration d s) :
    Summable (fun n : ℕ ↦
      equation579FixedNRealCoefficient data H n H1 z) := by
  exact
    summable_equation579FixedNRealCoefficient_of_initialApproximation
      h316.1 H H1 z

private theorem
    ofReal_tsum_equation579FixedNRealCoefficient_of_initialApproximation
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    (hinitial : Proposition325InitialApproximation data)
    (H : PaperLabelSubset s) (H1 : PaperLabelSubset s)
    (z : PaperConfiguration d s) :
    ENNReal.ofReal
        (∑' n : ℕ, equation579FixedNRealCoefficient data H n H1 z) =
      (∏ label : {label : ℕ // label ∈ H.1},
          data.initialOneParticleDensity
            (restrictPaperConfiguration H z label)) *
        grandCanonicalWeightedEquation579PaperExternalCoverageSeries
          H1 z parameters.epsilon data.initialOneParticleDensity := by
  let tensor : ℝ≥0∞ :=
    ∏ label : {label : ℕ // label ∈ H.1},
      data.initialOneParticleDensity
        (restrictPaperConfiguration H z label)
  let partitionInverse : ℝ≥0∞ :=
    (grandCanonicalPartitionFunction d parameters.epsilon
      data.initialOneParticleDensity)⁻¹
  let external : ℝ≥0∞ :=
    equation579PaperExternalIndicator H1 z parameters.epsilon
  let tail : ℕ → ℝ≥0∞ := fun n ↦
    equation579FixedNTailCoverageIntegral
      (n := n) H1 z parameters.epsilon data.initialOneParticleDensity
  calc
    ENNReal.ofReal
          (∑' n : ℕ, equation579FixedNRealCoefficient data H n H1 z) =
        ∑' n : ℕ,
          ENNReal.ofReal
            (equation579FixedNRealCoefficient data H n H1 z) :=
      ENNReal.ofReal_tsum_of_nonneg
        (fun n ↦
          equation579FixedNRealCoefficient_nonnegative_of_initialApproximation
            hinitial H n H1 z)
        (summable_equation579FixedNRealCoefficient_of_initialApproximation
          hinitial H H1 z)
    _ = ∑' n : ℕ,
        tensor *
          (partitionInverse * inverseFactorial n *
            boltzmannGradActivity d parameters.epsilon ^ n) *
          external * tail n := by
      apply tsum_congr
      intro n
      simpa only [tensor, partitionInverse, external, tail] using
        ofReal_equation579FixedNRealCoefficient_of_initialApproximation
          hinitial H n H1 z
    _ = ∑' n : ℕ,
        (tensor * external * partitionInverse) *
          (inverseFactorial n *
            (boltzmannGradActivity d parameters.epsilon ^ n * tail n)) := by
      apply tsum_congr
      intro n
      ac_rfl

    _ = (tensor * external * partitionInverse) *
        ∑' n : ℕ, inverseFactorial n *
          (boltzmannGradActivity d parameters.epsilon ^ n * tail n) :=
      ENNReal.tsum_mul_left
    _ = (∏ label : {label : ℕ // label ∈ H.1},
          data.initialOneParticleDensity
            (restrictPaperConfiguration H z label)) *
        grandCanonicalWeightedEquation579PaperExternalCoverageSeries
          H1 z parameters.epsilon data.initialOneParticleDensity := by
      unfold grandCanonicalWeightedEquation579PaperExternalCoverageSeries
      change
        (tensor * external * partitionInverse) *
            (∑' n : ℕ, inverseFactorial n *
              (boltzmannGradActivity d parameters.epsilon ^ n * tail n)) =
          tensor * (external * (partitionInverse *
            ∑' n : ℕ, inverseFactorial n *
              (boltzmannGradActivity d parameters.epsilon ^ n * tail n)))
      ac_rfl

theorem ofReal_tsum_equation579FixedNRealCoefficient
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (H : PaperLabelSubset s) (H1 : PaperLabelSubset s)
    (z : PaperConfiguration d s) :
    ENNReal.ofReal
        (∑' n : ℕ, equation579FixedNRealCoefficient data H n H1 z) =
      (∏ label : {label : ℕ // label ∈ H.1},
          data.initialOneParticleDensity
            (restrictPaperConfiguration H z label)) *
        grandCanonicalWeightedEquation579PaperExternalCoverageSeries
          H1 z parameters.epsilon data.initialOneParticleDensity := by
  exact
    ofReal_tsum_equation579FixedNRealCoefficient_of_initialApproximation
      h316.1 H H1 z

/-- The representation-neutral real companion transports the complete native
product through `toReal` as a whole. -/
theorem
    tsum_equation579FixedNRealCoefficient_eq_toReal_ambientSeries_of_initialApproximation
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    (hinitial : Proposition325InitialApproximation data)
    (H : PaperLabelSubset s) (H1 : PaperLabelSubset s)
    (z : PaperConfiguration d s) :
    (∑' n : ℕ, equation579FixedNRealCoefficient data H n H1 z) =
      ((∏ label : {label : ℕ // label ∈ H.1},
          data.initialOneParticleDensity
            (restrictPaperConfiguration H z label)) *
        grandCanonicalWeightedEquation579PaperExternalCoverageSeries
          H1 z parameters.epsilon data.initialOneParticleDensity).toReal := by
  have hnonnegative : 0 ≤
      ∑' n : ℕ, equation579FixedNRealCoefficient data H n H1 z :=
    tsum_nonneg fun n ↦
      equation579FixedNRealCoefficient_nonnegative_of_initialApproximation
        hinitial H n H1 z
  have h := congrArg ENNReal.toReal
    (ofReal_tsum_equation579FixedNRealCoefficient_of_initialApproximation
      hinitial H H1 z)
  simpa only [ENNReal.toReal_ofReal hnonnegative] using h

theorem tsum_equation579FixedNRealCoefficient_eq_toReal_ambientSeries
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (H : PaperLabelSubset s) (H1 : PaperLabelSubset s)
    (z : PaperConfiguration d s) :
    (∑' n : ℕ, equation579FixedNRealCoefficient data H n H1 z) =
      ((∏ label : {label : ℕ // label ∈ H.1},
          data.initialOneParticleDensity
            (restrictPaperConfiguration H z label)) *
        grandCanonicalWeightedEquation579PaperExternalCoverageSeries
          H1 z parameters.epsilon data.initialOneParticleDensity).toReal := by
  exact
    tsum_equation579FixedNRealCoefficient_eq_toReal_ambientSeries_of_initialApproximation
      h316.1 H H1 z

theorem tsum_equation579FixedNRealCoefficient_le_expMajorant
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (H : PaperLabelSubset s) (H1 : PaperLabelSubset s)
    (z : PaperConfiguration d s) :
    (∑' n : ℕ, equation579FixedNRealCoefficient data H n H1 z) ≤
      ((∏ label : {label : ℕ // label ∈ H.1},
          (data.initialOneParticleDensity
            (restrictPaperConfiguration H z label)).toReal) *
        (grandCanonicalPartitionFunction d parameters.epsilon
          data.initialOneParticleDensity).toReal⁻¹ *
        (equation579PaperExternalIndicator
          H1 z parameters.epsilon).toReal) *
      Real.exp (boltzmannGradActivity d parameters.epsilon).toReal := by
  let prefactor : ℝ :=
    (∏ label : {label : ℕ // label ∈ H.1},
        (data.initialOneParticleDensity
          (restrictPaperConfiguration H z label)).toReal) *
      (grandCanonicalPartitionFunction d parameters.epsilon
        data.initialOneParticleDensity).toReal⁻¹ *
      (equation579PaperExternalIndicator
        H1 z parameters.epsilon).toReal
  have hcoeff :=
    summable_equation579FixedNRealCoefficient_of_initialApproximation
      h316.1 H H1 z
  have hmajorant : Summable (fun n : ℕ ↦
      prefactor *
        ((boltzmannGradActivity d parameters.epsilon).toReal ^ n /
          (n.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial
      (boltzmannGradActivity d parameters.epsilon).toReal).mul_left prefactor
  calc
    (∑' n : ℕ, equation579FixedNRealCoefficient data H n H1 z) ≤
        ∑' n : ℕ, prefactor *
          ((boltzmannGradActivity d parameters.epsilon).toReal ^ n /
            (n.factorial : ℝ)) := by
      exact hcoeff.tsum_le_tsum
        (fun n ↦ by
          simpa only [prefactor] using
            equation579FixedNRealCoefficient_le_factorialMajorant_of_initialApproximation
              h316.1 H H1 z n)
        hmajorant
    _ = prefactor *
        (∑' n : ℕ,
          (boltzmannGradActivity d parameters.epsilon).toReal ^ n /
            (n.factorial : ℝ)) := tsum_mul_left
    _ = prefactor *
        Real.exp (boltzmannGradActivity d parameters.epsilon).toReal := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    _ = ((∏ label : {label : ℕ // label ∈ H.1},
          (data.initialOneParticleDensity
            (restrictPaperConfiguration H z label)).toReal) *
        (grandCanonicalPartitionFunction d parameters.epsilon
          data.initialOneParticleDensity).toReal⁻¹ *
        (equation579PaperExternalIndicator
          H1 z parameters.epsilon).toReal) *
      Real.exp (boltzmannGradActivity d parameters.epsilon).toReal := rfl

end

end Boltzmann.Estimates
