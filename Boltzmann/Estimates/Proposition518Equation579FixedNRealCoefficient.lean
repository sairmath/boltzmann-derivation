module

public import Boltzmann.Estimates.Proposition518Equation579AmbientCoverage
public import Boltzmann.Molecule.Proposition325InitialDensityBridge
public import Boltzmann.Molecule.Proposition325RepresentationNeutralConsumerView

/-!
# Fixed-particle-number real coefficient in equation (5.79)

Equation (5.79) on printed page 55 has, for each tail particle number `n`,
one common coefficient multiplying the signed Penrose factor.  That
coefficient contains the tensor on the still-independent carrier `H`, the
grand-canonical normalization

`Z^{-1} * (1 / n!) * epsilon^{-(d - 1) n}`,

the two retained external indicators, and the tail integral over the exact
nonoverlap domain.  This module constructs that fixed-`n` coefficient on the
current literal paper carriers.  The fixed sector and partition weight in
equation (5.74), the separated tensor, normalization, external factors, and
tail domain in equation (5.75), and their common coefficient in equation
(5.79) are all printed on page 55.

The normalization is first formed as the native nonnegative `ENNReal`
product

`Z^{-1} * inverseFactorial n * boltzmannGradActivity d epsilon ^ n`

and then transported once to `Real` with `toReal`.  Positive epsilon proves
that this transport is finite.  The tail coverage integral likewise remains
an `ENNReal` set integral until its finiteness, integrability, and exact
ordinary-real integral representation have been proved.  Thus no separately
clipped real normalization factors are multiplied together.

The coefficient retains the full ambient configuration `z`, because the
printed retained-to-complement factor need not factor through `z_H0` when
complementary vertices are isolated.  Its tensor carrier `H` is independent
of `H0` and `H1`.  Because the paper's common coefficient is independent of
the certified Penrose output, no artificial output argument is added here.
The existing canonical-`H0` finite Penrose theorem can consume it downstream
through the explicit constant-in-output family
`fun H1 _F z => equation579FixedNRealCoefficient data H n H1 z`.

The initial-value clause of equation (3.16), printed page 34, conditionally
rewrites the tensor from `f^A(0)` to the exact initial probability density.
The representation-neutral statements below consume only
`Proposition325InitialApproximation`.  The two legacy statements preserve
their complete equation-(3.16) signatures and pass only `h316.1` forward.
Under that minimal bridge, the real coefficient is nonnegative and
`ENNReal.ofReal` recovers every native factor without clipping.

The three direct imports are intentional.  `AmbientCoverage` owns the
equation-(5.79) external carrier retained by this established implementation,
`Proposition325InitialDensityBridge` owns the exact initial-density rewrites,
and `Proposition325RepresentationNeutralConsumerView` directly owns the new
public premise type.  No full representation package is reconstructed from
that premise.  No representation equivalence or reverse legacy bridge is
proved, and no termwise statement is extracted from an aggregate identity.

This is one fixed particle-number sector.  It does not sum over `n`, prove
summability or any sum-integral interchange, choose `H`, identify `H` with
`H0` or `H1`, factor the ambient expression through `z_H0`, construct an
individual cumulant identity, or identify the concrete selection range with
all forests in the paper.  It constructs no `L1`, no complete
`L1 union L2`, and no no-isolated-vertex forest.  In particular it is not the
full signed equation (5.79), estimate (5.71), printed (5.81), full printed
(5.82), Proposition 5.18, the zero-time correlation bound, or Theorem 1.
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

private theorem equation579PaperExternalIndicator_le_one
    {d s : ℕ} (H1 : PaperLabelSubset s) (z : PaperConfiguration d s)
    (epsilon : ℝ) :
    equation579PaperExternalIndicator H1 z epsilon ≤ 1 := by
  classical
  unfold equation579PaperExternalIndicator
  unfold retainedPairwiseNonoverlapIndicator
  unfold equation579PaperRetainedComplementNonoverlapIndicator
  split_ifs <;> simp

private theorem equation579PaperExternalIndicator_ne_top
    {d s : ℕ} (H1 : PaperLabelSubset s) (z : PaperConfiguration d s)
    (epsilon : ℝ) :
    equation579PaperExternalIndicator H1 z epsilon ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top
    (equation579PaperExternalIndicator_le_one H1 z epsilon)

private theorem ofReal_equation579PaperExternalIndicator_toReal
    {d s : ℕ} (H1 : PaperLabelSubset s) (z : PaperConfiguration d s)
    (epsilon : ℝ) :
    ENNReal.ofReal
        (equation579PaperExternalIndicator H1 z epsilon).toReal =
      equation579PaperExternalIndicator H1 z epsilon :=
  ENNReal.ofReal_toReal
    (equation579PaperExternalIndicator_ne_top H1 z epsilon)

/-- The exact fixed-particle-number tail integral in the displayed
equation-(5.79) coefficient, still in its native nonnegative carrier. -/
noncomputable def equation579FixedNTailCoverageIntegral
    {d s n : ℕ} (H1 : PaperLabelSubset s) (z : PaperConfiguration d s)
    (epsilon : ℝ) (f0 : OneParticleProbabilityDensity d) : ℝ≥0∞ :=
  ∫⁻ zTail : Boltzmann.Configuration d n in
      Boltzmann.nonoverlapSet d n epsilon,
    retainedTailCoverageIndicator
      (fun retainedLabel : Equation580RetainedLabel H1 ↦
        Boltzmann.position
          (restrictPaperConfiguration H1 z retainedLabel))
      (fun tailLabel : Equation580TailLabel s n ↦
        Boltzmann.position
          (zTail (equation580TailLabelEquivFin s n tailLabel)))
      epsilon * productDensity (fun w ↦ f0 w) zTail ∂volume

private theorem measurable_retainedTailCoverageIndicator
    {d : ℕ} {P Q : Type*} [Fintype P] [Fintype Q]
    (retained : P → Boltzmann.Position d) (epsilon : ℝ) :
    Measurable (fun tail : Q → Boltzmann.PhasePoint d ↦
      retainedTailCoverageIndicator retained
        (fun q ↦ Boltzmann.position (tail q)) epsilon) := by
  classical
  unfold retainedTailCoverageIndicator
  apply Finset.measurable_prod
  intro p _
  apply Measurable.ite
  · change MeasurableSet {tail : Q → Boltzmann.PhasePoint d |
      ∃ q, dist (retained p) (Boltzmann.position (tail q)) ≤ epsilon}
    rw [show {tail : Q → Boltzmann.PhasePoint d |
        ∃ q, dist (retained p) (Boltzmann.position (tail q)) ≤ epsilon} =
      ⋃ q : Q, {tail : Q → Boltzmann.PhasePoint d |
        dist (retained p) (Boltzmann.position (tail q)) ≤ epsilon} by
          ext tail
          simp]
    apply MeasurableSet.iUnion
    intro q
    exact measurableSet_le (by
      unfold Boltzmann.position
      fun_prop) measurable_const
  · exact measurable_const
  · exact measurable_const

private theorem measurable_equation579FixedNTailCoverageIntegrand
    {d s n : ℕ} (H1 : PaperLabelSubset s) (z : PaperConfiguration d s)
    (epsilon : ℝ) (f0 : OneParticleProbabilityDensity d) :
    Measurable (fun zTail : Boltzmann.Configuration d n ↦
      retainedTailCoverageIndicator
        (fun retainedLabel : Equation580RetainedLabel H1 ↦
          Boltzmann.position
            (restrictPaperConfiguration H1 z retainedLabel))
        (fun tailLabel : Equation580TailLabel s n ↦
          Boltzmann.position
            (zTail (equation580TailLabelEquivFin s n tailLabel)))
        epsilon * productDensity (fun w ↦ f0 w) zTail) := by
  have hcoverage := measurable_retainedTailCoverageIndicator
    (d := d) (P := Equation580RetainedLabel H1)
    (Q := Equation580TailLabel s n)
    (fun retainedLabel : Equation580RetainedLabel H1 ↦
      Boltzmann.position (restrictPaperConfiguration H1 z retainedLabel))
    epsilon
  have hprecompose : Measurable
      (fun zTail : Boltzmann.Configuration d n ↦
        fun tailLabel : Equation580TailLabel s n ↦
          zTail (equation580TailLabelEquivFin s n tailLabel)) := by
    fun_prop
  exact (hcoverage.comp hprecompose).mul
    (measurable_productDensity f0.measurable_toFun)

/-- The fixed-`n` tail coverage integral is bounded by the unit mass of the
normalized product density. -/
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

/-- In particular, the native fixed-`n` tail integral is finite. -/
private theorem equation579FixedNTailCoverageIntegral_ne_top
    {d s n : ℕ} (H1 : PaperLabelSubset s) (z : PaperConfiguration d s)
    (epsilon : ℝ) (f0 : OneParticleProbabilityDensity d) :
    equation579FixedNTailCoverageIntegral
        (n := n) H1 z epsilon f0 ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top
    (equation579FixedNTailCoverageIntegral_le_one
      (n := n) H1 z epsilon f0)

/-- The real integrand represented by the fixed-`n` native tail integral is
genuinely integrable on the exact tail nonoverlap domain. -/
private theorem integrable_equation579FixedNTailCoverageIntegrand_toReal
    {d s n : ℕ} (H1 : PaperLabelSubset s) (z : PaperConfiguration d s)
    (epsilon : ℝ) (f0 : OneParticleProbabilityDensity d) :
    Integrable (fun zTail : Boltzmann.Configuration d n ↦
      (retainedTailCoverageIndicator
        (fun retainedLabel : Equation580RetainedLabel H1 ↦
          Boltzmann.position
            (restrictPaperConfiguration H1 z retainedLabel))
        (fun tailLabel : Equation580TailLabel s n ↦
          Boltzmann.position
            (zTail (equation580TailLabelEquivFin s n tailLabel)))
        epsilon * productDensity (fun w ↦ f0 w) zTail).toReal)
      (volume.restrict (Boltzmann.nonoverlapSet d n epsilon)) := by
  apply integrable_toReal_of_lintegral_ne_top
  · exact (measurable_equation579FixedNTailCoverageIntegrand
      H1 z epsilon f0).aemeasurable
  · exact equation579FixedNTailCoverageIntegral_ne_top
      (n := n) H1 z epsilon f0

/-- The `toReal` tail scalar is exactly the ordinary real integral on the
same nonoverlap domain. -/
theorem equation579FixedNTailCoverageIntegral_toReal_eq_integral
    {d s n : ℕ} (H1 : PaperLabelSubset s) (z : PaperConfiguration d s)
    (epsilon : ℝ) (f0 : OneParticleProbabilityDensity d) :
    (equation579FixedNTailCoverageIntegral
      (n := n) H1 z epsilon f0).toReal =
      ∫ zTail : Boltzmann.Configuration d n in
          Boltzmann.nonoverlapSet d n epsilon,
        (retainedTailCoverageIndicator
          (fun retainedLabel : Equation580RetainedLabel H1 ↦
            Boltzmann.position
              (restrictPaperConfiguration H1 z retainedLabel))
          (fun tailLabel : Equation580TailLabel s n ↦
            Boltzmann.position
              (zTail (equation580TailLabelEquivFin s n tailLabel)))
          epsilon * productDensity (fun w ↦ f0 w) zTail).toReal ∂volume := by
  symm
  apply integral_toReal
  · exact (measurable_equation579FixedNTailCoverageIntegrand
      H1 z epsilon f0).aemeasurable
  · exact ae_lt_top'
      (measurable_equation579FixedNTailCoverageIntegrand
        H1 z epsilon f0).aemeasurable
      (equation579FixedNTailCoverageIntegral_ne_top
        (n := n) H1 z epsilon f0)

private theorem ofReal_equation579FixedNTailCoverageIntegral_toReal
    {d s n : ℕ} (H1 : PaperLabelSubset s) (z : PaperConfiguration d s)
    (epsilon : ℝ) (f0 : OneParticleProbabilityDensity d) :
    ENNReal.ofReal
        (equation579FixedNTailCoverageIntegral
          (n := n) H1 z epsilon f0).toReal =
      equation579FixedNTailCoverageIntegral
        (n := n) H1 z epsilon f0 :=
  ENNReal.ofReal_toReal
    (equation579FixedNTailCoverageIntegral_ne_top
      (n := n) H1 z epsilon f0)

private theorem equation579FixedNGrandCanonicalWeight_ne_top
    (d : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (f0 : OneParticleProbabilityDensity d) (n : ℕ) :
    (grandCanonicalPartitionFunction d epsilon f0)⁻¹ *
        inverseFactorial n * boltzmannGradActivity d epsilon ^ n ≠ ⊤ := by
  apply ENNReal.mul_ne_top
  · apply ENNReal.mul_ne_top
    · exact ENNReal.inv_ne_top.mpr
        (grandCanonicalPartitionFunction_ne_zero d epsilon f0)
    · exact ENNReal.inv_ne_top.mpr (by
        exact_mod_cast Nat.factorial_ne_zero n)
  · exact ENNReal.pow_ne_top (boltzmannGradActivity_ne_top d hepsilon)

/-- The genuine fixed-`n` real grand-canonical weight.  The complete native
nonnegative product is transported to `Real` as a whole. -/
noncomputable def equation579FixedNRealGrandCanonicalWeight
    (d : ℕ) (epsilon : ℝ) (f0 : OneParticleProbabilityDensity d)
    (n : ℕ) : ℝ :=
  ((grandCanonicalPartitionFunction d epsilon f0)⁻¹ *
      inverseFactorial n * boltzmannGradActivity d epsilon ^ n).toReal

private theorem ofReal_equation579FixedNRealGrandCanonicalWeight
    (d : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (f0 : OneParticleProbabilityDensity d) (n : ℕ) :
    ENNReal.ofReal
        (equation579FixedNRealGrandCanonicalWeight d epsilon f0 n) =
      (grandCanonicalPartitionFunction d epsilon f0)⁻¹ *
        inverseFactorial n * boltzmannGradActivity d epsilon ^ n := by
  exact ENNReal.ofReal_toReal
    (equation579FixedNGrandCanonicalWeight_ne_top
      d hepsilon f0 n)

/-- The same honest weight displayed as real partition, factorial, and
Boltzmann--Grad activity factors. -/
theorem equation579FixedNRealGrandCanonicalWeight_eq
    (d : ℕ) (epsilon : ℝ) (f0 : OneParticleProbabilityDensity d)
    (n : ℕ) :
    equation579FixedNRealGrandCanonicalWeight d epsilon f0 n =
      (grandCanonicalPartitionFunction d epsilon f0).toReal⁻¹ *
        (n.factorial : ℝ)⁻¹ *
          (boltzmannGradActivity d epsilon).toReal ^ n := by
  simp [equation579FixedNRealGrandCanonicalWeight,
    inverseFactorial, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_pow]

/-- One fixed-`n` real coefficient containing the independent tensor carrier
`H`, the exact normalized grand-canonical weight transported once from
`ENNReal`, both external factors, and the exact tail-domain coverage
integral.  It is definitionally independent of the certified output, as
required for the common coefficient in equation (5.79). -/
noncomputable def equation579FixedNRealCoefficient
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H : PaperLabelSubset s) (n : ℕ)
    (H1 : PaperLabelSubset s)
    (z : PaperConfiguration d s) : ℝ :=
  (∏ label : {label : ℕ // label ∈ H.1},
      data.fA 0 (restrictPaperConfiguration H z label)) *
    equation579FixedNRealGrandCanonicalWeight
      d parameters.epsilon data.initialOneParticleDensity n *
    (equation579PaperExternalIndicator
      H1 z parameters.epsilon).toReal *
    (equation579FixedNTailCoverageIntegral
      (n := n) H1 z parameters.epsilon
        data.initialOneParticleDensity).toReal

/-- Equation (3.16) identifies the coefficient tensor with the finite-real
initial-density tensor, without an absolute value or sign loss. -/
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

/-- Under equation (3.16), the fixed-`n` common coefficient is nonnegative;
all signs in the resulting summand are therefore carried by the Penrose
multiplier. -/
theorem equation579FixedNRealCoefficient_nonnegative
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (H : PaperLabelSubset s) (n : ℕ)
    (H1 : PaperLabelSubset s)
    (z : PaperConfiguration d s) :
    0 ≤ equation579FixedNRealCoefficient data H n H1 z := by
  rw [equation579FixedNRealCoefficient_eq_initialDensity
    h316.1 H n H1 z]
  have htensor : 0 ≤
      ∏ label : {label : ℕ // label ∈ H.1},
        (data.initialOneParticleDensity
          (restrictPaperConfiguration H z label)).toReal := by
    exact Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  exact mul_nonneg
    (mul_nonneg
      (mul_nonneg htensor ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg)
    ENNReal.toReal_nonneg

/-- Under equation (3.16), embedding the real coefficient back into
`ENNReal` recovers the native tensor, the complete
partition/factorial/activity weight, the external factor, and the tail
integral without clipping. -/
theorem ofReal_equation579FixedNRealCoefficient
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (H : PaperLabelSubset s) (n : ℕ)
    (H1 : PaperLabelSubset s)
    (z : PaperConfiguration d s) :
    ENNReal.ofReal
        (equation579FixedNRealCoefficient data H n H1 z) =
      (∏ label : {label : ℕ // label ∈ H.1},
          data.initialOneParticleDensity
            (restrictPaperConfiguration H z label)) *
        ((grandCanonicalPartitionFunction d parameters.epsilon
            data.initialOneParticleDensity)⁻¹ *
          inverseFactorial n *
            boltzmannGradActivity d parameters.epsilon ^ n) *
        equation579PaperExternalIndicator
          H1 z parameters.epsilon *
        equation579FixedNTailCoverageIntegral
          (n := n) H1 z parameters.epsilon
            data.initialOneParticleDensity := by
  rw [equation579FixedNRealCoefficient_eq_initialDensity
    h316.1 H n H1 z]
  have htensorNonnegative : 0 ≤
      ∏ label : {label : ℕ // label ∈ H.1},
        (data.initialOneParticleDensity
          (restrictPaperConfiguration H z label)).toReal :=
    Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have htensor :
      ENNReal.ofReal
          (∏ label : {label : ℕ // label ∈ H.1},
            (data.initialOneParticleDensity
              (restrictPaperConfiguration H z label)).toReal) =
        ∏ label : {label : ℕ // label ∈ H.1},
          data.initialOneParticleDensity
            (restrictPaperConfiguration H z label) := by
    rw [ENNReal.ofReal_prod_of_nonneg
      (fun _ _ ↦ ENNReal.toReal_nonneg)]
    apply Finset.prod_congr rfl
    intro label _
    apply ENNReal.ofReal_toReal
    rw [initialOneParticleDensity_eq_ofReal_fA_zero_of_initialApproximation
      h316.1 (restrictPaperConfiguration H z label)]
    exact ENNReal.ofReal_ne_top
  have hweightNonnegative : 0 ≤
      equation579FixedNRealGrandCanonicalWeight
        d parameters.epsilon data.initialOneParticleDensity n :=
    ENNReal.toReal_nonneg
  have hexternalNonnegative : 0 ≤
      (equation579PaperExternalIndicator
        H1 z parameters.epsilon).toReal :=
    ENNReal.toReal_nonneg
  have htensorWeight : 0 ≤
        (∏ label : {label : ℕ // label ∈ H.1},
          (data.initialOneParticleDensity
            (restrictPaperConfiguration H z label)).toReal) *
        equation579FixedNRealGrandCanonicalWeight
          d parameters.epsilon data.initialOneParticleDensity n :=
    mul_nonneg htensorNonnegative hweightNonnegative
  have htensorWeightExternal : 0 ≤
        (∏ label : {label : ℕ // label ∈ H.1},
          (data.initialOneParticleDensity
            (restrictPaperConfiguration H z label)).toReal) *
        equation579FixedNRealGrandCanonicalWeight
          d parameters.epsilon data.initialOneParticleDensity n *
        (equation579PaperExternalIndicator
          H1 z parameters.epsilon).toReal :=
    mul_nonneg htensorWeight hexternalNonnegative
  rw [ENNReal.ofReal_mul htensorWeightExternal]
  rw [ENNReal.ofReal_mul htensorWeight]
  rw [ENNReal.ofReal_mul htensorNonnegative]
  rw [htensor,
    ofReal_equation579FixedNRealGrandCanonicalWeight
      d parameters.epsilon_positive data.initialOneParticleDensity n,
    ofReal_equation579PaperExternalIndicator_toReal,
    ofReal_equation579FixedNTailCoverageIntegral_toReal]

/-- The representation-neutral initial approximation suffices to prove that
the fixed-`n` common coefficient is nonnegative.  The literal tensor carrier
`H`, retained carrier `H1`, tail number `n`, and ambient configuration are
unchanged. -/
theorem equation579FixedNRealCoefficient_nonnegative_of_initialApproximation
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    (hinitial : Proposition325InitialApproximation data)
    (H : PaperLabelSubset s) (n : ℕ)
    (H1 : PaperLabelSubset s)
    (z : PaperConfiguration d s) :
    0 ≤ equation579FixedNRealCoefficient data H n H1 z := by
  rw [equation579FixedNRealCoefficient_eq_initialDensity
    hinitial H n H1 z]
  have htensor : 0 ≤
      ∏ label : {label : ℕ // label ∈ H.1},
        (data.initialOneParticleDensity
          (restrictPaperConfiguration H z label)).toReal := by
    exact Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  exact mul_nonneg
    (mul_nonneg
      (mul_nonneg htensor ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg)
    ENNReal.toReal_nonneg

/-- The representation-neutral initial approximation also suffices for the
exact `ENNReal.ofReal` recovery of every native fixed-`n` coefficient factor.
No complete equation-(3.16) package is reconstructed. -/
theorem ofReal_equation579FixedNRealCoefficient_of_initialApproximation
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    (hinitial : Proposition325InitialApproximation data)
    (H : PaperLabelSubset s) (n : ℕ)
    (H1 : PaperLabelSubset s)
    (z : PaperConfiguration d s) :
    ENNReal.ofReal
        (equation579FixedNRealCoefficient data H n H1 z) =
      (∏ label : {label : ℕ // label ∈ H.1},
          data.initialOneParticleDensity
            (restrictPaperConfiguration H z label)) *
        ((grandCanonicalPartitionFunction d parameters.epsilon
            data.initialOneParticleDensity)⁻¹ *
          inverseFactorial n *
            boltzmannGradActivity d parameters.epsilon ^ n) *
        equation579PaperExternalIndicator
          H1 z parameters.epsilon *
        equation579FixedNTailCoverageIntegral
          (n := n) H1 z parameters.epsilon
            data.initialOneParticleDensity := by
  rw [equation579FixedNRealCoefficient_eq_initialDensity
    hinitial H n H1 z]
  have htensorNonnegative : 0 ≤
      ∏ label : {label : ℕ // label ∈ H.1},
        (data.initialOneParticleDensity
          (restrictPaperConfiguration H z label)).toReal :=
    Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have htensor :
      ENNReal.ofReal
          (∏ label : {label : ℕ // label ∈ H.1},
            (data.initialOneParticleDensity
              (restrictPaperConfiguration H z label)).toReal) =
        ∏ label : {label : ℕ // label ∈ H.1},
          data.initialOneParticleDensity
            (restrictPaperConfiguration H z label) := by
    rw [ENNReal.ofReal_prod_of_nonneg
      (fun _ _ ↦ ENNReal.toReal_nonneg)]
    apply Finset.prod_congr rfl
    intro label _
    apply ENNReal.ofReal_toReal
    rw [initialOneParticleDensity_eq_ofReal_fA_zero_of_initialApproximation
      hinitial (restrictPaperConfiguration H z label)]
    exact ENNReal.ofReal_ne_top
  have hweightNonnegative : 0 ≤
      equation579FixedNRealGrandCanonicalWeight
        d parameters.epsilon data.initialOneParticleDensity n :=
    ENNReal.toReal_nonneg
  have hexternalNonnegative : 0 ≤
      (equation579PaperExternalIndicator
        H1 z parameters.epsilon).toReal :=
    ENNReal.toReal_nonneg
  have htensorWeight : 0 ≤
        (∏ label : {label : ℕ // label ∈ H.1},
          (data.initialOneParticleDensity
            (restrictPaperConfiguration H z label)).toReal) *
        equation579FixedNRealGrandCanonicalWeight
          d parameters.epsilon data.initialOneParticleDensity n :=
    mul_nonneg htensorNonnegative hweightNonnegative
  have htensorWeightExternal : 0 ≤
        (∏ label : {label : ℕ // label ∈ H.1},
          (data.initialOneParticleDensity
            (restrictPaperConfiguration H z label)).toReal) *
        equation579FixedNRealGrandCanonicalWeight
          d parameters.epsilon data.initialOneParticleDensity n *
        (equation579PaperExternalIndicator
          H1 z parameters.epsilon).toReal :=
    mul_nonneg htensorWeight hexternalNonnegative
  rw [ENNReal.ofReal_mul htensorWeightExternal]
  rw [ENNReal.ofReal_mul htensorWeight]
  rw [ENNReal.ofReal_mul htensorNonnegative]
  rw [htensor,
    ofReal_equation579FixedNRealGrandCanonicalWeight
      d parameters.epsilon_positive data.initialOneParticleDensity n,
    ofReal_equation579PaperExternalIndicator_toReal,
    ofReal_equation579FixedNTailCoverageIntegral_toReal]

end

end Boltzmann.Estimates
