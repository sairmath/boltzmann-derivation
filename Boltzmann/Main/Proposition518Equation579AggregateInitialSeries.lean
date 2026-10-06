module

public import Boltzmann.Estimates.Proposition518Equation579FixedNRealCoefficientSummability
public import Boltzmann.Main.Proposition518Equation576FixedNInclusionExclusion
public import Boltzmann.Main.Proposition518Equation579AggregateInitialSeriesBoundary
public import Boltzmann.Molecule.Proposition325InitialDensityBridge
public import Boltzmann.Molecule.Proposition325RepresentationNeutralConsumerView

/-!
# Aggregate initial-series identity for equation (5.79)

## Source map

On printed page 55, equations (5.76)--(5.77) apply inclusion-exclusion to
the retained head subset in every fixed tail-particle sector.  The preceding
fixed-`n` module proves that finite signed identity almost everywhere, with
the closed full nonoverlap indicator on the appended configuration.  The
aggregate boundary module isolates the remaining equation-(5.79) source as
equality between the complete finite `H1` expression and the literal
zero-time initial factorial series.

This module closes that source boundary.  It first packages the fixed-`n`
signed expression using `equation579FixedNRealCoefficient`.  The coefficient's
independent tensor carrier is chosen to be empty because the complete visible
tensor already multiplies the whole finite `H1` sum; this is an algebraic
factorization and does not identify the paper's unsubscripted `H` with `H1`
or an individual cumulant carrier.  The initial-value clause of equation
(3.16), printed page 34, supplies pointwise finiteness and identifies the
visible `f^A(0)` tensor with the initial-density tensor.  Equation (5.23),
printed page 43, is the finite Penrose identity used upstream.  Equations
(5.74)--(5.79), printed page 55, fix the particle sectors, retained-subset
expansion, and complete aggregate source used here.

The same `parameters.epsilon` is retained in the correlation rescaling,
Boltzmann--Grad activity, fixed-`n` grand-canonical weight, coverage factors,
full nonoverlap indicator, and initial sector density.  The exact identity

`rescaling(s) * activity^(s+n) = activity^n`

converts the fixed-sector expression to the `n`th summand of the initial
factorial series.  Its native `ENNReal` value is proved finite before the
`toReal`/`ofReal` recovery.

## Particle-number sum

The established coefficient summability permits the countable `n`-sum to
commute with the finite `H1` sum.  The resulting real `tsum` is exactly the
previously defined layer-zero inclusion-exclusion aggregate.  Countable
almost-everywhere intersection supplies every fixed-`n` identity at one
visible configuration; nonnegativity and `ENNReal.ofReal_tsum_of_nonneg`
then recover the complete native initial series without interchanging an
infinite sum and an integral.

The representation-neutral theorem needs only
`Proposition325InitialApproximation data` and the explicit equality between
`data.initialOneParticleDensity` and the supplied initial law's one-particle
density.  The established theorem keeps its exact equation-(3.16) and
`MatchesInitialLaw` signature and projects only `h316.1` and `hinitial.1`
forward.  The five lexical imports directly own fixed-coefficient
summability, fixed-sector inclusion-exclusion, the aggregate source
predicate, the initial-density rewrites, and the neutral premise type.

Both public conclusions are whole aggregate identities on every admissible
carrier (in fact, the analytic identity is established for every `s`).  They
assume or conclude no representation for an individual `H0`, never extract a
term from an aggregate equality, and make no pointwise claim at hard-sphere
contact.  This module constructs neither the equation-(3.15) cumulant
expansion nor equation-(3.18)'s zero layer, a truncation or flow match, a
ConsumerView, the full printed equation (5.79), equations (5.81)--(5.82),
Proposition 5.18, a zero-time rate, `B0`, nor Theorem 1.  The neutral theorem
and its exact premise reduction are Lean-derived and are not printed
verbatim.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Combinatorics Boltzmann.Estimates Boltzmann.Molecule
  Boltzmann.Statistical MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

set_option autoImplicit false
set_option warningAsError true

private def emptyPaperLabelSubset (s : ℕ) : PaperLabelSubset s :=
  ⟨∅, by simp⟩

private noncomputable def equation579LayerZeroFixedNInclusionExclusionAggregate
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters) (n : ℕ)
    (z : PaperConfiguration d s) : ℝ :=
  oneParticleTensorComplement (data.fA 0) ∅ z *
    ∑ H1 : PaperLabelSubset s,
      equation579FixedNRealCoefficient data (emptyPaperLabelSubset s) n H1 z *
        ((-1 : ℝ) ^ H1.1.card *
          ∏ edge ∈ equation579UnorderedPenrosePossibleEdges H1,
            (1 - penroseEventIndicator
              (equation579UnorderedPenroseCloseEvent
                z parameters.epsilon edge)))

private noncomputable def
    equation579LayerZeroFixedNUnweightedInclusionExclusionAggregate
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters) (n : ℕ)
    (z : PaperConfiguration d s) : ℝ :=
  oneParticleTensorComplement (data.fA 0) ∅ z *
    ∑ H1 : PaperLabelSubset s,
      (equation579PaperExternalIndicator
        H1 z parameters.epsilon).toReal *
        ((-1 : ℝ) ^ H1.1.card *
          ∏ edge ∈ equation579UnorderedPenrosePossibleEdges H1,
            (1 - penroseEventIndicator
              (equation579UnorderedPenroseCloseEvent
                z parameters.epsilon edge))) *
        (equation579FixedNTailCoverageIntegral
          (n := n) H1 z parameters.epsilon
            data.initialOneParticleDensity).toReal

private theorem
    equation579LayerZeroFixedNInclusionExclusionAggregate_eq_weight_mul_unweighted
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters) (n : ℕ)
    (z : PaperConfiguration d s) :
    equation579LayerZeroFixedNInclusionExclusionAggregate data n z =
      equation579FixedNRealGrandCanonicalWeight d parameters.epsilon
          data.initialOneParticleDensity n *
        equation579LayerZeroFixedNUnweightedInclusionExclusionAggregate
          data n z := by
  classical
  unfold equation579LayerZeroFixedNInclusionExclusionAggregate
    equation579LayerZeroFixedNUnweightedInclusionExclusionAggregate
    equation579FixedNRealCoefficient emptyPaperLabelSubset
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  rw [Finset.mul_sum]
  conv_rhs => rw [← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro H1 _
  ring

private theorem summable_finset_sum
    {ι κ : Type*}
    (term : ι → κ → ℝ)
    (hsummable : ∀ index, Summable (term index))
    (indices : Finset ι) :
    Summable (fun k ↦ ∑ index ∈ indices, term index k) := by
  classical
  induction indices using Finset.induction_on with
  | empty => simp
  | @insert index indices not_mem inductionHypothesis =>
      simpa [Finset.sum_insert not_mem] using
        (hsummable index).add inductionHypothesis

private theorem summable_fintype_sum
    {ι κ : Type*} [Fintype ι]
    (term : ι → κ → ℝ)
    (hsummable : ∀ index, Summable (term index)) :
    Summable (fun k ↦ ∑ index, term index k) := by
  simpa using summable_finset_sum term hsummable Finset.univ

private theorem tsum_fintype_sum_eq_sum_tsum
    {ι κ : Type*} [Fintype ι]
    (term : ι → κ → ℝ)
    (hsummable : ∀ index, Summable (term index)) :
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
            (hsummable index).tsum_add
              (summable_finset_sum term hsummable indices)
          _ = ∑ item ∈ insert index indices, ∑' k, term item k := by
            rw [inductionHypothesis, Finset.sum_insert not_mem]
  simpa using exchange Finset.univ

private theorem
    summable_equation579LayerZeroFixedNInclusionExclusionAggregate
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    (hinitialApprox : Proposition325InitialApproximation data)
    (z : PaperConfiguration d s) :
    Summable (fun n : ℕ ↦
      equation579LayerZeroFixedNInclusionExclusionAggregate data n z) := by
  classical
  unfold equation579LayerZeroFixedNInclusionExclusionAggregate
  apply Summable.mul_left
  apply summable_fintype_sum
  intro H1
  exact (summable_equation579FixedNRealCoefficient_of_initialApproximation
    hinitialApprox (emptyPaperLabelSubset s) H1 z).mul_right _

private theorem
    tsum_equation579LayerZeroFixedNInclusionExclusionAggregate_eq_layerZero
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    (hinitialApprox : Proposition325InitialApproximation data)
    (z : PaperConfiguration d s) :
    (∑' n : ℕ,
      equation579LayerZeroFixedNInclusionExclusionAggregate data n z) =
      equation579LayerZeroInclusionExclusionAggregate data z := by
  classical
  let sign : PaperLabelSubset s → ℝ := fun H1 ↦
    (-1 : ℝ) ^ H1.1.card *
      ∏ edge ∈ equation579UnorderedPenrosePossibleEdges H1,
        (1 - penroseEventIndicator
          (equation579UnorderedPenroseCloseEvent
            z parameters.epsilon edge))
  let term : PaperLabelSubset s → ℕ → ℝ := fun H1 n ↦
    equation579FixedNRealCoefficient
      data (emptyPaperLabelSubset s) n H1 z * sign H1
  have hterm : ∀ H1, Summable (term H1) := by
    intro H1
    exact (summable_equation579FixedNRealCoefficient_of_initialApproximation
      hinitialApprox (emptyPaperLabelSubset s) H1 z).mul_right (sign H1)
  unfold equation579LayerZeroFixedNInclusionExclusionAggregate
    equation579LayerZeroInclusionExclusionAggregate
  change
    (∑' n : ℕ,
      oneParticleTensorComplement (data.fA 0) ∅ z *
        ∑ H1 : PaperLabelSubset s, term H1 n) =
      ∑ H1 : PaperLabelSubset s,
        (oneParticleTensorComplement (data.fA 0) ∅ z *
          (grandCanonicalWeightedEquation579PaperExternalCoverageSeries
            H1 z parameters.epsilon data.initialOneParticleDensity).toReal) *
          sign H1
  rw [(summable_fintype_sum term hterm).tsum_mul_left,
    tsum_fintype_sum_eq_sum_tsum term hterm]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro H1 _
  rw [(summable_equation579FixedNRealCoefficient_of_initialApproximation
    hinitialApprox (emptyPaperLabelSubset s) H1 z).tsum_mul_right]
  rw [tsum_equation579FixedNRealCoefficient_eq_toReal_ambientSeries_of_initialApproximation
    hinitialApprox (emptyPaperLabelSubset s) H1 z]
  simp only [emptyPaperLabelSubset, Finset.univ_eq_empty,
    Finset.prod_empty, one_mul]
  ring

private theorem correlationRescaling_mul_activity_add
    (d s n : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    correlationRescaling d epsilon s *
        boltzmannGradActivity d epsilon ^ (s + n) =
      boltzmannGradActivity d epsilon ^ n := by
  let x : ℝ≥0∞ := ENNReal.ofReal epsilon
  have hx0 : x ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hepsilon)
  unfold correlationRescaling boltzmannGradActivity
  change x ^ ((d - 1) * s) * ((x⁻¹) ^ (d - 1)) ^ (s + n) =
    ((x⁻¹) ^ (d - 1)) ^ n
  rw [pow_add, ← pow_mul, Nat.mul_comm (d - 1) s]
  rw [← ENNReal.inv_pow]
  exact ENNReal.mul_inv_cancel_left (pow_ne_zero _ hx0)
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

private theorem productDensity_appendConfiguration
    {d s n : ℕ} (f0 : Boltzmann.PhasePoint d → ℝ≥0∞)
    (z : Boltzmann.Configuration d s)
    (zTail : Boltzmann.Configuration d n) :
    productDensity f0 (appendConfiguration z zTail) =
      productDensity f0 z * productDensity f0 zTail := by
  unfold productDensity
  rw [Fin.prod_univ_add]
  simp only [appendConfiguration_castAdd, appendConfiguration_natAdd]

private theorem fullNonoverlapTailLIntegral_le_one
    {d s n : ℕ} (z : Boltzmann.Configuration d s) (epsilon : ℝ)
    (f0 : OneParticleProbabilityDensity d) :
    (∫⁻ zTail : Boltzmann.Configuration d n,
      nonoverlapIndicator d (s + n) epsilon
          (appendConfiguration z zTail) *
        productDensity (fun w ↦ f0 w) zTail ∂volume) ≤ 1 := by
  calc
    (∫⁻ zTail : Boltzmann.Configuration d n,
      nonoverlapIndicator d (s + n) epsilon
          (appendConfiguration z zTail) *
        productDensity (fun w ↦ f0 w) zTail ∂volume) ≤
        ∫⁻ zTail : Boltzmann.Configuration d n,
          productDensity (fun w ↦ f0 w) zTail ∂volume := by
      apply lintegral_mono
      intro zTail
      have hindicator : nonoverlapIndicator d (s + n) epsilon
          (appendConfiguration z zTail) ≤ 1 := by
        classical
        unfold nonoverlapIndicator
        split <;> simp
      calc
        nonoverlapIndicator d (s + n) epsilon
              (appendConfiguration z zTail) *
            productDensity (fun w ↦ f0 w) zTail ≤
            1 * productDensity (fun w ↦ f0 w) zTail :=
          mul_le_mul_left hindicator _
        _ = productDensity (fun w ↦ f0 w) zTail := one_mul _
    _ = 1 := lintegral_productDensity_eq_one f0

private theorem fullNonoverlapTailLIntegral_toReal_eq_integral
    {d s n : ℕ} (z : Boltzmann.Configuration d s) (epsilon : ℝ)
    (f0 : OneParticleProbabilityDensity d) :
    (∫⁻ zTail : Boltzmann.Configuration d n,
      nonoverlapIndicator d (s + n) epsilon
          (appendConfiguration z zTail) *
        productDensity (fun w ↦ f0 w) zTail ∂volume).toReal =
      ∫ zTail : Boltzmann.Configuration d n,
        (nonoverlapIndicator d (s + n) epsilon
          (appendConfiguration z zTail)).toReal *
            (productDensity (fun w ↦ f0 w) zTail).toReal ∂volume := by
  simp_rw [← ENNReal.toReal_mul]
  symm
  apply integral_toReal
  · have happend : Measurable
        (fun zTail : Boltzmann.Configuration d n ↦
          appendConfiguration z zTail) := by
      unfold appendConfiguration
      fun_prop
    exact ((measurable_nonoverlapIndicator d (s + n) epsilon).comp
      happend |>.mul
        (measurable_productDensity f0.measurable_toFun)).aemeasurable
  · exact ae_lt_top'
      (((measurable_nonoverlapIndicator d (s + n) epsilon).comp
        (by
          unfold appendConfiguration
          fun_prop) |>.mul
          (measurable_productDensity f0.measurable_toFun)).aemeasurable)
      (ne_top_of_le_ne_top ENNReal.one_ne_top
        (fullNonoverlapTailLIntegral_le_one z epsilon f0))

private theorem productDensity_initialOneParticleDensity_ne_top
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    (hinitialApprox : Proposition325InitialApproximation data)
    (z : Boltzmann.Configuration d s) :
    productDensity (fun w ↦ data.initialOneParticleDensity w) z ≠ ⊤ := by
  unfold productDensity
  exact ENNReal.prod_ne_top fun label _ ↦ by
    change data.initialOneParticleDensity (z label) ≠ ⊤
    rw [initialOneParticleDensity_eq_ofReal_fA_zero_of_initialApproximation
      hinitialApprox]
    exact ENNReal.ofReal_ne_top

private theorem oneParticleTensorComplement_empty_eq_productDensity_toReal
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    (hinitialApprox : Proposition325InitialApproximation data)
    (z : Boltzmann.Configuration d s) :
    oneParticleTensorComplement (data.fA 0) ∅
        ((paperConfigurationMeasurableEquiv d s).symm z) =
      (productDensity
        (fun w ↦ data.initialOneParticleDensity w) z).toReal := by
  rw [oneParticleTensorComplement_empty_symm_apply]
  unfold productDensity
  rw [ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro label _
  exact
    (initialOneParticleDensity_toReal_eq_fA_zero_of_initialApproximation
      hinitialApprox (z label)).symm

private theorem correlationRescaling_mul_fixedInitialSectorTailIntegral
    {d s n : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (f0 : OneParticleProbabilityDensity d)
    (z : Boltzmann.Configuration d s)
    (hheadFinite : productDensity (fun w ↦ f0 w) z ≠ ⊤) :
    correlationRescaling d epsilon s * inverseFactorial n *
        (∫⁻ zTail : Boltzmann.Configuration d n,
          initialSectorDensity epsilon f0
            (appendConfiguration z zTail) ∂volume) =
      productDensity (fun w ↦ f0 w) z *
        ((grandCanonicalPartitionFunction d epsilon f0)⁻¹ *
          inverseFactorial n * boltzmannGradActivity d epsilon ^ n) *
        (∫⁻ zTail : Boltzmann.Configuration d n,
          nonoverlapIndicator d (s + n) epsilon
              (appendConfiguration z zTail) *
            productDensity (fun w ↦ f0 w) zTail ∂volume) := by
  have hpartitionInv :
      (grandCanonicalPartitionFunction d epsilon f0)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr
      (grandCanonicalPartitionFunction_ne_zero d epsilon f0)
  have hactivity : boltzmannGradActivity d epsilon ^ (s + n) ≠ ⊤ :=
    ENNReal.pow_ne_top (boltzmannGradActivity_ne_top d hepsilon)
  let constant : ℝ≥0∞ :=
    (grandCanonicalPartitionFunction d epsilon f0)⁻¹ *
      boltzmannGradActivity d epsilon ^ (s + n) *
        productDensity (fun w ↦ f0 w) z
  have hconstant : constant ≠ ⊤ := by
    unfold constant
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top hpartitionInv hactivity) hheadFinite
  have hintegral :
      (∫⁻ zTail : Boltzmann.Configuration d n,
        initialSectorDensity epsilon f0
          (appendConfiguration z zTail) ∂volume) =
        constant *
          (∫⁻ zTail : Boltzmann.Configuration d n,
            nonoverlapIndicator d (s + n) epsilon
                (appendConfiguration z zTail) *
              productDensity (fun w ↦ f0 w) zTail ∂volume) := by
    simp_rw [initialSectorDensity_eq, productDensity_appendConfiguration]
    rw [← lintegral_const_mul' constant _ hconstant]
    apply lintegral_congr
    intro zTail
    unfold constant
    ac_rfl
  rw [hintegral]
  calc
    correlationRescaling d epsilon s * inverseFactorial n *
          (constant *
            (∫⁻ zTail : Boltzmann.Configuration d n,
              nonoverlapIndicator d (s + n) epsilon
                  (appendConfiguration z zTail) *
                productDensity (fun w ↦ f0 w) zTail ∂volume)) =
        ((grandCanonicalPartitionFunction d epsilon f0)⁻¹ *
          inverseFactorial n *
          productDensity (fun w ↦ f0 w) z) *
          (correlationRescaling d epsilon s *
            boltzmannGradActivity d epsilon ^ (s + n)) *
          (∫⁻ zTail : Boltzmann.Configuration d n,
            nonoverlapIndicator d (s + n) epsilon
                (appendConfiguration z zTail) *
              productDensity (fun w ↦ f0 w) zTail ∂volume) := by
      unfold constant
      ac_rfl
    _ = ((grandCanonicalPartitionFunction d epsilon f0)⁻¹ *
          inverseFactorial n *
          productDensity (fun w ↦ f0 w) z) *
          boltzmannGradActivity d epsilon ^ n *
          (∫⁻ zTail : Boltzmann.Configuration d n,
            nonoverlapIndicator d (s + n) epsilon
                (appendConfiguration z zTail) *
              productDensity (fun w ↦ f0 w) zTail ∂volume) := by
      rw [correlationRescaling_mul_activity_add d s n hepsilon]
    _ = productDensity (fun w ↦ f0 w) z *
          ((grandCanonicalPartitionFunction d epsilon f0)⁻¹ *
            inverseFactorial n * boltzmannGradActivity d epsilon ^ n) *
          (∫⁻ zTail : Boltzmann.Configuration d n,
            nonoverlapIndicator d (s + n) epsilon
                (appendConfiguration z zTail) *
              productDensity (fun w ↦ f0 w) zTail ∂volume) := by
      ac_rfl

private theorem fixedInitialSectorNative_ne_top
    {d s n : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {initial : Proposition325InitialLaw d parameters}
    (hinitialApprox : Proposition325InitialApproximation data)
    (hinitialDensity :
      data.initialOneParticleDensity = initial.oneParticleDensity)
    (z : Boltzmann.Configuration d s) :
    correlationRescaling d parameters.epsilon s * inverseFactorial n *
        (∫⁻ zTail : Boltzmann.Configuration d n,
          initialSectorDensity parameters.epsilon
            initial.oneParticleDensity
            (appendConfiguration z zTail) ∂volume) ≠ ⊤ := by
  rw [← hinitialDensity]
  rw [correlationRescaling_mul_fixedInitialSectorTailIntegral
    parameters.epsilon_positive data.initialOneParticleDensity z
      (productDensity_initialOneParticleDensity_ne_top hinitialApprox z)]
  apply ENNReal.mul_ne_top
  · apply ENNReal.mul_ne_top
    · exact productDensity_initialOneParticleDensity_ne_top hinitialApprox z
    · exact ENNReal.mul_ne_top
        (ENNReal.mul_ne_top
          (ENNReal.inv_ne_top.mpr
            (grandCanonicalPartitionFunction_ne_zero d parameters.epsilon
              data.initialOneParticleDensity))
          (by
            unfold inverseFactorial
            exact ENNReal.inv_ne_top.mpr (by
              exact_mod_cast Nat.factorial_ne_zero n)))
        (ENNReal.pow_ne_top
          (boltzmannGradActivity_ne_top d parameters.epsilon_positive))
  · exact ne_top_of_le_ne_top ENNReal.one_ne_top
      (fullNonoverlapTailLIntegral_le_one z parameters.epsilon
        data.initialOneParticleDensity)

private theorem equation579FixedNInclusionExclusionSector_ae_eq_initialSectorDensity
    {d s n : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {initial : Proposition325InitialLaw d parameters}
    (hinitialApprox : Proposition325InitialApproximation data)
    (hinitialDensity :
      data.initialOneParticleDensity = initial.oneParticleDensity) :
    (fun z : Boltzmann.Configuration d s ↦
      oneParticleTensorComplement (data.fA 0) ∅
          ((paperConfigurationMeasurableEquiv d s).symm z) *
        equation579FixedNRealGrandCanonicalWeight
          d parameters.epsilon data.initialOneParticleDensity n *
        (∑ H1 : PaperLabelSubset s,
          (equation579PaperExternalIndicator H1
              ((paperConfigurationMeasurableEquiv d s).symm z)
              parameters.epsilon).toReal *
            ((-1 : ℝ) ^ H1.1.card *
              ∏ edge ∈ equation579UnorderedPenrosePossibleEdges H1,
                (1 - penroseEventIndicator
                  (equation579UnorderedPenroseCloseEvent
                    ((paperConfigurationMeasurableEquiv d s).symm z)
                      parameters.epsilon edge))) *
            (equation579FixedNTailCoverageIntegral
              (n := n) H1
                ((paperConfigurationMeasurableEquiv d s).symm z)
                parameters.epsilon
                data.initialOneParticleDensity).toReal)) =ᵐ[volume]
      fun z : Boltzmann.Configuration d s ↦
        (correlationRescaling d parameters.epsilon s * inverseFactorial n *
          ∫⁻ zTail : Boltzmann.Configuration d n,
            initialSectorDensity parameters.epsilon
              initial.oneParticleDensity
              (appendConfiguration z zTail) ∂volume).toReal := by
  have hcore :=
    equation579FixedNH1TailIntegralSum_ae_eq_fullNonoverlapIntegral
      (s := s) (n := n) parameters.epsilon_positive
        data.initialOneParticleDensity
  filter_upwards [hcore] with z hz
  rw [hz]
  rw [oneParticleTensorComplement_empty_eq_productDensity_toReal
    hinitialApprox z]
  rw [← fullNonoverlapTailLIntegral_toReal_eq_integral
    z parameters.epsilon data.initialOneParticleDensity]
  unfold equation579FixedNRealGrandCanonicalWeight
  rw [← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
  rw [← correlationRescaling_mul_fixedInitialSectorTailIntegral
    parameters.epsilon_positive data.initialOneParticleDensity z
      (productDensity_initialOneParticleDensity_ne_top hinitialApprox z)]
  rw [hinitialDensity]

private theorem aggregateInitialSeries_of_fixedNCertificate
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {initial : Proposition325InitialLaw d parameters}
    (hinitialApprox : Proposition325InitialApproximation data)
    (hinitialDensity :
      data.initialOneParticleDensity = initial.oneParticleDensity)
    (hfixed : ∀ (s n : ℕ),
      ∀ᵐ z : PaperConfiguration d s ∂volume,
        0 ≤ equation579LayerZeroFixedNInclusionExclusionAggregate data n z ∧
          ENNReal.ofReal
              (equation579LayerZeroFixedNInclusionExclusionAggregate
                data n z) =
            correlationRescaling d parameters.epsilon s *
              inverseFactorial n *
                ∫⁻ zTail : Boltzmann.Configuration d n,
                  initialSectorDensity parameters.epsilon
                    data.initialOneParticleDensity
                    (appendConfiguration
                      (paperConfigurationToConfiguration z) zTail) ∂volume) :
    Proposition518Equation579AggregateInitialSeriesIdentity data initial := by
  intro s _hs1 _hsA
  have hall : ∀ᵐ z : PaperConfiguration d s ∂volume,
      ∀ n : ℕ,
        0 ≤ equation579LayerZeroFixedNInclusionExclusionAggregate data n z ∧
          ENNReal.ofReal
              (equation579LayerZeroFixedNInclusionExclusionAggregate
                data n z) =
            correlationRescaling d parameters.epsilon s *
              inverseFactorial n *
                ∫⁻ zTail : Boltzmann.Configuration d n,
                  initialSectorDensity parameters.epsilon
                    data.initialOneParticleDensity
                    (appendConfiguration
                      (paperConfigurationToConfiguration z) zTail) ∂volume := by
    apply MeasureTheory.ae_all_iff.mpr
    intro n
    exact hfixed s n
  have hpaper :
      (fun z : PaperConfiguration d s ↦
        equation579LayerZeroInclusionExclusionAggregate data z) =ᵐ[volume]
      fun z : PaperConfiguration d s ↦
        equation579ZeroTimeInitialSeriesRealAggregate parameters initial
          (paperConfigurationToConfiguration z) := by
    filter_upwards [hall] with z hz
    let native : ℕ → ℝ≥0∞ := fun n ↦
      correlationRescaling d parameters.epsilon s * inverseFactorial n *
        ∫⁻ zTail : Boltzmann.Configuration d n,
          initialSectorDensity parameters.epsilon
            data.initialOneParticleDensity
            (appendConfiguration
              (paperConfigurationToConfiguration z) zTail) ∂volume
    have hsummable :=
      summable_equation579LayerZeroFixedNInclusionExclusionAggregate
        hinitialApprox z
    have hnonnegative : ∀ n : ℕ,
        0 ≤ equation579LayerZeroFixedNInclusionExclusionAggregate data n z :=
      fun n ↦ (hz n).1
    have hnative :
        ENNReal.ofReal
            (∑' n : ℕ,
              equation579LayerZeroFixedNInclusionExclusionAggregate
                data n z) =
          ∑' n : ℕ, native n := by
      calc
        ENNReal.ofReal
              (∑' n : ℕ,
                equation579LayerZeroFixedNInclusionExclusionAggregate
                  data n z) =
            ∑' n : ℕ,
              ENNReal.ofReal
                (equation579LayerZeroFixedNInclusionExclusionAggregate
                  data n z) :=
          ENNReal.ofReal_tsum_of_nonneg hnonnegative hsummable
        _ = ∑' n : ℕ, native n := by
          apply tsum_congr
          intro n
          exact (hz n).2
    have hsumNonnegative : 0 ≤
        ∑' n : ℕ,
          equation579LayerZeroFixedNInclusionExclusionAggregate data n z :=
      tsum_nonneg hnonnegative
    have hreal := congrArg ENNReal.toReal hnative
    dsimp only [native] at hreal
    calc
      equation579LayerZeroInclusionExclusionAggregate data z =
          ∑' n : ℕ,
            equation579LayerZeroFixedNInclusionExclusionAggregate
              data n z :=
        (tsum_equation579LayerZeroFixedNInclusionExclusionAggregate_eq_layerZero
          hinitialApprox z).symm
      _ = equation579ZeroTimeInitialSeriesRealAggregate parameters initial
          (paperConfigurationToConfiguration z) := by
        unfold equation579ZeroTimeInitialSeriesRealAggregate
        rw [← hinitialDensity]
        rw [← ENNReal.tsum_mul_left]
        simpa only [ENNReal.toReal_ofReal hsumNonnegative, mul_assoc] using hreal
  have hsymm :=
    ((measurePreserving_paperConfigurationToConfiguration d s).symm)
      |>.quasiMeasurePreserving.ae_eq_comp hpaper
  filter_upwards [hsymm] with z hz
  change equation579LayerZeroInclusionExclusionAggregate data
      ((paperConfigurationMeasurableEquiv d s).symm z) =
    equation579ZeroTimeInitialSeriesRealAggregate parameters initial
      (paperConfigurationToConfiguration
        ((paperConfigurationMeasurableEquiv d s).symm z)) at hz
  calc
    equation579LayerZeroInclusionExclusionAggregate data
          ((paperConfigurationMeasurableEquiv d s).symm z) =
        equation579ZeroTimeInitialSeriesRealAggregate parameters initial
          (paperConfigurationToConfiguration
            ((paperConfigurationMeasurableEquiv d s).symm z)) := hz
    _ = equation579ZeroTimeInitialSeriesRealAggregate parameters initial z := by
      congr 1

private theorem equation579LayerZeroFixedNCertificate
    {d s n : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {initial : Proposition325InitialLaw d parameters}
    (hinitialApprox : Proposition325InitialApproximation data)
    (hinitialDensity :
      data.initialOneParticleDensity = initial.oneParticleDensity) :
    ∀ᵐ z : PaperConfiguration d s ∂volume,
      0 ≤ equation579LayerZeroFixedNInclusionExclusionAggregate data n z ∧
        ENNReal.ofReal
            (equation579LayerZeroFixedNInclusionExclusionAggregate data n z) =
          correlationRescaling d parameters.epsilon s * inverseFactorial n *
            ∫⁻ zTail : Boltzmann.Configuration d n,
              initialSectorDensity parameters.epsilon
                data.initialOneParticleDensity
                (appendConfiguration
                  (paperConfigurationToConfiguration z) zTail) ∂volume := by
  have hsector :=
    equation579FixedNInclusionExclusionSector_ae_eq_initialSectorDensity
      (s := s) (n := n) hinitialApprox hinitialDensity
  have hsectorPaper :=
    (measurePreserving_paperConfigurationToConfiguration d s)
      |>.quasiMeasurePreserving.ae_eq_comp hsector
  filter_upwards [hsectorPaper] with z hz
  simp only [Function.comp_apply] at hz
  have hinverse :
      (paperConfigurationMeasurableEquiv d s).symm
          (paperConfigurationToConfiguration z) = z := by
    change (paperConfigurationMeasurableEquiv d s).symm
        ((paperConfigurationMeasurableEquiv d s) z) = z
    exact MeasurableEquiv.symm_apply_apply _ _
  rw [hinverse, ← hinitialDensity] at hz
  have hfixed :
      equation579LayerZeroFixedNInclusionExclusionAggregate data n z =
        oneParticleTensorComplement (data.fA 0) ∅ z *
          equation579FixedNRealGrandCanonicalWeight
            d parameters.epsilon data.initialOneParticleDensity n *
          (∑ H1 : PaperLabelSubset s,
            (equation579PaperExternalIndicator H1
                z parameters.epsilon).toReal *
              ((-1 : ℝ) ^ H1.1.card *
                ∏ edge ∈ equation579UnorderedPenrosePossibleEdges H1,
                  (1 - penroseEventIndicator
                    (equation579UnorderedPenroseCloseEvent
                      z parameters.epsilon edge))) *
              (equation579FixedNTailCoverageIntegral
                (n := n) H1 z parameters.epsilon
                  data.initialOneParticleDensity).toReal) := by
    rw [equation579LayerZeroFixedNInclusionExclusionAggregate_eq_weight_mul_unweighted]
    unfold equation579LayerZeroFixedNUnweightedInclusionExclusionAggregate
    ring
  rw [hfixed, hz]
  have hne := fixedInitialSectorNative_ne_top
    (s := s) (n := n) hinitialApprox hinitialDensity
      (paperConfigurationToConfiguration z)
  rw [← hinitialDensity] at hne
  exact ⟨ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hne⟩

/-- The initial-value clause of equation (3.16), the fixed-sector
inclusion-exclusion identity, and an explicit one-particle-density equality
prove the complete aggregate equation-(5.79) source.  No individual `H0`
representation is inferred. -/
theorem
    proposition518Equation579AggregateInitialSeriesIdentity_of_initialApproximation
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {initial : Proposition325InitialLaw d parameters}
    (hinitialApprox : Proposition325InitialApproximation data)
    (hinitialDensity :
      data.initialOneParticleDensity = initial.oneParticleDensity) :
    Proposition518Equation579AggregateInitialSeriesIdentity data initial := by
  exact aggregateInitialSeries_of_fixedNCertificate
    hinitialApprox hinitialDensity
    (fun _s _n ↦
      equation579LayerZeroFixedNCertificate hinitialApprox hinitialDensity)

/-- The established equation-(3.16) and initial-law interface delegates
forward to the representation-neutral aggregate source. -/
theorem proposition518Equation579AggregateInitialSeriesIdentity
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    {initial : Proposition325InitialLaw d parameters}
    (h316 : Proposition325Equation316 data classes integrals)
    (hinitial : data.MatchesInitialLaw initial) :
    Proposition518Equation579AggregateInitialSeriesIdentity data initial := by
  exact
    proposition518Equation579AggregateInitialSeriesIdentity_of_initialApproximation
      h316.1 hinitial.1

end

end Boltzmann.Main
