module

public import Boltzmann.Estimates.PageSixtyTwoFinalRateAbsorption
public import Boltzmann.Estimates.Proposition325ExactRootFiberMainEstimateContextBoundary
public import Boltzmann.Estimates.Proposition325RepresentationNeutralMainEstimates
public import Boltzmann.Estimates.TwoParticle
public import Boltzmann.Main.Proposition325LayerZeroCumulantExpansionBoundary
public import Boltzmann.Main.Proposition518Equation579AggregateInitialSeriesBoundary
public import Boltzmann.Main.Proposition518Equation579H0FAZeroCumulantMaxwellianExcludedOverlapLogRate
public import Boltzmann.Main.Proposition518Equation579RawAggregateCumulantRate
public import Boltzmann.Main.StatementCandidate
public import Boltzmann.Molecule.CumulantFormula
public import Boltzmann.Molecule.InitialLinkFactor
public import Boltzmann.Molecule.Proposition325InitialDensityBridge
public import Boltzmann.Molecule.Proposition325RepresentationNeutralConsumerView
public import Boltzmann.Statistical.CorrelationError

/-!
# Representation-neutral raw-aggregate layer-zero boundary

## Source map

Equation (1.18), printed on page 6, compares the rescaled correlation with
the product density restricted to the hard-sphere nonoverlap domain.  The
finite initial spatial-density bound used below is a supplied analytic
premise; this module does not derive or use the equation-(1.16) Maxwellian
bound.

Equation (1.32), printed on page 14, fixes the paper's hierarchy scales around
the fixed layer count used here; this module does not construct that hierarchy.
Equation (1.34) on the same page fixes the target exponent `paperTheta d`.
Equation (3.15), printed on page 34, is the complete finite layer-zero cumulant
aggregate, and only the initial-value clause of equation (3.16) identifies its
empty-complement tensor with the normalized initial one-particle density.

Equation (5.70), printed on page 54, is the layer-zero cumulant target.
Equations (5.74)--(5.80), printed on page 55, motivate the supplied whole raw
Penrose aggregate representation and the imported aggregate-gap rate.  The
latter is a corrected Lean-derived route toward equations (5.81)--(5.82) on
printed page 56, not a proof of either displayed estimate verbatim.  Step 5
on printed page 62 supplies the independent excluded-overlap rate and the
final finite-power absorption pattern.

The structural theorem compares the complete layer-zero aggregate directly
with the nonoverlap product.  It bounds the equation-(1.18) integrand by the
unrestricted-product gap plus exactly one literal excluded-overlap integral;
it does not pass through a correlation, truncated correlation, or layer-zero
truncation match.  The aggregate is real-valued and may be negative.
Embedding it with `ENNReal.ofReal` clips a negative value to zero, so the
proof explicitly establishes that this clipping can only decrease its
distance to the nonnegative product density.  No aggregate nonnegativity is
assumed or inferred.

The fixed-scale theorem assigns the same midpoint exponent to the aggregate
gap and excluded-overlap terms.  A literal `Fin 2` family absorbs those two
powers into the paper exponent, and every bound is applied to the same
`parameters.epsilon`.

## Representation boundary, imports, and nonclaims

The raw aggregate representation is a supplied whole-aggregate equality.  It
is used only in the forward aggregate-gap theorem and is never projected to
an individual cumulant or retained carrier.  The representation-neutral view
is used only through `initialApproximation`; no legacy class enumeration,
integral realization, equation-(3.16) package, reverse representation, or
formula package is constructed.

The imports are explicit owners for the finite-power absorption, common
context and neutral main-estimate projections, spatial-density predicate,
layer-zero boundary, excluded-overlap and raw-gap rates, raw-representation
API, paper exponent, cumulant carriers and norms, initial-link exponent,
initial-density bridge, neutral consumer view, and equation-(1.18) integrand.
No public signature depends on a merely transitive exposure of those APIs.

The initial spatial-density bound and whole raw representation remain
premises.  This module constructs no raw representation, truncation match,
initial law, hard-sphere flow, common context or family, positive-time
estimate, individual version of equation (5.79), equation (5.81), complete
equation (5.82), Proposition 5.18, or Theorem 1.  It does not use the
zero-layer clause of equation (3.18), a zero-time boundary, an aggregate-to-
termwise inference, or any common-to-legacy representation map.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Combinatorics Boltzmann.Estimates Boltzmann.Molecule
  Boltzmann.Statistical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

private theorem absoluteDifference_indicator_le
    {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (indicator : ℝ≥0∞)
    (hindicator : indicator = 0 ∨ indicator = 1) :
    absoluteDifference a (b * indicator) ≤
      ENNReal.ofReal |a.toReal - b.toReal| + b * (1 - indicator) := by
  rcases hindicator with rfl | rfl
  · simp only [mul_zero, tsub_zero, mul_one]
    rw [show absoluteDifference a 0 = a by
      simp [absoluteDifference]]
    calc
      a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal ha).symm
      _ ≤ ENNReal.ofReal (|a.toReal - b.toReal| + b.toReal) := by
        apply ENNReal.ofReal_le_ofReal
        have habs := le_abs_self (a.toReal - b.toReal)
        linarith
      _ = ENNReal.ofReal |a.toReal - b.toReal| + b := by
        rw [ENNReal.ofReal_add (abs_nonneg _) ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hb]
  · simp only [mul_one, tsub_self, mul_zero, add_zero]
    exact (absoluteDifference_eq_ofReal_abs ha hb).le

private theorem indicator_zero_or_one
    (d s : ℕ) (epsilon : ℝ) (z : Boltzmann.Configuration d s) :
    nonoverlapIndicator d s epsilon z = 0 ∨
      nonoverlapIndicator d s epsilon z = 1 := by
  by_cases hz : Boltzmann.Nonoverlap epsilon z
  · exact Or.inr (nonoverlapIndicator_of_nonoverlap hz)
  · exact Or.inl (nonoverlapIndicator_of_not_nonoverlap hz)

private theorem excludedFactor_eq_indicator_compl
    {d : ℕ} (f : Boltzmann.PhasePoint d → ℝ≥0∞) (s : ℕ)
    (epsilon : ℝ) :
    (fun z : Boltzmann.Configuration d s ↦
        productDensity f z * (1 - nonoverlapIndicator d s epsilon z)) =
      (Boltzmann.nonoverlapSet d s epsilon)ᶜ.indicator
        (productDensity f) := by
  funext z
  by_cases hz : Boltzmann.Nonoverlap epsilon z
  · have hzmem : z ∉ (Boltzmann.nonoverlapSet d s epsilon)ᶜ := by
      simpa [Boltzmann.nonoverlapSet] using hz
    simp [hzmem, nonoverlapIndicator_of_nonoverlap hz]
  · have hzmem : z ∈ (Boltzmann.nonoverlapSet d s epsilon)ᶜ := by
      simpa [Boltzmann.nonoverlapSet] using hz
    simp [hzmem, nonoverlapIndicator_of_not_nonoverlap hz]

private theorem toReal_ofReal_distance_to_nonnegative_le
    (x : ℝ) (b : ℝ≥0∞) :
    |(ENNReal.ofReal x).toReal - b.toReal| ≤ |x - b.toReal| := by
  by_cases hx : 0 ≤ x
  · rw [ENNReal.toReal_ofReal hx]
  · have hxle : x ≤ 0 := le_of_not_ge hx
    rw [ENNReal.ofReal_of_nonpos hxle]
    simp only [ENNReal.toReal_zero, zero_sub, abs_neg]
    rw [abs_of_nonneg ENNReal.toReal_nonneg,
      abs_of_nonpos (sub_nonpos.mpr (hxle.trans ENNReal.toReal_nonneg))]
    linarith

private theorem productDensity_toReal_eq_fAZero_prod_of_initialApproximation
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    (hinitial : Proposition325InitialApproximation data)
    (z : Boltzmann.Configuration d s) :
    (productDensity data.initialOneParticleDensity z).toReal =
      ∏ i : Fin s, data.fA 0 (z i) := by
  unfold productDensity
  rw [ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact
    initialOneParticleDensity_toReal_eq_fA_zero_of_initialApproximation
      hinitial (z i)

/-- The complete layer-zero aggregate's equation-(1.18) boundary integral is
bounded by its unrestricted initial-tensor gap plus exactly one excluded-
overlap integral.  No truncation match or correlation representation is used.
-/
theorem layerZeroCumulantExpansionBoundaryIntegral_le_gap_add_excludedOverlap_of_initialApproximation
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    (hinitial : Proposition325InitialApproximation data) :
    (∫⁻ z : Boltzmann.Configuration d s,
        absoluteDifference
          (ENNReal.ofReal
            (proposition325LayerZeroCumulantExpansion data s
              ((paperConfigurationMeasurableEquiv d s).symm z)))
          (boltzmannProductComparison parameters.epsilon s
            data.initialOneParticleDensity z) ∂volume) ≤
      paperConfigurationL1Norm (fun z : PaperConfiguration d s ↦
        proposition325LayerZeroCumulantExpansion data s z -
          oneParticleTensorComplement (data.fA 0) ∅ z) +
        ∫⁻ z in (Boltzmann.nonoverlapSet d s parameters.epsilon)ᶜ,
          productDensity data.initialOneParticleDensity z ∂volume := by
  let gap : Boltzmann.Configuration d s → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal
      |proposition325LayerZeroCumulantExpansion data s
          ((paperConfigurationMeasurableEquiv d s).symm z) -
        ∏ i : Fin s, data.fA 0 (z i)|
  let excluded : Boltzmann.Configuration d s → ℝ≥0∞ := fun z ↦
    productDensity data.initialOneParticleDensity z *
      (1 - nonoverlapIndicator d s parameters.epsilon z)
  have hproductFinite : ∀ z : Boltzmann.Configuration d s,
      productDensity data.initialOneParticleDensity z ≠ ⊤ := by
    intro z
    unfold productDensity
    exact ENNReal.prod_ne_top fun i _ ↦ by
      rw [data.initialOneParticleDensity_eq_ofReal]
      exact ENNReal.ofReal_ne_top
  have hexcluded : Measurable excluded := by
    exact
      (measurable_productDensity
        data.initialOneParticleDensity.measurable_toFun).mul
      (measurable_const.sub
        (measurable_nonoverlapIndicator d s parameters.epsilon))
  have hpoint : ∀ z : Boltzmann.Configuration d s,
      absoluteDifference
          (ENNReal.ofReal
            (proposition325LayerZeroCumulantExpansion data s
              ((paperConfigurationMeasurableEquiv d s).symm z)))
          (boltzmannProductComparison parameters.epsilon s
            data.initialOneParticleDensity z) ≤
        gap z + excluded z := by
    intro z
    let aggregate : ℝ :=
      proposition325LayerZeroCumulantExpansion data s
        ((paperConfigurationMeasurableEquiv d s).symm z)
    let product : ℝ≥0∞ :=
      productDensity data.initialOneParticleDensity z
    have hbase :=
      absoluteDifference_indicator_le
        (a := ENNReal.ofReal aggregate) (b := product)
        ENNReal.ofReal_ne_top (hproductFinite z)
        (nonoverlapIndicator d s parameters.epsilon z)
        (indicator_zero_or_one d s parameters.epsilon z)
    have hdistance :
        ENNReal.ofReal
            |(ENNReal.ofReal aggregate).toReal - product.toReal| ≤
          gap z := by
      apply ENNReal.ofReal_le_ofReal
      rw [productDensity_toReal_eq_fAZero_prod_of_initialApproximation
        hinitial z]
      have htruncate :=
        toReal_ofReal_distance_to_nonnegative_le aggregate product
      rw [productDensity_toReal_eq_fAZero_prod_of_initialApproximation
        hinitial z] at htruncate
      simpa only [aggregate, product, gap] using htruncate
    unfold boltzmannProductComparison
    exact hbase.trans (add_le_add hdistance le_rfl)
  have hgap :
      (∫⁻ z : Boltzmann.Configuration d s, gap z ∂volume) =
        paperConfigurationL1Norm (fun z : PaperConfiguration d s ↦
          proposition325LayerZeroCumulantExpansion data s z -
            oneParticleTensorComplement (data.fA 0) ∅ z) := by
    rw [paperConfigurationL1Norm_sub_emptyTensor_eq_configuration]
  have hexcludedIntegral :
      (∫⁻ z : Boltzmann.Configuration d s, excluded z ∂volume) =
        ∫⁻ z in (Boltzmann.nonoverlapSet d s parameters.epsilon)ᶜ,
          productDensity data.initialOneParticleDensity z ∂volume := by
    rw [show excluded =
        (Boltzmann.nonoverlapSet d s parameters.epsilon)ᶜ.indicator
          (productDensity data.initialOneParticleDensity) by
      exact excludedFactor_eq_indicator_compl
        data.initialOneParticleDensity s parameters.epsilon]
    exact lintegral_indicator
      (Boltzmann.measurableSet_nonoverlapSet
        d s parameters.epsilon).compl _
  calc
    (∫⁻ z : Boltzmann.Configuration d s,
        absoluteDifference
          (ENNReal.ofReal
            (proposition325LayerZeroCumulantExpansion data s
              ((paperConfigurationMeasurableEquiv d s).symm z)))
          (boltzmannProductComparison parameters.epsilon s
            data.initialOneParticleDensity z) ∂volume) ≤
      ∫⁻ z : Boltzmann.Configuration d s, gap z + excluded z ∂volume :=
        lintegral_mono hpoint
    _ = (∫⁻ z : Boltzmann.Configuration d s, gap z ∂volume) +
        ∫⁻ z : Boltzmann.Configuration d s, excluded z ∂volume :=
      lintegral_add_right' _ hexcluded.aemeasurable
    _ = _ := by rw [hgap, hexcludedIntegral]

private theorem paperTheta_lt_initialLinkUpsilon (d : ℕ) :
    paperTheta d < initialLinkUpsilon d := by
  have hexponent_lt :
      -((d : ℝ) + 8) < (((-(d : ℤ) - 1 : ℤ) : ℤ) : ℝ) := by
    push_cast
    linarith
  calc
    paperTheta d = Real.rpow 3 (-((d : ℝ) + 8)) / 2 := rfl
    _ < Real.rpow 3 (-((d : ℝ) + 8)) := by
      exact div_lt_self (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num)
    _ < Real.rpow 3 (((-(d : ℤ) - 1 : ℤ) : ℤ) : ℝ) :=
      Real.strictMono_rpow_of_base_gt_one (by norm_num) hexponent_lt
    _ = initialLinkUpsilon d := by
      unfold initialLinkUpsilon
      exact Real.rpow_intCast (3 : ℝ) (-(d : ℤ) - 1)

private theorem paperTheta_lt_dimension {d : ℕ} (hd : 2 ≤ d) :
    paperTheta d < (d : ℝ) := by
  have htheta_lt_one : paperTheta d < 1 := by
    rw [paperTheta]
    have hpow_lt_one : Real.rpow (3 : ℝ) (-((d : ℝ) + 8)) < 1 := by
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hpow_pos : 0 < Real.rpow (3 : ℝ) (-((d : ℝ) + 8)) :=
      Real.rpow_pos_of_pos (by norm_num) _
    nlinarith
  have hone_le_d : (1 : ℝ) ≤ d := by
    exact_mod_cast (show 1 ≤ d by omega)
  exact htheta_lt_one.trans_le hone_le_d

/-- At fixed dimension, layer count, and finite initial spatial-density cap,
the initial approximation plus the supplied whole raw aggregate representation
construct the exact layer-zero aggregate boundary. -/
theorem
    exists_pos_proposition325LayerZeroCumulantExpansionBound_of_initialApproximation_of_rawAggregate_of_aeSpatialDensityBound_fixedScales
    (d L : ℕ) (rho : ℝ≥0∞)
    (hd : 2 ≤ d) (hrho_top : rho ≠ ⊤) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.DimensionCompatible d → parameters.L = L →
        parameters.epsilon ≤ epsilon0 →
        ∀ (data : Proposition325Dependencies d parameters),
          Proposition325InitialApproximation data →
          Proposition518Equation579RawAggregateCumulantRepresentation data →
          AESpatialDensityBound
              (fun w ↦ data.initialOneParticleDensity w) rho →
          Proposition325LayerZeroCumulantExpansionBound data := by
  let sourceRate : ℝ :=
    (paperTheta d + min (initialLinkUpsilon d) (d : ℝ)) / 2
  have htargetMin :
      paperTheta d < min (initialLinkUpsilon d) (d : ℝ) :=
    lt_min (paperTheta_lt_initialLinkUpsilon d)
      (paperTheta_lt_dimension hd)
  have htargetSource : paperTheta d < sourceRate := by
    dsimp [sourceRate]
    linarith
  have hsourceMin :
      sourceRate < min (initialLinkUpsilon d) (d : ℝ) := by
    dsimp [sourceRate]
    linarith
  have hsourceUpsilon : sourceRate < initialLinkUpsilon d :=
    hsourceMin.trans_le (min_le_left _ _)
  have hsourceDimension : sourceRate < (d : ℝ) :=
    hsourceMin.trans_le (min_le_right _ _)
  obtain ⟨epsilonGap, hepsilonGap, hgap⟩ :=
    exists_pos_layerZeroCumulantExpansionGapL1_le_epsilonPower_of_rawAggregate_of_initialApproximation_fixedScales
      d L rho hd hrho_top sourceRate hsourceUpsilon hsourceDimension
  obtain ⟨epsilonOverlap, hepsilonOverlap, hoverlap⟩ :=
    exists_pos_lintegral_productDensity_compl_nonoverlapSet_le_rpow_of_aeSpatialDensityBound_of_cast_le_log
      d rho sourceRate (by omega) hrho_top hsourceDimension
  let rates : Fin 2 → ℝ := ![sourceRate, sourceRate]
  have hrates : ∀ i : Fin 2, paperTheta d < rates i := by
    intro i
    fin_cases i <;> simp [rates, htargetSource]
  obtain ⟨epsilonSum, hepsilonSum, hsum⟩ :=
    exists_pos_finset_sum_ofReal_rpow_le_ofReal_rpow
      Finset.univ rates (paperTheta d) (fun i _ ↦ hrates i)
  let epsilon0 : ℝ := min epsilonGap (min epsilonOverlap epsilonSum)
  have hepsilon0 : 0 < epsilon0 :=
    lt_min hepsilonGap (lt_min hepsilonOverlap hepsilonSum)
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro parameters hdimension hL hepsilon data hinitial hrepresentation hrho
  unfold Proposition325LayerZeroCumulantExpansionBound
  intro s hs1 hslog
  have hgapData :=
    hgap parameters hdimension hL
      (hepsilon.trans (min_le_left _ _)) data
      hinitial hrepresentation hs1 hslog hrho
  have hoverlapData :=
    hoverlap parameters.epsilon parameters.epsilon_positive
      (hepsilon.trans ((min_le_right _ _).trans (min_le_left _ _)))
      s hslog data.initialOneParticleDensity hrho
  have hpowers :
      ENNReal.ofReal (parameters.epsilon ^ sourceRate) +
          ENNReal.ofReal (parameters.epsilon ^ sourceRate) ≤
        ENNReal.ofReal (parameters.epsilon ^ paperTheta d) := by
    simpa [rates, Fin.sum_univ_succ] using
      hsum parameters.epsilon parameters.epsilon_positive
        (hepsilon.trans ((min_le_right _ _).trans (min_le_right _ _)))
  exact
    (layerZeroCumulantExpansionBoundaryIntegral_le_gap_add_excludedOverlap_of_initialApproximation
      hinitial).trans
      ((add_le_add hgapData hoverlapData).trans hpowers)

/-- The representation-neutral Proposition-3.25 consumer view supplies the
sole initial clause used by the minimal fixed-scale boundary theorem. -/
theorem
    exists_pos_proposition325LayerZeroCumulantExpansionBound_of_representationNeutralConsumerView_of_rawAggregate_of_aeSpatialDensityBound_fixedScales
    (d L : ℕ) (rho : ℝ≥0∞)
    (hd : 2 ≤ d) (hrho_top : rho ≠ ⊤) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.DimensionCompatible d → parameters.L = L →
        parameters.epsilon ≤ epsilon0 →
        ∀ (data : Proposition325Dependencies d parameters),
          Proposition325RepresentationNeutralConsumerView data →
          Proposition518Equation579RawAggregateCumulantRepresentation data →
          AESpatialDensityBound
              (fun w ↦ data.initialOneParticleDensity w) rho →
          Proposition325LayerZeroCumulantExpansionBound data := by
  obtain ⟨epsilon0, hepsilon0, hboundary⟩ :=
    exists_pos_proposition325LayerZeroCumulantExpansionBound_of_initialApproximation_of_rawAggregate_of_aeSpatialDensityBound_fixedScales
      d L rho hd hrho_top
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro parameters hdimension hL hepsilon data formulae hrepresentation hrho
  exact hboundary parameters hdimension hL hepsilon data
    formulae.initialApproximation hrepresentation hrho

/-- Common-context wrapper of the fixed-scale aggregate boundary.  Of the
supplied representation-neutral main estimates, only the Proposition-3.25
consumer view is projected; the positive-time estimates are neither used nor
reinterpreted. -/
theorem
    exists_pos_proposition325LayerZeroCumulantExpansionBound_of_commonContext_of_rawAggregate_of_aeSpatialDensityBound_fixedScales
    (d L : ℕ) (rho : ℝ≥0∞)
    (hd : 2 ≤ d) (hrho_top : rho ≠ ⊤) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (ctx : MainEstimateCommonContext d),
        ctx.layerCount = L →
        ctx.parameters.epsilon ≤ epsilon0 →
        RepresentationNeutralMainEstimates ctx →
        Proposition518Equation579RawAggregateCumulantRepresentation ctx.data →
        AESpatialDensityBound
            (fun w ↦ ctx.data.initialOneParticleDensity w) rho →
        Proposition325LayerZeroCumulantExpansionBound ctx.data := by
  obtain ⟨epsilon0, hepsilon0, hboundary⟩ :=
    exists_pos_proposition325LayerZeroCumulantExpansionBound_of_representationNeutralConsumerView_of_rawAggregate_of_aeSpatialDensityBound_fixedScales
      d L rho hd hrho_top
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro ctx hL hepsilon estimates hrepresentation hrho
  exact hboundary ctx.parameters ctx.dimension_compatible hL hepsilon
    ctx.data estimates.proposition325 hrepresentation hrho

end

end Boltzmann.Main

#print axioms Boltzmann.Main.layerZeroCumulantExpansionBoundaryIntegral_le_gap_add_excludedOverlap_of_initialApproximation
#print axioms Boltzmann.Main.exists_pos_proposition325LayerZeroCumulantExpansionBound_of_initialApproximation_of_rawAggregate_of_aeSpatialDensityBound_fixedScales
#print axioms Boltzmann.Main.exists_pos_proposition325LayerZeroCumulantExpansionBound_of_representationNeutralConsumerView_of_rawAggregate_of_aeSpatialDensityBound_fixedScales
#print axioms Boltzmann.Main.exists_pos_proposition325LayerZeroCumulantExpansionBound_of_commonContext_of_rawAggregate_of_aeSpatialDensityBound_fixedScales
