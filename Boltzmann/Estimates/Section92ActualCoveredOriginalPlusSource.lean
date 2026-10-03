import Boltzmann.Estimates.Section92ActualCoveredOriginalPlusAmplitude

/-!
# The original PLUS source with its literal Covered bottom factors

The native payload retains the original support, physical clocks, links
and single initial gain. Its AE identity and integral equality hold under
the original scheduled joint source, before any cut or fixed fiber.
Strict earlier-layer measurability and the same solution's ordinary Bol
bound produce its measurable Gaussian amplitude. The original line count
and empty product are retained; no word rate or payment is asserted.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualCoveredOriginalPlusSource

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open Boltzmann.Main.Section14ActualCompletePointwiseCoveredNativeRecursion
open Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualMeasurableLayerApproximation
open scoped ENNReal BigOperators

noncomputable section

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family}

/-- Literal original bottom ends, the PLUS shift, and the Covered factor
at that end's actual strictly earlier layer. -/
def coveredBottomProduct (input : QualifiedSourceInput source family d p.epsilon)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) : ℝ :=
  ∏ edge : source.molecule.data.incidence.BottomEnd,
    |(actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite
      ((source.molecule.data.layers.startLayerOfBottomEnd edge).1 - 1)).1
      (freeTransport (definition73BottomEndStartTime input.lowest input.tau edge)
        (raw.1 edge.val))|

/-- This changes only the original bottom representatives. The links,
original real physical-time domain and single gain are unchanged. -/
def coveredPlusQ (input : QualifiedSourceInput source family d p.epsilon)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) : ℝ :=
  source.gain.factor d p.epsilon *
    if raw.2 ∈ definition73RealAssociatedTimeDomain source.molecule.data.layers input.tau then
      input.linkValue (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
        source.molecule.wellFormed.lineEndWellFormed input.labels d
        (definition73BottomEndPhaseRestriction raw.1)) *
          coveredBottomProduct p hd two f0 finite input raw
    else 0

/-- The original qualified support is preserved even at additional
nonzero points of the native representative. -/
def coveredPlusPayload (input : QualifiedSourceInput source family d p.epsilon) :
    Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞ :=
  ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm ⁻¹'
    input.support).indicator
      (fun raw => ENNReal.ofReal (coveredPlusQ p hd two f0 finite input raw))

private theorem bottom_earlier (input : QualifiedSourceInput source family d p.epsilon)
    (ell : ℕ) (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (edge : source.molecule.data.incidence.BottomEnd) :
    (source.molecule.data.layers.startLayerOfBottomEnd edge).1 - 1 < ell := by
  have positive : 1 ≤ (source.molecule.data.layers.startLayerOfBottomEnd edge).1 :=
    input.lowest.trans (AtomLayer.lower_le _)
  have bounded : (source.molecule.data.layers.startLayerOfBottomEnd edge).1 ≤ ell :=
    (AtomLayer.le_upper _).trans highest
  omega

private theorem measurable_linkValue (input : QualifiedSourceInput source family d p.epsilon) :
    Measurable input.linkValue := by
  cases family with
  | regular =>
      unfold QualifiedSourceInput.linkValue
      apply Finset.measurable_prod
      intro link _
      have scalar : Measurable (Section10.initialLinkRelaxedFactor
          (input.initialLinks link) d p.epsilon) := by
        unfold Section10.initialLinkRelaxedFactor
        apply Measurable.ite measurableSet_Iio measurable_const
        apply Measurable.ite measurableSet_Ioi measurable_const
        cases input.initialLinks link <;> exact measurable_const
      exact scalar.comp
        (measurable_initialLinkDistance source.molecule.wellFormed input.labels link)
  | error => exact input.initialLinks.measurable_value

private theorem measurable_originalPlusQ_raw
    (input : QualifiedSourceInput source family d p.epsilon) :
    Measurable (fun raw : Definition73AllEdgeRealAssociatedVariables d
      source.molecule.data.incidence => input.originalPlusQ
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm raw)) := by
  classical
  have links : Measurable (fun raw : Definition73AllEdgeRealAssociatedVariables d
      source.molecule.data.incidence => input.linkValue
        (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
          source.molecule.wellFormed.lineEndWellFormed input.labels d
          (definition73BottomEndPhaseRestriction raw.1))) :=
    (measurable_linkValue p input).comp
      ((definition73BottomEndToNormalizedConfigurationMeasurableEquiv
        source.molecule.wellFormed.lineEndWellFormed input.labels d).measurable.comp
          (measurable_definition73BottomEndPhaseRestriction.comp measurable_fst))
  have product : Measurable (fun raw : Definition73AllEdgeRealAssociatedVariables d
      source.molecule.data.incidence => ∏ edge : source.molecule.data.incidence.BottomEnd,
        |input.fA (definition73BottomEndStartTime input.lowest input.tau edge)
          (freeTransport (definition73BottomEndStartTime input.lowest input.tau edge)
            (raw.1 edge.val))|) := by
    apply Finset.measurable_prod
    intro edge _
    apply Measurable.abs
    apply (input.fA.measurable_phase _).comp
    exact (measurable_freeTransport _).comp (by fun_prop)
  have time : MeasurableSet {raw : Definition73AllEdgeRealAssociatedVariables d
      source.molecule.data.incidence | raw.2 ∈
        definition73RealAssociatedTimeDomain source.molecule.data.layers input.tau} :=
    (measurableSet_definition73RealAssociatedTimeDomain
    source.molecule.data.layers input.tau).preimage measurable_snd
  have gain : Measurable (fun _ : Definition73AllEdgeRealAssociatedVariables d
      source.molecule.data.incidence => source.gain.factor d p.epsilon) := measurable_const
  have zero : Measurable (fun _ : Definition73AllEdgeRealAssociatedVariables d
      source.molecule.data.incidence => (0 : ℝ)) := measurable_const
  have combined : Measurable (fun raw : Definition73AllEdgeRealAssociatedVariables d
      source.molecule.data.incidence => source.gain.factor d p.epsilon *
        if raw.2 ∈ definition73RealAssociatedTimeDomain source.molecule.data.layers input.tau then
          input.bottomWeight (definition73BottomEndPhaseRestriction raw.1) else 0) := by
    apply gain.mul
    apply Measurable.ite time _ zero
    convert links.mul product using 1
    funext raw
    rfl
  have chartEq : (fun raw : Definition73AllEdgeRealAssociatedVariables d
      source.molecule.data.incidence => input.originalPlusQ
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm raw)) =
      (fun raw => source.gain.factor d p.epsilon *
        if raw.2 ∈ definition73RealAssociatedTimeDomain source.molecule.data.layers input.tau then
          input.bottomWeight (definition73BottomEndPhaseRestriction raw.1) else 0) := by
    funext raw
    unfold QualifiedSourceInput.originalPlusQ
    rw [(definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).apply_symm_apply]
    rfl
  rw [chartEq]
  exact combined

private theorem measurableSet_original_support_raw
    (input : QualifiedSourceInput source family d p.epsilon) :
    MeasurableSet ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      input.full).symm ⁻¹' input.support) := by
  have zero : Measurable (fun _ : Definition73AllEdgeRealAssociatedVariables d
      source.molecule.data.incidence => (0 : ℝ)) := measurable_const
  have nonzero := (measurableSet_eq_fun (measurable_originalPlusQ_raw p input) zero).compl
  have contact : MeasurableSet
      {raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence |
        ∀ atom, raw ∈ (input.presentations atom).definition73RegularContactStateSet p.epsilon} := by
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun atom =>
      (input.presentations atom).measurableSet_definition73RegularContactStateSet p.epsilon
  have supportEq : ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      input.full).symm ⁻¹' input.support) =
      {raw | input.originalPlusQ
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm raw) ≠ 0} ∩
      {raw | ∀ atom, raw ∈
        (input.presentations atom).definition73RegularContactStateSet p.epsilon} := by
    ext raw
    simp only [Set.mem_preimage, QualifiedSourceInput.support, Set.mem_setOf_eq,
      Set.mem_inter_iff,
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).apply_symm_apply]
  rw [supportEq]
  simpa only [Set.compl_setOf] using nonzero.inter contact

/-- Measurability of this SAME masked native source is produced from the
strictly earlier Covered fields and original measurable geometry. -/
theorem measurable_coveredPlusPayload
    (input : QualifiedSourceInput source family d p.epsilon)
    (beta : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    Measurable (coveredPlusPayload p hd two f0 finite input) := by
  have product : Measurable (coveredBottomProduct p hd two f0 finite input) := by
    unfold coveredBottomProduct
    apply Finset.measurable_prod
    intro edge _
    apply Measurable.abs
    apply (before.measurable _ (bottom_earlier p input ell highest edge)).comp
    exact (measurable_freeTransport _).comp (by fun_prop)
  have links : Measurable (fun raw : Definition73AllEdgeRealAssociatedVariables d
      source.molecule.data.incidence => input.linkValue
        (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
          source.molecule.wellFormed.lineEndWellFormed input.labels d
          (definition73BottomEndPhaseRestriction raw.1))) := (measurable_linkValue p input).comp
    ((definition73BottomEndToNormalizedConfigurationMeasurableEquiv
      source.molecule.wellFormed.lineEndWellFormed input.labels d).measurable.comp
        (measurable_definition73BottomEndPhaseRestriction.comp measurable_fst))
  have time : MeasurableSet {raw : Definition73AllEdgeRealAssociatedVariables d
      source.molecule.data.incidence | raw.2 ∈
        definition73RealAssociatedTimeDomain source.molecule.data.layers input.tau} :=
    (measurableSet_definition73RealAssociatedTimeDomain
    source.molecule.data.layers input.tau).preimage measurable_snd
  have value : Measurable (coveredPlusQ p hd two f0 finite input) :=
    measurable_const.mul (Measurable.ite time (links.mul product) measurable_const)
  exact (ENNReal.measurable_ofReal.comp value).indicator
    (measurableSet_original_support_raw p input)

/-- On the ORIGINAL joint source, every native bottom factor agrees with
the actual input and the ORIGINAL support remains an AE identity. -/
theorem original_plus_eq_covered_payload_ae
    (input : QualifiedSourceInput source family d p.epsilon)
    (tau_same : input.tau = p.tau)
    (density_same : input.fA = actualMeasurableLayerApproximation p hd two f0 finite)
    (beta : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization) :
    (fun raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence =>
      ENNReal.ofReal (input.originalPlusQ
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm raw))) =ᵐ[
          schedule.definition73ScheduledRegularJointMeasure input.presentations p.epsilon]
      coveredPlusPayload p hd two f0 finite input := by
  have bottoms := Section92OriginalBottomDensityAE.ae_scheduled_original_bottom_density_eq
    schedule source.molecule.wellFormed.linePathWellFormed input.presentations p.epsilon _ _
    (Section92ActualCoveredOriginalPlusAmplitude.original_bottom_shifted_covered_ae
      p hd two f0 finite beta q ell before source.molecule.data input.lowest highest)
  filter_upwards [Section92ActualCoveredOriginalPlusAmplitude.original_plus_support_mask_ae
    input schedule, bottoms] with raw support agree
  rw [support]
  unfold coveredPlusPayload
  by_cases member : raw ∈
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm ⁻¹' input.support
  · rw [Set.indicator_of_mem member, Set.indicator_of_mem member]
    congr 1
    unfold QualifiedSourceInput.originalPlusQ QualifiedSourceInput.bottomWeight coveredPlusQ
    rw [(definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).apply_symm_apply]
    simp only [definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv_symm_apply]
    congr 2
    unfold coveredBottomProduct
    rw [tau_same, density_same]
    congr 1
    exact Finset.prod_congr rfl fun edge _ => agree edge
  · rw [Set.indicator_of_notMem member, Set.indicator_of_notMem member]

/-- The complete original PLUS lower integral is exactly this SAME native
masked integral, with its original associated epsilon normalization. -/
theorem original_plus_lintegral_eq_covered_payload
    (input : QualifiedSourceInput source family d p.epsilon)
    (tau_same : input.tau = p.tau)
    (density_same : input.fA = actualMeasurableLayerApproximation p hd two f0 finite)
    (beta : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.molecule.data.incidence p.epsilon) *
      (∫⁻ raw, ENNReal.ofReal (input.originalPlusQ
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm raw))
        ∂schedule.definition73ScheduledRegularJointMeasure input.presentations p.epsilon) =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.molecule.data.incidence p.epsilon) *
        ∫⁻ raw, coveredPlusPayload p hd two f0 finite input raw
          ∂schedule.definition73ScheduledRegularJointMeasure input.presentations p.epsilon := by
  congr 1
  exact lintegral_congr_ae (original_plus_eq_covered_payload_ae
    p hd two f0 finite input tau_same density_same beta q ell before highest schedule)

private theorem linkValue_bounds (input : QualifiedSourceInput source family d p.epsilon)
    (z : Boltzmann.Configuration d source.molecule.data.incidence.lineCount) :
    0 ≤ input.linkValue z ∧ input.linkValue z ≤ 1 := by
  cases family with
  | regular =>
      unfold QualifiedSourceInput.linkValue
      constructor
      · exact Finset.prod_nonneg fun link _ =>
          (Section10.initialLinkRelaxedFactor_pos (input.initialLinks link)
            p.epsilon_positive).le
      · apply Finset.prod_le_one
        · intro link _
          exact (Section10.initialLinkRelaxedFactor_pos (input.initialLinks link)
            p.epsilon_positive).le
        · intro link _
          exact Section10.initialLinkRelaxedFactor_le_one (input.initialLinks link)
            p.epsilon_positive.le p.epsilon_lt_one.le
  | error =>
      change 0 ≤ input.initialLinks.value z ∧ input.initialLinks.value z ≤ 1
      refine ⟨((input.initialLinks.satisfies z).pos p.epsilon_positive).le, ?_⟩
      rcases input.initialLinks.satisfies z with ⟨contribution, allowed, valueEq⟩
      rw [valueEq]
      apply Finset.prod_le_one
      · intro link _
        exact ((allowed link).pos p.epsilon_positive).le
      · intro link _
        rcases allowed link with near | far
        · exact near.2.le
        · rw [far.2]
          exact Real.rpow_le_one p.epsilon_positive.le p.epsilon_lt_one.le
            (initialLinkUpsilon_pos d).le

/-- The original masked native payload has its actual pointwise Gaussian
amplitude. The ordinary bound is a property of the SAME named solution on
its admitted horizon; actual112 supplies it before epsilon and the source.
Original lineCount, all bottom energies and the single gain stay literal. -/
theorem coveredPlusPayload_le_original_gaussian
    (input : QualifiedSourceInput source family d p.epsilon)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :
    coveredPlusPayload p hd two f0 finite input raw ≤
      ENNReal.ofReal (source.gain.factor d p.epsilon *
        ((Bq + 1) ^ source.molecule.data.incidence.lineCount *
          Real.exp (-(2 * beta / 5) *
            ∑ edge : source.molecule.data.incidence.BottomEnd, ‖(raw.1 edge.val).2‖ ^ 2))) := by
  have standing : ∀ k, k < ell →
      BolNormBounded beta (q (BlueprintNativeLayerRecursion.nativeGridTime p k)) Bq := by
    intro k earlier
    apply solutionBound
    constructor
    · exact NNReal.coe_nonneg _
    · have bounded : (k : ℝ) ≤ p.L :=
        Nat.cast_le.mpr (earlier.le.trans before.ell_le)
      have gridBound := (mul_le_mul_of_nonneg_right bounded (NNReal.coe_nonneg p.tau.1)).trans horizon
      simpa only [BlueprintNativeLayerRecursion.nativeGridTime,
        NNReal.coe_mul, NNReal.coe_natCast] using gridBound
  have productBound :=
    Section92ActualCoveredOriginalPlusAmplitude.original_bottom_covered_product_gaussian
      p hd two f0 finite beta betaPositive q ell before Bq BqNonnegative standing
        source.molecule.data source.molecule.wellFormed input.lowest highest
          (definition73BottomEndPhaseRestriction raw.1)
  have productNonnegative : 0 ≤ coveredBottomProduct p hd two f0 finite input raw :=
    Finset.prod_nonneg fun _ _ => abs_nonneg _
  have product : coveredBottomProduct p hd two f0 finite input raw ≤
      (Bq + 1) ^ source.molecule.data.incidence.lineCount *
        Real.exp (-(2 * beta / 5) *
          ∑ edge : source.molecule.data.incidence.BottomEnd, ‖(raw.1 edge.val).2‖ ^ 2) := by
    simpa only [coveredBottomProduct, tau_same, definition73BottomEndPhaseRestriction]
      using productBound
  have links := linkValue_bounds p input
    (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
      source.molecule.wellFormed.lineEndWellFormed input.labels d
        (definition73BottomEndPhaseRestriction raw.1))
  unfold coveredPlusPayload
  by_cases member : raw ∈
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm ⁻¹' input.support
  · rw [Set.indicator_of_mem member]
    apply ENNReal.ofReal_le_ofReal
    unfold coveredPlusQ
    split_ifs
    · apply mul_le_mul_of_nonneg_left _ (source.gain.factor_pos d p.epsilon_positive).le
      simpa only [one_mul] using mul_le_mul links.2 product productNonnegative zero_le_one
    · simp only [mul_zero]
      exact mul_nonneg (source.gain.factor_pos d p.epsilon_positive).le
        (mul_nonneg (pow_nonneg (by linarith) _) (Real.exp_nonneg _))
  · rw [Set.indicator_of_notMem member]
    exact bot_le

end

end Boltzmann.Estimates.Section92ActualCoveredOriginalPlusSource
