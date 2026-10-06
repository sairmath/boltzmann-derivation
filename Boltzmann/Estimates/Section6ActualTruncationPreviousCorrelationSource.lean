module

public import Boltzmann.HardSphere.Section5InitialGainActualLayerPaperBound
public import Boltzmann.Molecule.Definition73PhysicalLabeledReductionExistence

/-!
# The actual previous correlation on the same top physical source

The finite retained-particle correlation is split internally using the
actual initial law and the already constructed Chapter-5 family. Its
coherent terms consume the corrected original full-source PAPER sum at
their literal current root coordinates. The SAME top physical event is
kept on the full current configuration; the residual is bounded only by
its genuine original L1 norm.

The final readback replaces each rooted PAPER value by its original joint
lower history integral at these SAME current roots. It does not assert
physical matching to the top first-bad trajectory or a global splice.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6ActualTruncationPreviousCorrelationSource
open Classical MeasureTheory MeasureTheory.Measure Boltzmann.Molecule Boltzmann.Statistical
open Boltzmann.HardSphere Boltzmann.HardSphere.Section4ActualAE
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5ActualResidualFamilyIteration Section5ActualMeasurableLayerApproximation
open Section5InitialGainActualLayerPaperBound Section5InitialGainFullSourcePaperSum
open Section5FullSourcePaperHistory (normalizedSections)
open scoped NNReal ENNReal BigOperators
noncomputable section

/-- Every literal retained subset, including the empty subset. -/
abbrev RetainedSets (q : ℕ) := {H : Finset ℕ // H ⊆ Finset.Icc 1 q}

private instance retainedSetsFintype (q : ℕ) : Fintype (RetainedSets q) :=
  Fintype.subtype (Finset.Icc 1 q).powerset (fun _ => Finset.mem_powerset)

private theorem retained_positive {q : ℕ} (H : RetainedSets q) :
    ∀ label ∈ H.1, 1 ≤ label :=
  fun _ member => (Finset.mem_Icc.mp (H.2 member)).1

private theorem retained_card_le {q : ℕ} (H : RetainedSets q) : H.1.card ≤ q := by
  simpa using Finset.card_le_card H.2

/-- Literal current coordinates on the preceding root subset. -/
def retainedRootConfiguration {d q : ℕ} (H : RetainedSets q)
    (current : Configuration d q) : LabelConfiguration d H.1 :=
  fun label => (paperConfigurationMeasurableEquiv d q).symm current
    ⟨label.1, H.2 label.2⟩

theorem retainedRoot_quasiMeasurePreserving {d q : ℕ} (H : RetainedSets q) :
    QuasiMeasurePreserving (retainedRootConfiguration (d := d) H) volume volume := by
  let selected : Definition46ParticleLabel q → Prop := fun label => label.1 ∈ H.1
  let names : {label : ℕ // label ∈ H.1} ≃
      {label : Definition46ParticleLabel q // selected label} :=
    { toFun := fun label => ⟨⟨label.1, H.2 label.2⟩, label.2⟩
      invFun := fun label => ⟨label.1.1, label.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let split := MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : Definition46ParticleLabel q => PhasePoint d) selected
  have splitPreserving := measurePreserving_piEquivPiSubtypeProd
    (fun _ : Definition46ParticleLabel q => (volume : Measure (PhasePoint d))) selected
  let chart := MeasurableEquiv.piCongrLeft (fun _ => PhasePoint d) names.symm
  have chartPreserving := volume_measurePreserving_piCongrLeft
    (fun _ => PhasePoint d) names.symm
  have paperPreserving := (measurePreserving_paperConfigurationToConfiguration d q).symm
    (paperConfigurationMeasurableEquiv d q)
  have result := chartPreserving.quasiMeasurePreserving.comp
    ((quasiMeasurePreserving_fst.comp splitPreserving.quasiMeasurePreserving).comp
      paperPreserving.quasiMeasurePreserving)
  convert result using 1 <;> try rfl

/-- The original one-particle factors on the complement of the preceding
root subset, evaluated at the same current configuration. -/
def retainedComplementTensor {d q : ℕ} (H : RetainedSets q)
    (factor : PhasePoint d → ℝ) (current : Configuration d q) : ℝ :=
  ∏ label : Definition46ParticleLabel q,
    if label.1 ∈ H.1 then 1 else
      |factor ((paperConfigurationMeasurableEquiv d q).symm current label)|

private theorem retainedComplementTensor_nonnegative {d q : ℕ} (H : RetainedSets q)
    (factor : PhasePoint d → ℝ) (current : Configuration d q) :
    0 ≤ retainedComplementTensor H factor current := by
  apply Finset.prod_nonneg
  intro label _
  split_ifs
  · exact zero_le_one
  · exact abs_nonneg _

private theorem tensorTerm_abs {d q : ℕ} (H : RetainedSets q)
    (factor : PhasePoint d → ℝ) (prior : LabelConfiguration d H.1 → ℝ)
    (current : Configuration d q) :
    |(∏ label : Definition46ParticleLabel q,
        if label.1 ∈ H.1 then 1 else
          factor ((paperConfigurationMeasurableEquiv d q).symm current label)) *
      prior (retainedRootConfiguration H current)| =
      retainedComplementTensor H factor current *
        |prior (retainedRootConfiguration H current)| := by
  rw [abs_mul, Finset.abs_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro label _
  split_ifs <;> simp only [abs_one]

/-- Corrected full-source PAPER inputs on all actual preceding root
subsets. No physical-event indicator is removed from their consumer. -/
def actualPreviousCorrelationPaperInput {d : ℕ} (parameters : Proposition325Parameters)
    (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (convention : InitialLinkBoundaryConvention)
    (i : PositiveCumulantLayerIndex parameters.L) (q : ℕ)
    (current : Configuration d q) : ℝ :=
  let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
  ∑' H : RetainedSets q,
    retainedComplementTensor H (fA ((i.1 : ℝ≥0) * parameters.tau.1)) current *
      fullSourcePaperSum parameters i hd parameters.epsilon_positive parameters.tau fA
        (fun _ _ _ => convention) H.1 (retained_positive H)
        (retainedRootConfiguration H current)

/-- The original retained correlation on the top physical source has the
corrected PAPER coherent contribution with the SAME current-input event,
plus the true original residual L1. Initial expansion and all input L1 are
produced internally. The threshold has the original fixed-scale quantifiers. -/
theorem exists_pos_actualPreviousCorrelation_physicalSource_bound_fixedScales
    (d L : ℕ) (rho : ℝ≥0∞) (hd : 2 ≤ d) (rhoFinite : rho ≠ ⊤) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ parameters : Proposition325Parameters,
        parameters.DimensionCompatible d → parameters.L = L → parameters.epsilon ≤ epsilon0 →
        ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
          (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤),
          AESpatialDensityBound (fun point => f0 point) rho →
          ∀ (convention : InitialLinkBoundaryConvention)
            (i : PositiveCumulantLayerIndex parameters.L) (M : LabeledMolecule)
            (_singleLayer : Definition57IsSingleLayerAt (i.1 + 1) M)
            (_retainedCap : M.data.incidence.lineCount ≤ parameters.A i.1)
            (labels : NormalizedLineLabeling M.data.incidence),
            let q := M.data.incidence.lineCount
            let correlation := actualSignedCorrelation parameters.epsilon
              (actualTruncatedInitialSector hd parameters.epsilon_positive parameters.Lambda
                parameters.Gamma parameters.tau.1 i.1 f0) q
            let event := definition73PhysicalLabeledReductionTimeSet M.data parameters.epsilon
              parameters.tau labels (definition73RealAssociatedTimeDomain M.data.layers parameters.tau)
            Integrable correlation ∧
              ENNReal.ofReal (∫ current in event, |correlation current|) ≤
                (∫⁻ current : Configuration d q,
                  event.indicator (fun input => ENNReal.ofReal
                    (actualPreviousCorrelationPaperInput parameters hd two f0 finite convention i q input)) current) +
                  ENNReal.ofReal (∫ current : Configuration d q,
                    |actualLayerResidualFamily parameters hd two f0 i.1 q current|) := by
  obtain ⟨epsilon0, thresholdPositive, paper⟩ :=
    exists_pos_ae_actualLayerCoherent_le_fullSourcePaperSum_fixedScales d L rho hd rhoFinite
  refine ⟨epsilon0, thresholdPositive, ?_⟩
  intro parameters compatible sameL small two f0 finite spatial convention i M singleLayer retainedCap labels
  dsimp only
  let q := M.data.incidence.lineCount
  let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
  let factor := fA ((i.1 : ℝ≥0) * parameters.tau.1)
  let state := actualConstructedLayerState parameters hd two
    (fun point => (f0 point).toReal)
    (actualInitialCoherentCumulant hd parameters.epsilon_positive f0 finite) i.1
  let residual := actualLayerResidualFamily parameters hd two f0 i.1 q
  let correlation := actualSignedCorrelation parameters.epsilon
    (actualTruncatedInitialSector hd parameters.epsilon_positive parameters.Lambda
      parameters.Gamma parameters.tau.1 i.1 f0) q
  let event : Set (Configuration d q) := definition73PhysicalLabeledReductionTimeSet M.data parameters.epsilon
    parameters.tau labels (definition73RealAssociatedTimeDomain M.data.layers parameters.tau)
  have spec := (actualMeasurableLayerApproximation_spec parameters hd two f0 finite).2
    i.1 (Finset.mem_Icc.mp i.2).2
  have expansion : ∀ᵐ current : Configuration d q ∂volume,
      correlation current = actualCoherentTensorDensity q factor state.2
        ((paperConfigurationMeasurableEquiv d q).symm current) + residual current :=
    spec.2.2.2.2 q
  have residualL1 : Integrable residual := spec.2.2.2.1 q
  have tensorL1 := ((measurePreserving_paperConfigurationToConfiguration d q).symm
    (paperConfigurationMeasurableEquiv d q)).integrable_comp_of_integrable
      (actualCoherentTensorDensity_integrable q factor state.2 spec.2.1 spec.2.2.1)
  have correlationL1 : Integrable correlation :=
    (tensorL1.add residualL1).congr (expansion.mono (fun _ equal => equal.symm))
  have rootsBound : ∀ᵐ current : Configuration d q ∂volume,
      ∀ H : RetainedSets q,
        |state.2.coherent.value H.1 (retainedRootConfiguration H current)| ≤
          fullSourcePaperSum parameters i hd parameters.epsilon_positive parameters.tau fA
            (fun _ _ _ => convention) H.1 (retained_positive H)
            (retainedRootConfiguration H current) := by
    apply ae_all_iff.mpr
    intro H
    exact (retainedRoot_quasiMeasurePreserving H).ae
      (paper parameters compatible sameL small two f0 finite spatial convention i H.1
        (retained_positive H) ((retained_card_le H).trans retainedCap))
  have bound : ∀ᵐ current : Configuration d q ∂volume,
      |correlation current| ≤
        actualPreviousCorrelationPaperInput parameters hd two f0 finite convention i q current +
          |residual current| := by
    filter_upwards [expansion, rootsBound] with current expanded each
    rw [expanded]
    apply (abs_add_le _ _).trans
    apply add_le_add _ le_rfl
    change |∑' H : RetainedSets q,
        (∏ label : Definition46ParticleLabel q,
          if label.1 ∈ H.1 then 1 else
            factor ((paperConfigurationMeasurableEquiv d q).symm current label)) *
          state.2.coherent.value H.1 (retainedRootConfiguration H current)| ≤ _
    unfold actualPreviousCorrelationPaperInput
    simp only [tsum_fintype]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro H _
    rw [tensorTerm_abs]
    exact mul_le_mul_of_nonneg_left (each H)
      (retainedComplementTensor_nonnegative H factor current)
  have lowest : 1 ≤ M.data.layers.bounds.ellLo := by
    rw [singleLayer.1]
    omega
  have eventMeasurable : NullMeasurableSet event volume :=
    M.wellFormed.nullMeasurableSet_definition73PhysicalLabeledReductionTimeSet hd lowest labels
      M.wellFormed.definition73AtomBranchPresentationFamily parameters.tau
      parameters.epsilon_positive (definition73RealAssociatedTimeDomain M.data.layers parameters.tau)
      (Set.Subset.refl _) M.wellFormed.parentAcyclic.definition73AtomLinearization
      (measurableSet_definition73RealAssociatedTimeDomain M.data.layers parameters.tau)
  refine ⟨correlationL1, ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal correlationL1.abs.restrict
    (Filter.Eventually.of_forall (fun current => abs_nonneg (correlation current))),
    ← lintegral_indicator₀ eventMeasurable]
  calc
    _ ≤ ∫⁻ current : Configuration d q,
        event.indicator (fun input => ENNReal.ofReal
          (actualPreviousCorrelationPaperInput parameters hd two f0 finite convention i q input)) current +
            ENNReal.ofReal |residual current| := by
      apply lintegral_mono_ae
      filter_upwards [bound] with current estimated
      by_cases member : current ∈ event
      · simp only [Set.indicator_of_mem member]
        exact (ENNReal.ofReal_le_ofReal estimated).trans ENNReal.ofReal_add_le
      · simp only [Set.indicator_of_notMem member]
        exact bot_le
    _ = _ := by
      rw [lintegral_add_right' _ residualL1.abs.aemeasurable.ennreal_ofReal,
        ← ofReal_integral_eq_lintegral_ofReal residualL1.abs
          (Filter.Eventually.of_forall (fun current => abs_nonneg (residual current)))]

/-- Each retained rooted PAPER term lifts to its ORIGINAL joint lower
history at the SAME literal top current roots. The top event stays on that
current configuration inside the history integral. All L1 inputs are
supplied by the actual initial law; no joint law or matching is a premise. -/
theorem ae_actualPreviousCorrelationPaperTerm_eq_jointHistory
    {d : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (convention : InitialLinkBoundaryConvention)
    (i : PositiveCumulantLayerIndex parameters.L) (M : LabeledMolecule)
    (labels : NormalizedLineLabeling M.data.incidence)
    (H : RetainedSets M.data.incidence.lineCount)
    (source : FullSource parameters i H.1) :
    let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
    let factor := fA ((i.1 : ℝ≥0) * parameters.tau.1)
    let event := definition73PhysicalLabeledReductionTimeSet M.data parameters.epsilon
      parameters.tau labels (definition73RealAssociatedTimeDomain M.data.layers parameters.tau)
    ∀ᵐ current : Configuration d M.data.incidence.lineCount ∂volume,
      event.indicator (fun input => retainedComplementTensor H factor input *
        fullSourcePaperValue source (retained_positive H) hd parameters.epsilon_positive
          parameters.tau fA (fun _ => convention) (retainedRootConfiguration H input)) current =
        ∫ history : Section5InitialGainFullSourcePaperHistory.History source.1 d i.1 le_rfl,
          event.indicator (fun input => retainedComplementTensor H factor input *
            Section5InitialGainFullSourcePaperHistory.paperHistoryKernel source.1 source.2
              (retained_positive H) hd parameters.epsilon_positive parameters.tau fA
              (fun _ => convention) i.1 le_rfl
              (Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration
                (Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1)
                (retainedRootConfiguration H input), history)) current := by
  dsimp only
  let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
  have spec := actualMeasurableLayerApproximation_spec parameters hd two f0 finite
  have initialL1 : Integrable (fA 0) := by
    simpa only [Nat.cast_zero, zero_mul] using (spec.2 0 (Nat.zero_le _)).2.1
  have factorL1 : ∀ n : ℕ, n + 1 ≤ i.1 →
      Integrable (fA ((n : ℝ≥0) * parameters.tau.1)) := by
    intro n bounded
    exact (spec.2 n ((Nat.le_succ n).trans
      (bounded.trans (Finset.mem_Icc.mp i.2).2))).2.1
  have capPositive : ∀ piece : PositiveCumulantLayerIndex i.1,
      1 ≤ parameters.Lambda piece.1 := by
    intro piece
    have bounds := Finset.mem_Icc.mp piece.2
    exact (by omega : 1 ≤ 2).trans
      (two piece.1 bounds.1 (bounds.2.trans (Finset.mem_Icc.mp i.2).2))
  have law := Section5InitialGainFullSourcePaperHistory.fullSourcePaperHistory_L1_and_ae_nestedIntegral (ell := i)
    source.1 source.2 (retained_positive H) hd parameters.epsilon_positive parameters.tau fA
    (fun _ => convention) parameters.epsilon_lt_one.le capPositive f0 finite initialL1 factorL1
  filter_upwards [(retainedRoot_quasiMeasurePreserving H).ae law.2] with current read
  by_cases member : current ∈ definition73PhysicalLabeledReductionTimeSet M.data parameters.epsilon
      parameters.tau labels (definition73RealAssociatedTimeDomain M.data.layers parameters.tau)
  · simp only [Set.indicator_of_mem member]
    unfold fullSourcePaperValue
    rw [read, integral_const_mul]
  · simp only [Set.indicator_of_notMem member, integral_zero]

end
end Boltzmann.Estimates.Section6ActualTruncationPreviousCorrelationSource
