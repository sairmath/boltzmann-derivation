module

public import Boltzmann.Estimates.Section6ActualFirstBadPhysicalSource
public import Boltzmann.HardSphere.Section5ActualMeasurableLayerApproximation
public import Boltzmann.Molecule.Definition73Equation78PlusIntegral
public import Boltzmann.Molecule.Definition73Equation78PlusInitialWeight

/-!
# First-layer physical truncation sources with their original integral weight

The actual root-padded first-bad source retains every selected particle and
every empty root spectator. At layer one all line input times are zero.
The already constructed actual approximation has precisely the original
one-particle initial datum there. The existing physical initial chart and
AE reduction-existence law therefore identify its original full regular
associated lower integral with the product-law mass of the SAME labeled
reduction event. The literal epsilon factor is exactly the activity power
for all original particle lines, including the root spectators.

The genuine initial-sector density has an additional partition inverse and
nonoverlap indicator. Its source mass is consequently bounded by the same
associated integral, with the partition inverse retained explicitly. No
source-law premise, prescribed-flow identification, rate, class bound or
summability assumption is supplied. Factorials remain outside the sector
density, as in the original signed-correlation consumer.

This source uses the initial-gain-set-empty branch of the corrected input.
AdmissibleInitialLinkFactor supplies its link factor only. A nonempty set
of corrected isolated initial gains is not covered by this input and is
not set to one merely because the initial-link carrier is empty.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6ActualFirstLayerTruncationIntegralSource
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Boltzmann.HardSphere
open Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualMeasurableLayerApproximation
open scoped NNReal ENNReal BigOperators
noncomputable section

private theorem startLayer_eq_one {data : MoleculeData}
    (lower : data.layers.bounds.ellLo = 1) (upper : data.layers.bounds.ellHi = 1)
    (line : data.incidence.Line) : (data.layers.startLayer line).1 = 1 := by
  have lo := AtomLayer.lower_le (data.layers.startLayer line)
  have hi := AtomLayer.le_upper (data.layers.startLayer line)
  omega

variable {d : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ layer, 1 ≤ layer → layer ≤ parameters.L → 2 ≤ parameters.Lambda layer)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)

private theorem ofReal_absoluteInput_eq_initialProduct
    {data : MoleculeData} (wellFormed : data.WellFormed)
    (lower : data.layers.bounds.ellLo = 1) (upper : data.layers.bounds.ellHi = 1)
    (noLinks : data.incidence.linkCount = 0)
    (labels : NormalizedLineLabeling data.incidence)
    (links : AdmissibleInitialLinkFactor (d := d) wellFormed labels parameters.epsilon)
    (initial : Configuration d data.incidence.lineCount) :
    ENNReal.ofReal (absoluteAssociatedInputQ lower.symm.le labels parameters.tau
      (actualMeasurableLayerApproximation parameters hd two f0 finite) links initial) =
      productDensity f0 initial := by
  have empty : data.incidence.linkFinset = ∅ :=
    Finset.card_eq_zero.mp (by simpa only [data.incidence.card_linkFinset] using noLinks)
  have factor : links.value initial = 1 := by
    obtain ⟨contribution, _, value⟩ := links.satisfies initial
    simpa only [empty, Finset.prod_empty] using value
  have initialFactor := (actualMeasurableLayerApproximation_spec parameters hd two f0 finite).1
  have product : absoluteAssociatedInputQ lower.symm.le labels parameters.tau
      (actualMeasurableLayerApproximation parameters hd two f0 finite) links initial =
      ∏ line : data.incidence.Line, (f0 (initial (labels line))).toReal := by
    rw [absoluteAssociatedInputQ_eq_initialLink_mul_product_abs parameters.epsilon_positive,
      factor, one_mul]
    apply Finset.prod_congr rfl
    intro line _
    have start := startLayer_eq_one lower upper line
    have time : associatedInputStartTime lower.symm.le parameters.tau line = 0 := by
      simp only [associatedInputStartTime, start, Nat.sub_self, Nat.cast_zero, zero_mul]
    have shifted : associatedInputShiftedPhase labels parameters.tau initial line =
        initial (labels line) := by
      simp only [associatedInputShiftedPhase, associatedInputSpatialShiftDuration,
        start, lower, Nat.sub_self, Nat.cast_zero, zero_mul, NNReal.coe_zero,
        zero_smul, add_zero, Boltzmann.position, Boltzmann.velocity]
    rw [time, shifted, initialFactor, abs_of_nonneg ENNReal.toReal_nonneg]
  rw [product, ENNReal.ofReal_prod_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
  calc
    (∏ line : data.incidence.Line, ENNReal.ofReal ((f0 (initial (labels line))).toReal)) =
        ∏ line : data.incidence.Line, f0 (initial (labels line)) := by
      apply Finset.prod_congr rfl
      intro line _
      exact ENNReal.ofReal_toReal (finite _)
    _ = productDensity f0 initial := labels.prod_comp (fun particle => f0 (initial particle))

private theorem fullEpsilonFactor_eq_activityPower
    {data : MoleculeData} (wellFormed : data.WellFormed) (full : data.IsFull) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence parameters.epsilon) =
      boltzmannGradActivity d parameters.epsilon ^ data.incidence.lineCount := by
  unfold definition73AssociatedEpsilonFactor
  rw [definition73AssociatedEpsilonExponent_eq_particleLines_of_full d data wellFormed full,
    data.incidence.particleLineNumber_eq_lineCount]
  have exponent : -((d - 1 : ℕ) : ℤ) * (data.incidence.lineCount : ℤ) =
      -(((d - 1) * data.incidence.lineCount : ℕ) : ℤ) := by
    push_cast
    ring
  rw [exponent, zpow_neg, zpow_natCast,
    ENNReal.ofReal_inv_of_pos (pow_pos parameters.epsilon_positive _),
    ENNReal.ofReal_pow parameters.epsilon_positive.le]
  simp only [boltzmannGradActivity, ← pow_mul, ENNReal.inv_pow]

/-- The actual first-layer full integral uses the SAME physical source and
the product of the original datum over ALL particle lines, including roots. -/
theorem firstLayer_fullRegularAssociatedLIntegral_eq_initialProduct
    {data : MoleculeData} (wellFormed : data.WellFormed) (full : data.IsFull)
    (lower : data.layers.bounds.ellLo = 1) (upper : data.layers.bounds.ellHi = 1)
    (noLinks : data.incidence.linkCount = 0)
    (labels : NormalizedLineLabeling data.incidence)
    (links : AdmissibleInitialLinkFactor (d := d) wellFormed labels parameters.epsilon)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (schedule : data.incidence.Definition73AtomLinearization) :
    schedule.definition73FullRegularAssociatedLIntegral full wellFormed.linePathWellFormed
      presentations parameters.epsilon (fun input => ENNReal.ofReal
        (definition73RealTimeZeroExtension
          (definition73FullProofPlusMagnitudeInput full lower.symm.le labels parameters.tau
            (actualMeasurableLayerApproximation parameters hd two f0 finite) links) input)) =
      boltzmannGradActivity d parameters.epsilon ^ data.incidence.lineCount *
        ∫⁻ initial in definition73PhysicalLabeledReductionTimeSet data parameters.epsilon
          parameters.tau labels (definition73RealAssociatedTimeDomain data.layers parameters.tau),
          productDensity f0 initial := by
  let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
  let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (parameters.tau.1 : ℝ)
  let chart : Configuration d data.incidence.lineCount ≃ᵐ
      Definition73BottomEndPhaseConfiguration d data.incidence :=
    (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
      wellFormed.lineEndWellFormed labels d).symm.trans
        (definition73BottomClockOriginMeasurableEquiv origin)
  have preserving : MeasurePreserving chart volume volume :=
    measurePreserving_definition73PhysicalInitialBottom wellFormed.lineEndWellFormed labels origin
  have actual := wellFormed.definition73PhysicalLabeledReductionTimeSet_ae_eq_bottom_preimage
    hd lower.symm.le labels presentations parameters.tau parameters.epsilon_positive
    (definition73RealAssociatedTimeDomain data.layers parameters.tau) (fun _ member => member) schedule
  have regular := preserving.quasiMeasurePreserving.ae
    (wellFormed.definition73AssociatedReductionTimeBottomSet_ae_eq_regularTimeExtension
      hd lower.symm.le labels presentations parameters.tau parameters.epsilon_positive
      (definition73RealAssociatedTimeDomain data.layers parameters.tau) (fun _ member => member) schedule)
  have event : definition73PhysicalLabeledReductionTimeSet (d := d) data parameters.epsilon
      parameters.tau labels (definition73RealAssociatedTimeDomain data.layers parameters.tau) =ᵐ[volume]
      chart ⁻¹' definition73RegularTimeExtensionBottomSet presentations parameters.epsilon
        (definition73RealAssociatedTimeDomain data.layers parameters.tau) := by
    filter_upwards [actual, regular] with initial original regularEq
    exact original.trans regularEq
  have weight (initial : Configuration d data.incidence.lineCount) :
      ENNReal.ofReal (definition73Equation78PlusBottomWeight lower.symm.le labels parameters.tau
        fA links (chart initial)) = productDensity f0 initial := by
    change ENNReal.ofReal (definition73Equation78PlusBottomWeight lower.symm.le labels parameters.tau
      fA links (definition73BottomClockOriginMeasurableEquiv
        (((data.layers.bounds.ellLo : ℝ) - 1) * (parameters.tau.1 : ℝ))
        ((definition73BottomEndToNormalizedConfigurationMeasurableEquiv
          wellFormed.lineEndWellFormed labels d).symm initial))) = productDensity f0 initial
    rw [definition73Equation78Plus_initialWeight_eq_absoluteAssociatedInputQ lower
      parameters.epsilon_positive]
    exact ofReal_absoluteInput_eq_initialProduct parameters hd two f0 finite wellFormed
      lower upper noLinks labels links initial
  have bottomVolume :
      (letI : Fintype data.incidence.BottomEnd := Fintype.ofFinite data.incidence.BottomEnd
       (volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence))) =
        (volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence)) := by
    have same : Fintype.ofFinite data.incidence.BottomEnd =
        Subtype.fintype data.incidence.IsBottomEnd := Subsingleton.elim _ _
    exact congrArg (fun enumeration : Fintype data.incidence.BottomEnd =>
      (show Measure (Definition73BottomEndPhaseConfiguration d data.incidence) from
        @volume (Definition73BottomEndPhaseConfiguration d data.incidence)
          (@MeasureSpace.pi data.incidence.BottomEnd enumeration (fun _ => PhasePoint d)
            (fun _ => inferInstance)))) same
  rw [schedule.definition73FullRegularAssociatedLIntegral_equation78Plus full lower.symm.le,
    fullEpsilonFactor_eq_activityPower parameters wellFormed full, bottomVolume]
  congr 1
  calc
    _ = ∫⁻ initial in chart ⁻¹' definition73RegularTimeExtensionBottomSet presentations
          parameters.epsilon (definition73RealAssociatedTimeDomain data.layers parameters.tau),
        ENNReal.ofReal (definition73Equation78PlusBottomWeight lower.symm.le labels
          parameters.tau fA links (chart initial)) :=
      (preserving.setLIntegral_comp_preimage_emb chart.measurableEmbedding _ _).symm
    _ = ∫⁻ initial in chart ⁻¹' definition73RegularTimeExtensionBottomSet presentations
          parameters.epsilon (definition73RealAssociatedTimeDomain data.layers parameters.tau),
        productDensity f0 initial := lintegral_congr weight
    _ = _ := setLIntegral_congr event.symm

/-- The original initial-sector law supplies this source mass bound. Its
partition inverse is retained, and no factorial is inserted into W_0,N. -/
theorem firstLayer_initialSectorMass_le_fullRegularAssociatedLIntegral
    {data : MoleculeData} (wellFormed : data.WellFormed) (full : data.IsFull)
    (lower : data.layers.bounds.ellLo = 1) (upper : data.layers.bounds.ellHi = 1)
    (noLinks : data.incidence.linkCount = 0)
    (labels : NormalizedLineLabeling data.incidence)
    (links : AdmissibleInitialLinkFactor (d := d) wellFormed labels parameters.epsilon)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (schedule : data.incidence.Definition73AtomLinearization) :
    (∫⁻ initial in definition73PhysicalLabeledReductionTimeSet data parameters.epsilon
        parameters.tau labels (definition73RealAssociatedTimeDomain data.layers parameters.tau),
      initialSectorDensity parameters.epsilon f0 initial) ≤
      (grandCanonicalPartitionFunction d parameters.epsilon f0)⁻¹ *
        schedule.definition73FullRegularAssociatedLIntegral full wellFormed.linePathWellFormed
          presentations parameters.epsilon (fun input => ENNReal.ofReal
            (definition73RealTimeZeroExtension
              (definition73FullProofPlusMagnitudeInput full lower.symm.le labels parameters.tau
                (actualMeasurableLayerApproximation parameters hd two f0 finite) links) input)) := by
  rw [firstLayer_fullRegularAssociatedLIntegral_eq_initialProduct parameters hd two f0 finite
    wellFormed full lower upper noLinks labels links presentations schedule, ← mul_assoc,
    ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top
      (ENNReal.inv_ne_top.mpr (grandCanonicalPartitionFunction_ne_zero d parameters.epsilon f0))
      (ENNReal.pow_ne_top (boltzmannGradActivity_ne_top d parameters.epsilon_positive)))]
  apply lintegral_mono
  intro initial
  rw [initialSectorDensity_eq]
  by_cases allowed : Boltzmann.Nonoverlap parameters.epsilon initial <;>
    simp only [nonoverlapIndicator, allowed, ite_true, ite_false, mul_one, mul_zero,
      zero_le, le_refl]

end
end Boltzmann.Estimates.Section6ActualFirstLayerTruncationIntegralSource
