module

public import Boltzmann.Main.ZeroTimeInitialSeriesBoundary
public import Boltzmann.HardSphere.Section5ActualInitialGainCumulantBound
public import Boltzmann.HardSphere.Section5ActualAllocatedRootProduct
public import Boltzmann.HardSphere.Section4ActualPositiveCorrelation
public import Boltzmann.Estimates.Proposition518InitialCapRange
public import Boltzmann.Statistical.FiniteCorrelationError

/-!
# The actual zero-time initial-series forest source

The only consumer is the actual I4 zero-time rate. The literal initial
factorial series is read as the same normalized initial coherent expansion.
The already proved corrected forest bound is pulled to each original subset
of [s], using its genuine initial cap and the existing root-restriction QMP.
Each isolated gain and every original edge factor remains in the full forest
sum. The complement tensor completes precisely the same full product density.

This source supplies the forest integral plus the original excluded-overlap
integral. It does not estimate those forest integrals, absorb their counting
costs, choose the final epsilon rate, or assume a desired correlation bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.BlueprintActualZeroTimeForestSource

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Statistical Boltzmann.Estimates
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Boltzmann.HardSphere.Section4ActualAE
open Boltzmann.HardSphere.Section5InitialGainForestWeight
open scoped ENNReal NNReal BigOperators

noncomputable section

/-- The same full initial tensor and all nonempty subsets of its original
paper-label carrier, with every corrected forest weight appearing once. -/
def actualZeroTimeForestMajorant {d : ℕ} (epsilon : ℝ)
    (f0 : OneParticleProbabilityDensity d) (s : ℕ)
    (z : LabelConfiguration d (paperParticleLabelSet s)) : ℝ≥0∞ :=
  (∏ vertex : Equation571InitialVertex (paperParticleLabelSet s), f0 (z vertex)) *
    ∑ H : PaperLabelSubset s, if H.1.Nonempty then
      ∑ forest : Equation571InitialGainForest H.1,
        ENNReal.ofReal (initialGainForestWeight forest epsilon (fun _ => .near)
          (restrictPaperConfiguration H z)) else 0

private def zeroSubsetEmbedding {s : ℕ} (H : PaperLabelSubset s) :
    Equation571InitialVertex H.1 ↪ Equation571InitialVertex (paperParticleLabelSet s) where
  toFun vertex := ⟨vertex.1, (Finset.mem_powerset.mp H.2) vertex.2⟩
  inj' := fun _ _ equal => Subtype.ext
    (congrArg (fun vertex : Equation571InitialVertex (paperParticleLabelSet s) => vertex.1) equal)

private theorem zeroSubsetRestriction_quasiMeasurePreserving {d s : ℕ} (H : PaperLabelSubset s) :
    MeasureTheory.QuasiMeasurePreserving
      (fun z : LabelConfiguration d (paperParticleLabelSet s) =>
        fun vertex : Equation571InitialVertex H.1 => z (zeroSubsetEmbedding H vertex)) volume volume :=
  actualRootRestriction_quasiMeasurePreserving (Finset.mem_powerset.mp H.2)

private def zeroComplementTensor {d s : ℕ} (H : PaperLabelSubset s)
    (factor : PhasePoint d → ℝ) (z : LabelConfiguration d (paperParticleLabelSet s)) : ℝ :=
  ∏ vertex : Equation571InitialVertex (paperParticleLabelSet s),
    if vertex.1 ∈ H.1 then 1 else factor (z vertex)

private theorem zeroComplement_mul_selected {d s : ℕ} (H : PaperLabelSubset s)
    (factor : PhasePoint d → ℝ) (z : LabelConfiguration d (paperParticleLabelSet s)) :
    zeroComplementTensor H factor z *
        (∏ vertex : Equation571InitialVertex H.1, factor (z (zeroSubsetEmbedding H vertex))) =
      ∏ vertex : Equation571InitialVertex (paperParticleLabelSet s), factor (z vertex) := by
  classical
  let selected : Equation571InitialVertex (paperParticleLabelSet s) → Prop := fun vertex => vertex.1 ∈ H.1
  let names : Equation571InitialVertex H.1 ≃
      {vertex : Equation571InitialVertex (paperParticleLabelSet s) // selected vertex} := {
    toFun := fun vertex => ⟨zeroSubsetEmbedding H vertex, vertex.2⟩
    invFun := fun vertex => ⟨vertex.1.1, vertex.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have priorRead : (∏ vertex : Equation571InitialVertex H.1, factor (z (zeroSubsetEmbedding H vertex))) =
      ∏ vertex : {vertex : Equation571InitialVertex (paperParticleLabelSet s) // selected vertex},
        factor (z vertex.1) := Fintype.prod_equiv names _ _ (fun _ => rfl)
  have complementRead : zeroComplementTensor H factor z =
      ∏ vertex : {vertex : Equation571InitialVertex (paperParticleLabelSet s) // ¬ selected vertex},
        factor (z vertex.1) := by
    unfold zeroComplementTensor
    rw [← Fintype.prod_subtype_mul_prod_subtype selected]
    have selectedOne :
        (∏ vertex : {vertex : Equation571InitialVertex (paperParticleLabelSet s) // selected vertex},
          if vertex.1.1 ∈ H.1 then 1 else factor (z vertex.1)) = 1 :=
      Finset.prod_eq_one (fun vertex _ => ite_eq_left vertex.2)
    rw [selectedOne, one_mul]
    apply Finset.prod_congr rfl
    intro vertex _
    exact ite_eq_right vertex.2
  rw [complementRead, priorRead, mul_comm]
  exact Fintype.prod_subtype_mul_prod_subtype selected
    (fun vertex : Equation571InitialVertex (paperParticleLabelSet s) => factor (z vertex))

private def zeroCoherentTerm {d s : ℕ} (H : PaperLabelSubset s)
    (factor : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (z : LabelConfiguration d (paperParticleLabelSet s)) : ℝ :=
  zeroComplementTensor H factor z *
    cumulant.coherent.value H.1 (fun vertex => z (zeroSubsetEmbedding H vertex))

private theorem zeroActualCoherent_read {d s : ℕ} (factor : PhasePoint d → ℝ)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (z : LabelConfiguration d (paperParticleLabelSet s)) :
    actualCoherentTensorDensity s factor cumulant z =
      ∑ H : PaperLabelSubset s, zeroCoherentTerm H factor cumulant z := by
  let names : {H : Finset ℕ // H ⊆ Finset.Icc 1 s} ≃ PaperLabelSubset s :=
    Equiv.subtypeEquivRight (fun _ => Finset.mem_powerset.symm)
  letI : Fintype {H : Finset ℕ // H ⊆ Finset.Icc 1 s} :=
    Fintype.ofEquiv (PaperLabelSubset s) names.symm
  unfold actualCoherentTensorDensity
  rw [tsum_fintype]
  exact Fintype.sum_equiv names _ _ (fun _ => rfl)

private theorem zeroCoherentDifference_le_nonempty {d s : ℕ} (f0 : OneParticleProbabilityDensity d)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (z : LabelConfiguration d (paperParticleLabelSet s)) :
    |actualCoherentTensorDensity s (fun phase => (f0 phase).toReal) cumulant z -
        ∏ vertex : Equation571InitialVertex (paperParticleLabelSet s), (f0 (z vertex)).toReal| ≤
      ∑ H : PaperLabelSubset s,
        if H.1.Nonempty then |zeroCoherentTerm H (fun phase => (f0 phase).toReal) cumulant z| else 0 := by
  classical
  let empty : PaperLabelSubset s := ⟨∅, by simp⟩
  have emptyTerm : zeroCoherentTerm empty (fun phase => (f0 phase).toReal) cumulant z =
      ∏ vertex : Equation571InitialVertex (paperParticleLabelSet s), (f0 (z vertex)).toReal := by
    simp only [zeroCoherentTerm, empty, cumulant.empty_eq_one, zeroComplementTensor,
      Finset.notMem_empty, ite_false, mul_one]
  have difference : actualCoherentTensorDensity s (fun phase => (f0 phase).toReal) cumulant z -
      (∏ vertex : Equation571InitialVertex (paperParticleLabelSet s), (f0 (z vertex)).toReal) =
      ∑ H ∈ (Finset.univ : Finset (PaperLabelSubset s)).erase empty,
        zeroCoherentTerm H (fun phase => (f0 phase).toReal) cumulant z := by
    rw [zeroActualCoherent_read, ← Finset.sum_erase_add _ _ (Finset.mem_univ empty), emptyTerm]
    ring
  rw [difference]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro H included
    have different := (Finset.mem_erase.mp included).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra absent
    exact different (Subtype.ext (Finset.not_nonempty_iff_eq_empty.mp absent))
  · intro _ _ _
    exact abs_nonneg _

private theorem ae_coherentDifference_le_majorant
    {d s : ℕ} {epsilon : ℝ} (hd : 2 ≤ d) (positive : 0 < epsilon)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
    (cumulantBound : ∀ H : PaperLabelSubset s,
      ∀ᵐ root : LabelConfiguration d H.1 ∂volume,
        |(actualInitialCoherentCumulant hd positive f0 finite).coherent.value H.1 root| ≤
          (∏ vertex : Equation571InitialVertex H.1, (f0 (root vertex)).toReal) *
            ∑ forest : Equation571InitialGainForest H.1,
              initialGainForestWeight forest epsilon (fun _ => .near) root) :
    ∀ᵐ z : PaperConfiguration d s ∂volume,
      ENNReal.ofReal |actualCoherentTensorDensity s (fun phase => (f0 phase).toReal)
        (actualInitialCoherentCumulant hd positive f0 finite) z -
          ∏ vertex : Equation571InitialVertex (paperParticleLabelSet s), (f0 (z vertex)).toReal| ≤
        actualZeroTimeForestMajorant epsilon f0 s z := by
  have pulled (H : PaperLabelSubset s) :=
    (zeroSubsetRestriction_quasiMeasurePreserving (d := d) H).ae (cumulantBound H)
  filter_upwards [ae_all_iff.mpr pulled] with z bounds
  let cumulant := actualInitialCoherentCumulant hd positive f0 finite
  have tensorRead :
      ENNReal.ofReal (∏ vertex : Equation571InitialVertex (paperParticleLabelSet s),
        (f0 (z vertex)).toReal) =
          ∏ vertex : Equation571InitialVertex (paperParticleLabelSet s), f0 (z vertex) := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
    apply Finset.prod_congr rfl
    intro vertex _
    exact ENNReal.ofReal_toReal (finite (z vertex))
  have forestNonnegative (H : PaperLabelSubset s) (forest : Equation571InitialGainForest H.1) :
      0 ≤ initialGainForestWeight forest epsilon (fun _ => .near)
        (restrictPaperConfiguration H z) :=
    mul_nonneg (pow_nonneg (initialLinkFarFactor_pos positive).le _)
      (Finset.prod_nonneg (fun _ _ => (initialLinkDistanceFactor_pos .near positive).le))
  have termBound (H : PaperLabelSubset s) :
      ENNReal.ofReal |zeroCoherentTerm H (fun phase => (f0 phase).toReal) cumulant z| ≤
        (∏ vertex : Equation571InitialVertex (paperParticleLabelSet s), f0 (z vertex)) *
          ∑ forest : Equation571InitialGainForest H.1,
            ENNReal.ofReal (initialGainForestWeight forest epsilon (fun _ => .near)
              (restrictPaperConfiguration H z)) := by
    have complementNonnegative : 0 ≤ zeroComplementTensor H (fun phase => (f0 phase).toReal) z :=
      Finset.prod_nonneg (fun _ _ => by split_ifs <;> positivity)
    have realBound := mul_le_mul_of_nonneg_left (bounds H) complementNonnegative
    rw [← mul_assoc, zeroComplement_mul_selected] at realBound
    change zeroComplementTensor H (fun phase => (f0 phase).toReal) z *
      |cumulant.coherent.value H.1 (restrictPaperConfiguration H z)| ≤
        (∏ vertex : Equation571InitialVertex (paperParticleLabelSet s), (f0 (z vertex)).toReal) *
          ∑ forest : Equation571InitialGainForest H.1,
            initialGainForestWeight forest epsilon (fun _ => .near)
              (restrictPaperConfiguration H z) at realBound
    calc
      _ ≤ ENNReal.ofReal
          ((∏ vertex : Equation571InitialVertex (paperParticleLabelSet s), (f0 (z vertex)).toReal) *
            ∑ forest : Equation571InitialGainForest H.1,
              initialGainForestWeight forest epsilon (fun _ => .near)
                (restrictPaperConfiguration H z)) := by
        apply ENNReal.ofReal_le_ofReal
        change |zeroComplementTensor H (fun phase => (f0 phase).toReal) z *
          cumulant.coherent.value H.1 (restrictPaperConfiguration H z)| ≤ _
        rw [abs_mul, abs_of_nonneg complementNonnegative]
        exact realBound
      _ = _ := by
        rw [ENNReal.ofReal_mul (Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg)),
          tensorRead, ENNReal.ofReal_sum_of_nonneg (fun forest _ => forestNonnegative H forest)]
  calc
    _ ≤ ENNReal.ofReal (∑ H : PaperLabelSubset s,
        if H.1.Nonempty then |zeroCoherentTerm H (fun phase => (f0 phase).toReal) cumulant z| else 0) :=
      ENNReal.ofReal_le_ofReal (zeroCoherentDifference_le_nonempty f0 cumulant z)
    _ = ∑ H : PaperLabelSubset s,
        if H.1.Nonempty then ENNReal.ofReal |zeroCoherentTerm H (fun phase => (f0 phase).toReal) cumulant z| else 0 := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by split_ifs <;> positivity)]
      apply Finset.sum_congr rfl
      intro H _
      split_ifs <;> simp
    _ ≤ ∑ H : PaperLabelSubset s,
        if H.1.Nonempty then
          (∏ vertex : Equation571InitialVertex (paperParticleLabelSet s), f0 (z vertex)) *
            ∑ forest : Equation571InitialGainForest H.1,
              ENNReal.ofReal (initialGainForestWeight forest epsilon (fun _ => .near)
                (restrictPaperConfiguration H z)) else 0 := by
      apply Finset.sum_le_sum
      intro H _
      split_ifs
      · exact termBound H
      · exact le_rfl
    _ = _ := by
      unfold actualZeroTimeForestMajorant
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro H _
      split_ifs <;> simp only [mul_zero]

private def initialSeries {d : ℕ} (epsilon : ℝ) (f0 : OneParticleProbabilityDensity d)
    (s : ℕ) (head : Configuration d s) : ℝ≥0∞ :=
  correlationRescaling d epsilon s *
    ∑' n : ℕ, inverseFactorial n *
      ∫⁻ tail : Configuration d n,
        initialSectorDensity epsilon f0 (appendConfiguration head tail)

private theorem ae_initialSeries_finite_coherent
    {d s : ℕ} {epsilon : ℝ} (hd : 2 ≤ d) (positive : 0 < epsilon)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤) :
    ∀ᵐ head : Configuration d s ∂volume,
      initialSeries epsilon f0 s head ≠ ⊤ ∧
        (initialSeries epsilon f0 s head).toReal =
          actualCoherentTensorDensity s (fun phase => (f0 phase).toReal)
            (actualInitialCoherentCumulant hd positive f0 finite)
            ((paperConfigurationMeasurableEquiv d s).symm head) := by
  have finiteRead := ae_actualTruncatedPositiveCorrelation_finite_toReal hd positive
    (fun _ => 1) 0 1 (by norm_num) 0 (fun _ _ _ => le_rfl) f0 finite s
  have expansion := (actualInitialCoherentCumulant_spec hd positive f0 finite).2.2
    (fun _ => 1) 0 1 s
  filter_upwards [finiteRead, expansion] with head read expand
  change initialSeries epsilon f0 s head ≠ ⊤ ∧
    (initialSeries epsilon f0 s head).toReal =
      actualSignedCorrelation epsilon
        (actualTruncatedInitialSector hd positive (fun _ => 1) 0 1 0 f0) s head at read
  refine ⟨read.1, read.2.trans ?_⟩
  exact expand.trans (add_zero _)

private theorem excludedOverlap_read {d s : ℕ} (epsilon : ℝ)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
    (head : Configuration d s) :
    ENNReal.ofReal |(∏ label, (f0 (head label)).toReal) -
      (boltzmannProductComparison epsilon s f0 head).toReal| =
        (nonoverlapSet d s epsilon)ᶜ.indicator (productDensity f0) head := by
  by_cases inside : Nonoverlap epsilon head
  · have outside : head ∉ (nonoverlapSet d s epsilon)ᶜ := fun member => member inside
    rw [Set.indicator_of_notMem outside, boltzmannProductComparison_toReal,
      nonoverlapIndicator_of_nonoverlap inside]
    simp only [ENNReal.toReal_one, mul_one, sub_self, abs_zero, ENNReal.ofReal_zero]
  · have belongs : head ∈ (nonoverlapSet d s epsilon)ᶜ := inside
    rw [Set.indicator_of_mem belongs, boltzmannProductComparison_toReal,
      nonoverlapIndicator_of_not_nonoverlap inside]
    rw [ENNReal.toReal_zero, mul_zero, sub_zero,
      abs_of_nonneg (Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg)),
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
    apply Finset.prod_congr rfl
    intro label _
    exact ENNReal.ofReal_toReal (finite (head label))

/-- The original unsimplified initial-sector series is bounded by the
SAME full corrected-forest integral and original excluded-overlap integral.
The existing initial-cumulant producer supplies the threshold and every
subset bound; neither finiteness nor a target correlation rate is assumed. -/
theorem exists_pos_initialSeriesError_le_initialForest_plus_overlap_fixedScales
    (d L : ℕ) (rho : ℝ≥0∞) (hd : 2 ≤ d) (rhoFinite : rho ≠ ⊤) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ parameters : Proposition325Parameters,
        parameters.DimensionCompatible d → parameters.L = L → parameters.epsilon ≤ epsilon0 →
        ∀ s : ℕ, (s : ℝ) ≤ |Real.log parameters.epsilon| →
        ∀ (f0 : OneParticleProbabilityDensity d) (_finite : ∀ phase, f0 phase ≠ ⊤),
          AESpatialDensityBound (fun phase => f0 phase) rho →
          (∫⁻ head : Configuration d s,
            absoluteDifference
              (correlationRescaling d parameters.epsilon s *
                ∑' n : ℕ, inverseFactorial n *
                  ∫⁻ tail : Configuration d n,
                    initialSectorDensity parameters.epsilon f0 (appendConfiguration head tail))
              (boltzmannProductComparison parameters.epsilon s f0 head)) ≤
            (∫⁻ z : LabelConfiguration d (paperParticleLabelSet s),
              actualZeroTimeForestMajorant parameters.epsilon f0 s z) +
              ∫⁻ head : Configuration d s in (nonoverlapSet d s parameters.epsilon)ᶜ,
                productDensity f0 head := by
  obtain ⟨epsilon0, positive0, initialBound⟩ :=
    exists_pos_ae_actualInitialCumulant_le_initialGainForestSum_fixedScales d L rho hd rhoFinite
  refine ⟨epsilon0, positive0, ?_⟩
  intro parameters compatible sameL small s logCap f0 finite spatial
  have cumulantBound (H : PaperLabelSubset s) := initialBound parameters compatible sameL small H
    (paperLabelSubset_card_le_A_zero_of_cast_le_log parameters compatible (by omega) H logCap)
    f0 finite spatial (fun _ _ => .near)
  have coherentBound := ae_coherentDifference_le_majorant hd parameters.epsilon_positive
    f0 finite cumulantBound
  let chart := (paperConfigurationMeasurableEquiv d s).symm
  have preserving : MeasurePreserving chart volume volume :=
    (measurePreserving_paperConfigurationToConfiguration d s).symm
      (paperConfigurationMeasurableEquiv d s)
  have pulled := preserving.quasiMeasurePreserving.ae coherentBound
  have errorBound : ∀ᵐ head : Configuration d s ∂volume,
      absoluteDifference (initialSeries parameters.epsilon f0 s head)
        (boltzmannProductComparison parameters.epsilon s f0 head) ≤
          actualZeroTimeForestMajorant parameters.epsilon f0 s (chart head) +
            (nonoverlapSet d s parameters.epsilon)ᶜ.indicator (productDensity f0) head := by
    filter_upwards [ae_initialSeries_finite_coherent hd parameters.epsilon_positive f0 finite,
      pulled] with head read bound
    have tensorRead := oneParticleTensorComplement_empty_symm_apply
      (fun phase => (f0 phase).toReal) head
    change (∏ vertex : Equation571InitialVertex (paperParticleLabelSet s),
      (f0 (chart head vertex)).toReal) = ∏ label, (f0 (head label)).toReal at tensorRead
    rw [tensorRead] at bound
    rw [absoluteDifference_eq_ofReal_abs read.1
      (boltzmannProductComparison_ne_top_of_finite parameters.epsilon s f0 finite head), read.2]
    calc
      _ ≤ ENNReal.ofReal
          |actualCoherentTensorDensity s (fun phase => (f0 phase).toReal)
            (actualInitialCoherentCumulant hd parameters.epsilon_positive f0 finite) (chart head) -
              ∏ label, (f0 (head label)).toReal| +
          ENNReal.ofReal |(∏ label, (f0 (head label)).toReal) -
            (boltzmannProductComparison parameters.epsilon s f0 head).toReal| := by
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
      _ ≤ _ := add_le_add bound (excludedOverlap_read parameters.epsilon f0 finite head).le
  have overlapMeas : Measurable
      ((nonoverlapSet d s parameters.epsilon)ᶜ.indicator (productDensity f0)) :=
    (measurable_productDensity f0.measurable_toFun).indicator
      (measurableSet_nonoverlapSet d s parameters.epsilon).compl
  change (∫⁻ head : Configuration d s, absoluteDifference
    (initialSeries parameters.epsilon f0 s head)
    (boltzmannProductComparison parameters.epsilon s f0 head)) ≤ _
  calc
    _ ≤ ∫⁻ head : Configuration d s,
        actualZeroTimeForestMajorant parameters.epsilon f0 s (chart head) +
          (nonoverlapSet d s parameters.epsilon)ᶜ.indicator (productDensity f0) head :=
      lintegral_mono_ae errorBound
    _ = (∫⁻ head : Configuration d s,
        actualZeroTimeForestMajorant parameters.epsilon f0 s (chart head)) +
        ∫⁻ head : Configuration d s,
          (nonoverlapSet d s parameters.epsilon)ᶜ.indicator (productDensity f0) head :=
      lintegral_add_right' _ overlapMeas.aemeasurable
    _ = _ := by
      rw [preserving.lintegral_comp_emb chart.measurableEmbedding
        (actualZeroTimeForestMajorant parameters.epsilon f0 s),
        lintegral_indicator (measurableSet_nonoverlapSet d s parameters.epsilon).compl]

end
end Boltzmann.Main.BlueprintActualZeroTimeForestSource
