module

public import Boltzmann.HardSphere.Section5ActualNextResidualIntegrable
public import Boltzmann.HardSphere.Section5ActualResidualFamilyIteration
public import Boltzmann.HardSphere.Section4ActualPositiveCorrelation
public import Boltzmann.HardSphere.Equation587OriginalRootRelabeling
public import Boltzmann.Main.Proposition518Equation570CumulantFamilyConstructor

/-!
# The actual initial coherent tensor expansion with zero residual

The target is the unchanged initial grand-canonical factorial correlation.
Its empty value is read from the normalized initial mass. The existing
finite triangular constructor then supplies the coefficients. Actual initial
sector symmetry gives their carrier naturality, and the original correlation
L1 and disjoint tensor L1 producers give every coefficient L1 by induction.
This constructs the initial input of the actual Chapter 5 recurrence; no
initial expansion, residual bound or local Penrose identity is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Section4ActualAE
open Boltzmann.Main
open scoped NNReal ENNReal BigOperators
noncomputable section

namespace ActualInitialCoherentConstruction

variable {d : ℕ} {epsilon : ℝ}

private def native (epsilon : ℝ) (f0 : OneParticleProbabilityDensity d) (s : ℕ) :
    Configuration d s → ℝ :=
  actualSignedCorrelation epsilon (fun _ point => (initialSectorDensity epsilon f0 point).toReal) s

private def headPermutation {s : ℕ} (names : Equiv.Perm (Fin s)) (n : ℕ) : Equiv.Perm (Fin (s + n)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr names (Equiv.refl (Fin n))).trans finSumFinEquiv)

private theorem append_permutation {s n : ℕ} (names : Equiv.Perm (Fin s))
    (head : Configuration d s) (tail : Configuration d n) :
    relabelConfiguration (headPermutation names n) (appendConfiguration head tail) =
      appendConfiguration (relabelConfiguration names head) tail := by
  funext particle
  refine Fin.addCases (fun left => ?_) (fun right => ?_) particle
  · simp [relabelConfiguration, headPermutation]
  · simp [relabelConfiguration, headPermutation]

private theorem native_symmetric (f0 : OneParticleProbabilityDensity d)
    (s : ℕ) (names : Equiv.Perm (Fin s)) (head : Configuration d s) :
    native epsilon f0 s (fun label => head (names label)) = native epsilon f0 s head := by
  unfold native actualSignedCorrelation
  apply congrArg (fun value => epsilon ^ (s * (d - 1)) * value)
  apply tsum_congr
  intro n
  apply congrArg (fun value => (inverseFactorial n).toReal * value)
  apply integral_congr_ae
  filter_upwards [] with tail
  change (initialSectorDensity epsilon f0 (appendConfiguration (relabelConfiguration names head) tail)).toReal = _
  rw [← append_permutation]
  exact congrArg ENNReal.toReal (permutationInvariant_initialSectorDensity epsilon f0
    (headPermutation names n) (appendConfiguration head tail))

private theorem empty_tail (f0 : OneParticleProbabilityDensity d)
    (root : Configuration d 0) (n : ℕ) :
    (∫⁻ tail : Configuration d n, initialSectorDensity epsilon f0 (appendConfiguration root tail)) =
      ∫⁻ point : Configuration d n, initialSectorDensity epsilon f0 point := by
  let names : Fin n ≃ Fin (0 + n) := finCongr (Nat.zero_add n).symm
  let chart := MeasurableEquiv.piCongrLeft (fun _ : Fin (0 + n) => PhasePoint d) names
  have read (tail : Configuration d n) : chart tail = appendConfiguration root tail := by
    funext particle
    obtain ⟨old, rfl⟩ := names.surjective particle
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    have coordinate : names old = Fin.natAdd 0 old := by
      apply Fin.ext
      change old.1 = 0 + old.1
      exact (Nat.zero_add _).symm
    rw [coordinate, appendConfiguration_natAdd]
  have preserving := volume_measurePreserving_piCongrLeft (fun _ : Fin (0 + n) => PhasePoint d) names
  have same := preserving.lintegral_comp
    (f := fun point : Configuration d (0 + n) => initialSectorDensity epsilon f0 point)
    (measurable_initialSectorDensity (ε := epsilon) f0.measurable_toFun)
  change (∫⁻ tail : Configuration d n, initialSectorDensity epsilon f0 (chart tail)) =
    (∫⁻ point : Configuration d (0 + n), initialSectorDensity epsilon f0 point) at same
  simp only [read] at same
  exact same.trans (congrArg
    (fun k : ℕ => ∫⁻ point : Configuration d k, initialSectorDensity epsilon f0 point)
    (Nat.zero_add n))

private theorem positive_empty (hd : 2 ≤ d) (positive : 0 < epsilon)
    (f0 : OneParticleProbabilityDensity d) (root : Configuration d 0) :
    actualTruncatedPositiveCorrelation hd positive (fun _ => 1) 0 1 0 f0 0 root = 1 := by
  change correlationRescaling d epsilon 0 *
    (∑' n : ℕ, inverseFactorial n *
      ∫⁻ tail : Configuration d n, initialSectorDensity epsilon f0 (appendConfiguration root tail)) = 1
  simp only [correlationRescaling, mul_zero, pow_zero, one_mul]
  simp_rw [empty_tail f0 root]
  have mass := totalInitialGrandCanonicalMass_eq_one positive f0
  unfold totalInitialGrandCanonicalMass at mass
  simp only [initialSectorMeasure, sectorMeasure_apply _ MeasurableSet.univ, setLIntegral_univ] at mass
  exact mass

private theorem native_empty (hd : 2 ≤ d) (positive : 0 < epsilon)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (root : Configuration d 0) : native epsilon f0 0 root = 1 := by
  letI (i : Fin 0) : IsProbabilityMeasure (volume : Measure (PhasePoint d)) := Fin.elim0 i
  haveI : IsProbabilityMeasure (volume : Measure (Configuration d 0)) := inferInstance
  have actual := ae_actualTruncatedPositiveCorrelation_finite_toReal hd positive (fun _ => 1) 0
    1 (by norm_num) 0 (by intro layer positiveLayer bounded; omega) f0 finite 0
  obtain ⟨point, read⟩ := actual.exists
  rw [positive_empty hd positive f0 point, ENNReal.toReal_one] at read
  have same : native epsilon f0 0 point = 1 := read.2.symm
  exact (congrArg (native epsilon f0 0) (Subsingleton.elim root point)).trans same

private def correlationCardinal (hd : 2 ≤ d) (positive : 0 < epsilon)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤) :
    Definition514Remark517CardinalityCumulant d where
  value := native epsilon f0
  symmetric s names root := (native_symmetric f0 s names root).symm
  empty_eq_one := native_empty hd positive f0 finite

private def target (hd : 2 ≤ d) (positive : 0 < epsilon)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤) :
    Definition514NormalizedRelabelingCoherentCumulant d :=
  (correlationCardinal hd positive f0 finite).toNormalizedCoherent

variable (hd : 2 ≤ d) (positive : 0 < epsilon)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)

private abbrev factor (point : PhasePoint d) : ℝ := (f0 point).toReal
private abbrev coefficient : Equation570CumulantFamily d :=
  equation570CumulantFamilyOfCorrelation (factor f0) (target hd positive f0 finite).coherent.value

private theorem factor_integrable : Integrable (factor f0) :=
  integrable_toReal_of_lintegral_ne_top f0.measurable_toFun.aemeasurable
    (by rw [f0.lintegral_eq_one]; exact ENNReal.one_ne_top)

private theorem target_integrable (Q : Finset ℕ) :
    Integrable ((target hd positive f0 finite).coherent.value Q) := by
  have nativeL1 : Integrable (native epsilon f0 Q.card) :=
    integrable_actualSignedCorrelation hd positive (fun _ => 1) 0 1 0
      (by intro layer positiveLayer bounded; omega) f0 finite Q.card
  let chart := MeasurableEquiv.piCongrLeft (fun _ : Fin Q.card => PhasePoint d) Q.equivFin
  have preserving : MeasurePreserving chart := volume_measurePreserving_piCongrLeft
    (fun _ : Fin Q.card => PhasePoint d) Q.equivFin
  refine (preserving.integrable_comp_of_integrable nativeL1).congr
    (Filter.Eventually.of_forall fun root => ?_)
  apply congrArg (native epsilon f0 Q.card)
  funext index
  change (Equiv.piCongrLeft (fun _ : Fin Q.card => PhasePoint d) Q.equivFin) root index = _
  simp only [Equiv.piCongrLeft_apply_eq_cast, cast_eq]

private def top (Q : Finset ℕ) : Equation570Subset Q := ⟨Q, Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩

private def term {Q : Finset ℕ} (H : Equation570Subset Q) (root : LabelConfiguration d Q) : ℝ :=
  equation570TensorComplement (factor f0) H root * coefficient hd positive f0 finite H.1 (equation570Restrict H root)

private theorem coefficient_eq (Q : Finset ℕ) (root : LabelConfiguration d Q) :
    coefficient hd positive f0 finite Q root = (target hd positive f0 finite).coherent.value Q root -
      ∑ H : Equation570Subset Q, if H = top Q then 0 else term hd positive f0 finite H root := by
  unfold coefficient
  rw [equation570CumulantFamilyOfCorrelation_eq]
  apply congrArg (fun value => (target hd positive f0 finite).coherent.value Q root - value)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (top Q))]
  simp only [ite_true, add_zero]
  apply Finset.sum_congr rfl
  intro H member
  have absent : H ≠ top Q := (Finset.mem_erase.mp member).1
  rw [ite_eq_right absent]
  rfl

private def permutation {Q R : Finset ℕ}
    (names : {label : ℕ // label ∈ Q} ≃ {label : ℕ // label ∈ R}) : Equiv.Perm ℕ :=
  Equation587OriginalRootRelabeling.rootPermutation names

private theorem permutation_apply {Q R : Finset ℕ}
    (names : {label : ℕ // label ∈ Q} ≃ {label : ℕ // label ∈ R}) (label : {label : ℕ // label ∈ Q}) :
    permutation names label.1 = (names label).1 :=
  Equation587OriginalRootRelabeling.rootPermutation_apply names label

private theorem permutation_map {Q R : Finset ℕ}
    (names : {label : ℕ // label ∈ Q} ≃ {label : ℕ // label ∈ R}) : Q.map (permutation names).toEmbedding = R := by
  simpa only [Finset.map_eq_image, Equiv.coe_toEmbedding, permutation] using
    Equation587OriginalRootRelabeling.rootPermutation_image names

private def subsetNames {Q R : Finset ℕ}
    (names : {label : ℕ // label ∈ Q} ≃ {label : ℕ // label ∈ R}) : Equation570Subset Q ≃ Equation570Subset R :=
  (permutation names).finsetCongr.subtypeEquiv (fun H => by
    change H ∈ Q.powerset ↔ H.map (permutation names).toEmbedding ∈ R.powerset
    rw [Finset.mem_powerset, Finset.mem_powerset]
    exact Finset.map_subset_map.symm.trans (Iff.of_eq
      (congrArg (fun U => H.map (permutation names).toEmbedding ⊆ U) (permutation_map names))))

private theorem subsetNames_mem {Q R : Finset ℕ}
    (names : {label : ℕ // label ∈ Q} ≃ {label : ℕ // label ∈ R}) (H : Equation570Subset Q)
    (label : {label : ℕ // label ∈ Q}) : (names label).1 ∈ (subsetNames names H).1 ↔ label.1 ∈ H.1 := by
  change (names label).1 ∈ H.1.map (permutation names).toEmbedding ↔ _
  rw [← permutation_apply names label]
  simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply]

private def markedNames {Q R : Finset ℕ}
    (names : {label : ℕ // label ∈ Q} ≃ {label : ℕ // label ∈ R}) (H : Equation570Subset Q) :
    {label : ℕ // label ∈ H.1} ≃ {label : ℕ // label ∈ (subsetNames names H).1} :=
  (permutation names).subtypeEquiv (fun label => by
    change label ∈ H.1 ↔ permutation names label ∈ H.1.map (permutation names).toEmbedding
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply])

private theorem subsetNames_top {Q R : Finset ℕ}
    (names : {label : ℕ // label ∈ Q} ≃ {label : ℕ // label ∈ R}) : subsetNames names (top Q) = top R :=
  Subtype.ext (permutation_map names)

private theorem tensor_read {Q R : Finset ℕ}
    (names : {label : ℕ // label ∈ Q} ≃ {label : ℕ // label ∈ R}) (H : Equation570Subset Q)
    (root : LabelConfiguration d R) :
    equation570TensorComplement (factor f0) (subsetNames names H) root =
      equation570TensorComplement (factor f0) H (fun label => root (names label)) := by
  unfold equation570TensorComplement
  symm
  apply Fintype.prod_equiv names
  intro label
  by_cases belongs : label.1 ∈ H.1
  · have mapped : (names label).1 ∈ (subsetNames names H).1 :=
      (subsetNames_mem names H label).mpr belongs
    simp only [ite_eq_left belongs, ite_eq_left mapped]
  · have mapped : (names label).1 ∉ (subsetNames names H).1 :=
      (subsetNames_mem names H label).not.mpr belongs
    simp only [ite_eq_right belongs, ite_eq_right mapped]

private theorem term_read {Q R : Finset ℕ}
    (names : {label : ℕ // label ∈ Q} ≃ {label : ℕ // label ∈ R}) (H : Equation570Subset Q)
    (natural : ∀ z : LabelConfiguration d (subsetNames names H).1,
      coefficient hd positive f0 finite (subsetNames names H).1 z =
        coefficient hd positive f0 finite H.1 (fun label => z (markedNames names H label)))
    (root : LabelConfiguration d R) :
    term hd positive f0 finite (subsetNames names H) root =
      term hd positive f0 finite H (fun label => root (names label)) := by
  unfold term
  rw [tensor_read f0 names H root, natural]
  apply congrArg (fun value => equation570TensorComplement (factor f0) H (fun label => root (names label)) * value)
  apply congrArg (coefficient hd positive f0 finite H.1)
  funext label
  apply congrArg root
  apply Subtype.ext
  exact permutation_apply names ⟨label.1, Finset.mem_powerset.mp H.2 label.2⟩

private theorem coefficient_natural {Q R : Finset ℕ}
    (names : {label : ℕ // label ∈ Q} ≃ {label : ℕ // label ∈ R})
    (root : LabelConfiguration d R) :
    coefficient hd positive f0 finite R root =
      coefficient hd positive f0 finite Q (fun label => root (names label)) := by
  generalize size : Q.card = n
  induction n using Nat.strong_induction_on generalizing Q R with
  | h n ih =>
      rw [coefficient_eq, coefficient_eq, (target hd positive f0 finite).coherent.natural names root]
      apply congrArg (fun value => (target hd positive f0 finite).coherent.value Q
        (fun label => root (names label)) - value)
      symm
      apply Fintype.sum_equiv (subsetNames names)
      intro H
      by_cases topH : H = top Q
      · rw [topH, subsetNames_top, ite_eq_left rfl, ite_eq_left rfl]
      · have notTop : subsetNames names H ≠ top R := by
          intro same
          exact topH ((subsetNames names).injective (same.trans (subsetNames_top names).symm))
        rw [ite_eq_right topH, ite_eq_right notTop]
        symm
        apply term_read hd positive f0 finite names H
        intro previous
        have proper : H.1 ⊂ Q := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.mem_powerset.mp H.2, fun same => topH (Subtype.ext same)⟩
        exact ih H.1.card (by rw [← size]; exact Finset.card_lt_card proper)
          (markedNames names H) previous rfl

private def paperNames (Q : Finset ℕ) : {label : ℕ // label ∈ Q} ≃ Definition46ParticleLabel Q.card :=
  Q.equivFin.trans (paperParticleLabelEquivFin Q.card).symm

private theorem term_integrable {Q : Finset ℕ} (H : Equation570Subset Q)
    (previousL1 : Integrable (coefficient hd positive f0 finite H.1)) :
    Integrable (term hd positive f0 finite H) := by
  let names := paperNames Q
  let mapped := subsetNames names H
  let chart := MeasurableEquiv.piCongrLeft (fun _ : Definition46ParticleLabel Q.card => PhasePoint d) names
  have preserving := volume_measurePreserving_piCongrLeft
    (fun _ : Definition46ParticleLabel Q.card => PhasePoint d) names
  let oldChart := MeasurableEquiv.piCongrLeft (fun _ : {label : ℕ // label ∈ mapped.1} => PhasePoint d)
    (markedNames names H)
  have oldPreserving := volume_measurePreserving_piCongrLeft
    (fun _ : {label : ℕ // label ∈ mapped.1} => PhasePoint d) (markedNames names H)
  have mappedL1 : Integrable (coefficient hd positive f0 finite mapped.1) := by
    refine ((oldPreserving.symm oldChart).integrable_comp_of_integrable previousL1).congr
      (Filter.Eventually.of_forall fun previous => ?_)
    have natural := coefficient_natural hd positive f0 finite (markedNames names H) previous
    refine Eq.trans ?_ natural.symm
    apply congrArg (coefficient hd positive f0 finite H.1)
    funext label
    change (Equiv.piCongrLeft (fun _ : {label : ℕ // label ∈ mapped.1} => PhasePoint d)
      (markedNames names H)).symm previous label = _
    simp only [Equiv.piCongrLeft_symm_apply]
    rfl
  have canonical := integrable_actualTensorTerm
    ⟨mapped.1, Finset.mem_powerset.mp mapped.2⟩ (factor f0)
    (coefficient hd positive f0 finite mapped.1) (factor_integrable f0) mappedL1
  refine (preserving.integrable_comp_of_integrable canonical).congr
    (Filter.Eventually.of_forall fun root => ?_)
  have natural := term_read hd positive f0 finite names H
    (fun previous => coefficient_natural hd positive f0 finite (markedNames names H) previous) (chart root)
  refine natural.trans ?_
  apply congrArg (term hd positive f0 finite H)
  funext label
  exact MeasurableEquiv.piCongrLeft_apply_apply names
    (β := fun _ : Definition46ParticleLabel Q.card => PhasePoint d) root label

private theorem coefficient_integrable (Q : Finset ℕ) :
    Integrable (coefficient hd positive f0 finite Q) := by
  induction Q using Finset.strongInductionOn with
  | _ Q ih =>
      have each (H : Equation570Subset Q) :
          Integrable (fun root : LabelConfiguration d Q =>
            if H = top Q then 0 else term hd positive f0 finite H root) := by
        by_cases topH : H = top Q
        · simp only [ite_eq_left topH]
          exact integrable_zero _ _ _
        · simp only [ite_eq_right topH]
          apply term_integrable hd positive f0 finite H
          apply ih H.1
          exact Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.mem_powerset.mp H.2, fun same => topH (Subtype.ext same)⟩
      refine ((target_integrable hd positive f0 finite Q).sub
        (integrable_finsetSum Finset.univ (fun H _ => each H))).congr
        (Filter.Eventually.of_forall fun root => ?_)
      exact (coefficient_eq hd positive f0 finite Q root).symm

private theorem target_paper (N : ℕ) (initial : Configuration d N) :
    (target hd positive f0 finite).coherent.value (Finset.Icc 1 N)
      ((paperConfigurationMeasurableEquiv d N).symm initial) = native epsilon f0 N initial := by
  let Q := Finset.Icc 1 N
  have card : Q.card = N := by simp [Q, Nat.card_Icc]
  let cardinal := correlationCardinal hd positive f0 finite
  change cardinal.value Q.card (fun i =>
    ((paperConfigurationMeasurableEquiv d N).symm initial) (Q.equivFin.symm i)) = _
  rw [cardinal.value_cast card]
  let names : Equiv.Perm (Fin N) := (finCongr card).symm.trans
    (Q.equivFin.symm.trans (paperParticleLabelEquivFin N))
  have read : (fun i : Fin N =>
      ((paperConfigurationMeasurableEquiv d N).symm initial)
        (Q.equivFin.symm ((finCongr card).symm i))) = (fun i => initial (names i)) := by
    funext i
    exact paperConfigurationMeasurableEquiv_symm_apply initial _
  change native epsilon f0 N _ = _
  rw [read]
  exact native_symmetric f0 N names initial

end ActualInitialCoherentConstruction

open ActualInitialCoherentConstruction

/-- The initial cumulant is constructed from the actual normalized initial
factorial correlation by the existing triangular subset inversion. -/
def actualInitialCoherentCumulant {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤) :
    Definition514NormalizedRelabelingCoherentCumulant d where
  coherent := {
    value := coefficient hd positive f0 finite
    natural := coefficient_natural hd positive f0 finite }
  empty_eq_one root := (equation570CumulantFamilyOfCorrelation_empty
    (factor f0) (target hd positive f0 finite).coherent.value root).trans
      ((target hd positive f0 finite).empty_eq_one root)

/-- The actual initial recurrence input: genuine factor/coefficient L1 and
the original correlation expansion with identically zero initial residual.
The zero-particle case is included and comes from the initial total mass. -/
theorem actualInitialCoherentCumulant_spec {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤) :
    Integrable (fun point => (f0 point).toReal) ∧
      (∀ H, Integrable ((actualInitialCoherentCumulant hd positive f0 finite).coherent.value H)) ∧
      ∀ (caps : ℕ → ℕ) (Gamma : ℕ) (tau : ℝ≥0) (N : ℕ),
        ∀ᵐ initial : Configuration d N ∂volume,
          actualSignedCorrelation epsilon (actualTruncatedInitialSector hd positive caps Gamma tau 0 f0) N initial =
            actualCoherentTensorDensity N (fun point => (f0 point).toReal)
              (actualInitialCoherentCumulant hd positive f0 finite)
              ((paperConfigurationMeasurableEquiv d N).symm initial) + 0 := by
  refine ⟨factor_integrable f0, coefficient_integrable hd positive f0 finite, ?_⟩
  intro caps Gamma tau N
  filter_upwards [] with initial
  rw [add_zero]
  have expansion := equation570Expansion_cumulantFamilyOfCorrelation (factor f0)
    (target hd positive f0 finite).coherent.value (Finset.Icc 1 N)
    ((paperConfigurationMeasurableEquiv d N).symm initial)
  have read := target_paper hd positive f0 finite N initial
  change native epsilon f0 N initial = _
  rw [← read, ← expansion]
  unfold equation570Expansion actualCoherentTensorDensity
  let names : {H : Finset ℕ // H ⊆ Finset.Icc 1 N} ≃ Equation570Subset (Finset.Icc 1 N) :=
    Equiv.subtypeEquivRight (fun _ => Finset.mem_powerset.symm)
  letI : Fintype {H : Finset ℕ // H ⊆ Finset.Icc 1 N} :=
    Fintype.ofEquiv (Equation570Subset (Finset.Icc 1 N)) names.symm
  rw [tsum_fintype]
  symm
  apply Fintype.sum_equiv names
  intro H
  rfl

open Section5ActualErrorSplit Section5ActualResidualFamilyNormBound
open Section5ActualResidualFamilyIteration

/-- The actual residual family bound with its initial data constructed from
the normalized initial density. No initial tensor expansion or cumulant L1
is an input to this bound. The first-error term is unchanged. -/
theorem exists_pos_actualInitialLayerResidualFamily_le_sum
    (d L Gamma : ℕ) (hd : 2 ≤ d) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ parameters : Proposition325Parameters,
        parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
        parameters.epsilon ≤ epsilon0 →
        ∀ (two : ∀ ell, 1 ≤ ell → ell ≤ parameters.L → 2 ≤ parameters.Lambda ell)
          (f0 : OneParticleProbabilityDensity d),
          (∀ point, f0 point ≠ ⊤) →
          let residual := actualLayerResidualFamily parameters hd two f0
          let firstError : ℕ → ∀ N, Configuration d N → ℝ := fun k =>
            if active : 1 ≤ k ∧ k ≤ parameters.L then
              fun N => actualNextErrorOne
                (parameters := ⟨parameters.Lambda k, parameters.Gamma⟩) (ell := k) (s := N)
                (two k active.1 active.2) hd parameters.epsilon_positive parameters.tau
                parameters.Lambda (k - 1) f0 (residual (k - 1))
            else fun _ _ => 0
          ∀ ell, ell ≤ parameters.L → ∀ s, s ≤ parameters.A ell →
            Integrable (residual ell s) ∧
              ENNReal.ofReal (∫ head : Configuration d s, |residual ell s head|) ≤
                ∑ k ∈ Finset.Icc 1 ell,
                  ENNReal.ofReal (actualResidualFamilyL1Max (parameters.A k) (firstError k)) *
                    ∏ j ∈ Finset.Icc (k + 1) ell,
                      ENNReal.ofReal (parameters.epsilon ^
                        (-((2 * (d - 1) * (parameters.Lambda j ^ 2 * parameters.A j) : ℕ) : ℤ))) := by
  obtain ⟨epsilon0, thresholdPositive, bound⟩ :=
    exists_pos_actualLayerResidualFamily_le_sum d L Gamma hd
  refine ⟨epsilon0, thresholdPositive, ?_⟩
  intro parameters dimension layers gamma small two f0 finite
  have initial := actualInitialCoherentCumulant_spec hd parameters.epsilon_positive f0 finite
  exact bound parameters dimension layers gamma small two f0 finite
    (fun point => (f0 point).toReal) initial.1
    (actualInitialCoherentCumulant hd parameters.epsilon_positive f0 finite) initial.2.1
    (fun N => by
      simpa only [add_zero] using
        initial.2.2 parameters.Lambda parameters.Gamma parameters.tau.1 N)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
