module

public import Boltzmann.HardSphere.Section5ActualRegularMarkedProductsSymmetry
public import Boltzmann.HardSphere.Section5ActualEquation561ClassSum
public import Boltzmann.HardSphere.Section5ActualRawCumulantRootNormalization

/-!
# Canonical AE symmetry of the actual next raw cumulant

The original equation-(5.61) sum is root symmetric by the actual regular
class products. Strong induction removes its proper-subset terms. Each
lower-order comparison uses the genuine increasing-root normalization,
and its conull set is pulled to all roots by the actual restriction map.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Section5ActualRawCumulantRootNormalization
open scoped NNReal BigOperators
noncomputable section

private abbrev Root (s : ℕ) := {label : ℕ // label ∈ Finset.Icc 1 s}
private abbrev Subsets (s : ℕ) := {H : Finset ℕ // H ⊆ Finset.Icc 1 s}
private def allRoots (s : ℕ) : Subsets s := ⟨Finset.Icc 1 s, Finset.Subset.refl _⟩

private def rootPermutation {s : ℕ} (names : Equiv.Perm (Root s)) : Equiv.Perm ℕ :=
  names.subtypeCongr (Equiv.refl {label : ℕ // label ∉ Finset.Icc 1 s})

private theorem rootPermutation_apply {s : ℕ} (names : Equiv.Perm (Root s)) (label : Root s) :
    rootPermutation names label.val = (names label).val :=
  Equiv.Perm.subtypeCongr.left_apply_subtype names _ label

private theorem rootPermutation_mem {s : ℕ} (names : Equiv.Perm (Root s)) (label : ℕ) :
    rootPermutation names label ∈ Finset.Icc 1 s ↔ label ∈ Finset.Icc 1 s := by
  by_cases belongs : label ∈ Finset.Icc 1 s
  · rw [show rootPermutation names label = (names ⟨label, belongs⟩).val from rootPermutation_apply names ⟨label, belongs⟩]
    exact iff_of_true (names ⟨label, belongs⟩).property belongs
  · simp only [rootPermutation, Equiv.Perm.subtypeCongr.right_apply names _ belongs,
      Equiv.refl_apply, belongs]

private def subsetNames {s : ℕ} (names : Equiv.Perm (Root s)) : Subsets s ≃ Subsets s :=
  (rootPermutation names).finsetCongr.subtypeEquiv (fun H => by
    change H ⊆ Finset.Icc 1 s ↔ H.map (rootPermutation names).toEmbedding ⊆ Finset.Icc 1 s
    constructor
    · intro included label member
      obtain ⟨original, originalMem, rfl⟩ := Finset.mem_map.mp member
      exact (rootPermutation_mem names original).mpr (included originalMem)
    · intro included label member
      exact (rootPermutation_mem names label).mp (included (Finset.mem_map.mpr ⟨label, member, rfl⟩)))

private def markedNames {s : ℕ} (names : Equiv.Perm (Root s)) (H : Subsets s) :
    {label : ℕ // label ∈ H.val} ≃ {label : ℕ // label ∈ (subsetNames names H).val} :=
  (rootPermutation names).subtypeEquiv (fun label => by
    change label ∈ H.val ↔ rootPermutation names label ∈ H.val.map (rootPermutation names).toEmbedding
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply])

private theorem subsetNames_all {s : ℕ} (names : Equiv.Perm (Root s)) :
    subsetNames names (allRoots s) = allRoots s := by
  apply Subtype.ext
  change (Finset.Icc 1 s).map (rootPermutation names).toEmbedding = Finset.Icc 1 s
  ext label
  rw [Finset.mem_map_equiv]
  simpa only [Equiv.apply_symm_apply] using
    (rootPermutation_mem names ((rootPermutation names).symm label)).symm

private theorem subsetNames_all_iff {s : ℕ} (names : Equiv.Perm (Root s)) (H : Subsets s) :
    subsetNames names H = allRoots s ↔ H = allRoots s := by
  constructor
  · intro same
    exact (subsetNames names).injective (same.trans (subsetNames_all names).symm)
  · rintro rfl
    exact subsetNames_all names

private def complementNames {s : ℕ} (names : Equiv.Perm (Root s)) (H : Subsets s) :
    {label : ℕ // label ∈ Finset.Icc 1 s \ H.val} ≃
      {label : ℕ // label ∈ Finset.Icc 1 s \ (subsetNames names H).val} :=
  (rootPermutation names).subtypeEquiv (fun label => by
    change label ∈ Finset.Icc 1 s \ H.val ↔
      rootPermutation names label ∈ Finset.Icc 1 s \ H.val.map (rootPermutation names).toEmbedding
    simp only [Finset.mem_sdiff, rootPermutation_mem, Finset.mem_map_equiv, Equiv.symm_apply_apply])

private def canonicalNames (Q : Finset ℕ) (n : ℕ) (card : Q.card = n) :
    {label : ℕ // label ∈ Q} ≃ Root n :=
  (rootNames Q).trans (Equiv.subtypeEquivRight (fun label => by rw [card]))

variable {d ell : ℕ} {parameters : Definition57Parameters}
  (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)

private abbrev raw := actualNextLayerRawCumulant parameters ell two hd positive tau fA cumulant
private abbrev factor := actualNextLayerFactor parameters ell two hd positive tau fA

private theorem ae_normalization_card (Q : Finset ℕ) (n : ℕ) (card : Q.card = n) :
    ∀ᵐ z : Definition514RootLabelConfiguration d (Finset.Icc 1 n) ∂volume,
      raw (ell := ell) two hd positive tau fA cumulant (Finset.Icc 1 n) z =
        raw (ell := ell) two hd positive tau fA cumulant Q (fun label => z (canonicalNames Q n card label)) := by
  subst n
  exact ae_actualNextLayerRawCumulant_root_normalization parameters ell two hd positive tau fA cumulant Q

private theorem ae_lower_carrier_natural (n : ℕ)
    (symmetric : ∀ permutation : Equiv.Perm (Root n),
      (fun z => raw (ell := ell) two hd positive tau fA cumulant (Finset.Icc 1 n) (fun label => z (permutation label))) =ᵐ[volume]
        raw (ell := ell) two hd positive tau fA cumulant (Finset.Icc 1 n))
    (Q R : Finset ℕ) (cardQ : Q.card = n) (cardR : R.card = n)
    (names : {label : ℕ // label ∈ Q} ≃ {label : ℕ // label ∈ R}) :
    ∀ᵐ z : Definition514RootLabelConfiguration d R ∂volume,
      raw (ell := ell) two hd positive tau fA cumulant Q (fun label => z (names label)) =
        raw (ell := ell) two hd positive tau fA cumulant R z := by
  let first := canonicalNames Q n cardQ
  let second := canonicalNames R n cardR
  let permutation : Equiv.Perm (Root n) := first.symm.trans (names.trans second)
  have shifted := (volume_measurePreserving_piCongrLeft (fun _ : Root n => PhasePoint d) permutation.symm).quasiMeasurePreserving.ae
    (ae_normalization_card (ell := ell) two hd positive tau fA cumulant Q n cardQ)
  have canonical : ∀ᵐ z : Root n → PhasePoint d ∂volume,
      raw (ell := ell) two hd positive tau fA cumulant Q (fun label => z (second (names label))) =
        raw (ell := ell) two hd positive tau fA cumulant R (fun label => z (second label)) := by
    filter_upwards [shifted, ae_normalization_card (ell := ell) two hd positive tau fA cumulant R n cardR,
      symmetric permutation] with z firstRead secondRead invariant
    have sourceRead : raw (ell := ell) two hd positive tau fA cumulant (Finset.Icc 1 n)
        (fun label => z (permutation label)) =
      raw (ell := ell) two hd positive tau fA cumulant Q (fun label => z (second (names label))) := by
      have chartRead : (MeasurableEquiv.piCongrLeft (fun _ : Root n => PhasePoint d)
          permutation.symm) z = (fun label => z (permutation label)) := by
        funext label
        change (Equiv.piCongrLeft (fun _ : Root n => PhasePoint d) permutation.symm) z label = _
        simp only [Equiv.piCongrLeft_apply_eq_cast, cast_eq, Equiv.symm_symm]
      change raw (ell := ell) two hd positive tau fA cumulant (Finset.Icc 1 n)
          ((MeasurableEquiv.piCongrLeft (fun _ : Root n => PhasePoint d) permutation.symm) z) =
        raw (ell := ell) two hd positive tau fA cumulant Q (fun label =>
          ((MeasurableEquiv.piCongrLeft (fun _ : Root n => PhasePoint d) permutation.symm) z)
            (canonicalNames Q n cardQ label)) at firstRead
      rw [chartRead] at firstRead
      refine firstRead.trans (congrArg (raw (ell := ell) two hd positive tau fA cumulant Q) ?_)
      funext label
      change z (second (names (first.symm (first label)))) = z (second (names label))
      rw [Equiv.symm_apply_apply]
    exact sourceRead.symm.trans (invariant.trans secondRead)
  have pulled := (volume_measurePreserving_piCongrLeft (fun _ : Root n => PhasePoint d) second).quasiMeasurePreserving.ae canonical
  filter_upwards [pulled] with z same
  change raw (ell := ell) two hd positive tau fA cumulant Q (fun label =>
      (Equiv.piCongrLeft (fun _ : Root n => PhasePoint d) second) z (second (names label))) =
    raw (ell := ell) two hd positive tau fA cumulant R (fun label =>
      (Equiv.piCongrLeft (fun _ : Root n => PhasePoint d) second) z (second label)) at same
  simpa only [Equiv.piCongrLeft_apply_apply] using same

private def productTerm {s : ℕ} (H : Subsets s) (z : Root s → PhasePoint d) : ℝ :=
  raw (ell := ell) two hd positive tau fA cumulant H.val (fun label => z ⟨label.val, H.property label.property⟩) *
    ∏ label : {label : ℕ // label ∈ Finset.Icc 1 s \ H.val},
      factor (ell := ell) two hd positive tau fA (z ⟨label.val, (Finset.mem_sdiff.mp label.property).1⟩)

private def fullSum (s : ℕ) (z : Root s → PhasePoint d) : ℝ :=
  ∑' H : Subsets s, productTerm (ell := ell) two hd positive tau fA cumulant H z

private def lowerSum (s : ℕ) (z : Root s → PhasePoint d) : ℝ :=
  ∑' H : Subsets s, if H = allRoots s then 0 else productTerm (ell := ell) two hd positive tau fA cumulant H z

private theorem complement_product_read {s : ℕ} (names : Equiv.Perm (Root s)) (H : Subsets s)
    (z : Root s → PhasePoint d) :
    (∏ label : {label : ℕ // label ∈ Finset.Icc 1 s \ H.val},
      factor (ell := ell) two hd positive tau fA (z (names ⟨label.val, (Finset.mem_sdiff.mp label.property).1⟩))) =
    ∏ label : {label : ℕ // label ∈ Finset.Icc 1 s \ (subsetNames names H).val},
      factor (ell := ell) two hd positive tau fA (z ⟨label.val, (Finset.mem_sdiff.mp label.property).1⟩) := by
  apply Fintype.prod_equiv (complementNames names H)
  intro label
  apply congrArg (factor (ell := ell) two hd positive tau fA)
  apply congrArg z
  apply Subtype.ext
  exact (rootPermutation_apply names ⟨label.val, (Finset.mem_sdiff.mp label.property).1⟩).symm

private theorem ae_proper_product_read {s : ℕ}
    (lower : ∀ n < s, ∀ permutation : Equiv.Perm (Root n),
      (fun z => raw (ell := ell) two hd positive tau fA cumulant (Finset.Icc 1 n) (fun label => z (permutation label))) =ᵐ[volume]
        raw (ell := ell) two hd positive tau fA cumulant (Finset.Icc 1 n))
    (names : Equiv.Perm (Root s)) (H : Subsets s) (proper : H ≠ allRoots s) :
    ∀ᵐ z : Root s → PhasePoint d ∂volume,
      productTerm (ell := ell) two hd positive tau fA cumulant H (fun label => z (names label)) =
        productTerm (ell := ell) two hd positive tau fA cumulant (subsetNames names H) z := by
  have strictSubset : H.val ⊂ Finset.Icc 1 s :=
    Finset.ssubset_iff_subset_ne.mpr ⟨H.property, fun same => proper (Subtype.ext same)⟩
  have smaller : H.val.card < s := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using Finset.card_lt_card strictSubset
  have sameCard : (subsetNames names H).val.card = H.val.card :=
    (Finset.card_eq_of_equiv (markedNames names H)).symm
  have natural := ae_lower_carrier_natural (ell := ell) two hd positive tau fA cumulant H.val.card (lower _ smaller)
    H.val (subsetNames names H).val rfl sameCard (markedNames names H)
  have pulled := (actualRootRestriction_quasiMeasurePreserving (d := d) (subsetNames names H).property).ae natural
  filter_upwards [pulled] with z same
  unfold productTerm
  apply congrArg₂ (· * ·)
  · refine Eq.trans ?_ same
    apply congrArg (raw (ell := ell) two hd positive tau fA cumulant H.val)
    funext label
    apply congrArg z
    apply Subtype.ext
    exact (rootPermutation_apply names ⟨label.val, H.property label.property⟩).symm
  · exact complement_product_read (ell := ell) two hd positive tau fA names H z

private theorem ae_lowerSum_symmetric {s : ℕ}
    (lower : ∀ n < s, ∀ permutation : Equiv.Perm (Root n),
      (fun z => raw (ell := ell) two hd positive tau fA cumulant (Finset.Icc 1 n) (fun label => z (permutation label))) =ᵐ[volume]
        raw (ell := ell) two hd positive tau fA cumulant (Finset.Icc 1 n))
    (names : Equiv.Perm (Root s)) :
    (fun z => lowerSum (ell := ell) two hd positive tau fA cumulant s (fun label => z (names label))) =ᵐ[volume]
      lowerSum (ell := ell) two hd positive tau fA cumulant s := by
  letI : Fintype (Subsets s) := Fintype.subtype (Finset.Icc 1 s).powerset (fun _ => Finset.mem_powerset)
  have each (H : Subsets s) : ∀ᵐ z : Root s → PhasePoint d ∂volume,
      (if H = allRoots s then 0 else productTerm (ell := ell) two hd positive tau fA cumulant H (fun label => z (names label))) =
        if subsetNames names H = allRoots s then 0 else productTerm (ell := ell) two hd positive tau fA cumulant (subsetNames names H) z := by
    by_cases full : H = allRoots s
    · exact Filter.Eventually.of_forall fun _ => by
        rw [ite_eq_left full, ite_eq_left ((subsetNames_all_iff names H).mpr full)]
    · have targetProper := fun same => full ((subsetNames_all_iff names H).mp same)
      filter_upwards [ae_proper_product_read (ell := ell) two hd positive tau fA cumulant lower names H full] with z same
      rw [ite_eq_right full, ite_eq_right targetProper]
      exact same
  filter_upwards [ae_all_iff.mpr each] with z terms
  calc
    _ = ∑' H : Subsets s, if subsetNames names H = allRoots s then 0 else
        productTerm (ell := ell) two hd positive tau fA cumulant (subsetNames names H) z := tsum_congr terms
    _ = _ := (subsetNames names).tsum_eq
      (fun H => if H = allRoots s then 0 else productTerm (ell := ell) two hd positive tau fA cumulant H z)

private theorem fullSum_eq_raw_add_lower (s : ℕ) (z : Root s → PhasePoint d) :
    fullSum (ell := ell) two hd positive tau fA cumulant s z =
      raw (ell := ell) two hd positive tau fA cumulant (Finset.Icc 1 s) z + lowerSum (ell := ell) two hd positive tau fA cumulant s z := by
  letI : Fintype (Subsets s) := Fintype.subtype (Finset.Icc 1 s).powerset (fun _ => Finset.mem_powerset)
  have allRead : productTerm (ell := ell) two hd positive tau fA cumulant (allRoots s) z =
      raw (ell := ell) two hd positive tau fA cumulant (Finset.Icc 1 s) z := by
    letI : IsEmpty {label : ℕ // label ∈ Finset.Icc 1 s \ (allRoots s).val} :=
      ⟨fun label => (Finset.mem_sdiff.mp label.property).2 (Finset.mem_sdiff.mp label.property).1⟩
    change raw (ell := ell) two hd positive tau fA cumulant (Finset.Icc 1 s) z *
      (∏ label : {label : ℕ // label ∈ Finset.Icc 1 s \ (allRoots s).val},
        factor (ell := ell) two hd positive tau fA (z ⟨label.val, (Finset.mem_sdiff.mp label.property).1⟩)) = _
    rw [Fintype.prod_empty, mul_one]
  exact ((hasSum_fintype (fun H : Subsets s => productTerm (ell := ell) two hd positive tau fA cumulant H z)).summable.tsum_eq_add_tsum_ite
    (allRoots s)).trans (congrArg (fun value => value + lowerSum (ell := ell) two hd positive tau fA cumulant s z) allRead)

private theorem ae_fullSum_symmetric
    (ellPositive : 1 ≤ ell)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (factorL1 : Integrable fA) (previousL1 : ∀ H, Integrable (cumulant.coherent.value H))
    (s : ℕ) (names : Equiv.Perm (Root s)) :
    (fun z => fullSum (ell := ell) two hd positive tau fA cumulant s (fun label => z (names label))) =ᵐ[volume]
      fullSum (ell := ell) two hd positive tau fA cumulant s := by
  let native := (paperParticleLabelEquivFin s).symm.trans (names.trans (paperParticleLabelEquivFin s))
  have expansion := ae_actualRegularClassMarkedProducts_sum_eq_nextLayer (ell := ell) (s := s)
    two hd positive tau fA cumulant f0 finite factorL1 previousL1
  have moved := (measurePreserving_relabelConfiguration (d := d) native).quasiMeasurePreserving.ae expansion
  have products := ae_actualRegularClassMarkedProducts_sum_symmetric (ell := ell) (s := s)
    two hd positive tau fA cumulant ellPositive f0 finite factorL1 previousL1 native
  have paper : ∀ᵐ head : Configuration d s ∂volume,
      fullSum (ell := ell) two hd positive tau fA cumulant s ((paperConfigurationMeasurableEquiv d s).symm
        (relabelConfiguration native head)) =
      fullSum (ell := ell) two hd positive tau fA cumulant s ((paperConfigurationMeasurableEquiv d s).symm head) := by
    filter_upwards [expansion, moved, products] with head same shifted invariant
    exact shifted.symm.trans (invariant.trans same)
  have pulled := (measurePreserving_paperConfigurationToConfiguration d s).quasiMeasurePreserving.ae paper
  filter_upwards [pulled] with z same
  have coordinates : (paperConfigurationMeasurableEquiv d s).symm
      (relabelConfiguration native (paperConfigurationToConfiguration z)) = (fun label => z (names label)) := by
    funext label
    rw [paperConfigurationMeasurableEquiv_symm_apply, relabelConfiguration_apply]
    change z ((paperParticleLabelEquivFin s).symm ((paperParticleLabelEquivFin s)
      (names ((paperParticleLabelEquivFin s).symm ((paperParticleLabelEquivFin s) label))))) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have baseRead : (paperConfigurationMeasurableEquiv d s).symm (paperConfigurationToConfiguration z) = z :=
    (paperConfigurationMeasurableEquiv d s).symm_apply_apply z
  change fullSum (ell := ell) two hd positive tau fA cumulant s
      ((paperConfigurationMeasurableEquiv d s).symm
        (relabelConfiguration native (paperConfigurationToConfiguration z))) =
    fullSum (ell := ell) two hd positive tau fA cumulant s
      ((paperConfigurationMeasurableEquiv d s).symm (paperConfigurationToConfiguration z)) at same
  simpa only [coordinates, baseRead] using same

/-- Strong induction on the number of roots gives AE permutation symmetry
of the original raw next cumulant on every canonical paper root carrier.
All proper-subset laws come from actual lower-order raw sums and genuine
root-coordinate restriction; no current raw law is assumed. -/
theorem ae_actualNextLayerRawCumulant_Icc_symmetric
    (ellPositive : 1 ≤ ell)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (factorL1 : Integrable fA) (previousL1 : ∀ H, Integrable (cumulant.coherent.value H))
    (s : ℕ) (names : Equiv.Perm {label : ℕ // label ∈ Finset.Icc 1 s}) :
    (fun z : Definition514RootLabelConfiguration d (Finset.Icc 1 s) =>
      actualNextLayerRawCumulant parameters ell two hd positive tau fA cumulant (Finset.Icc 1 s)
        (fun label => z (names label))) =ᵐ[volume]
      actualNextLayerRawCumulant parameters ell two hd positive tau fA cumulant (Finset.Icc 1 s) := by
  revert names
  induction s using Nat.strong_induction_on with
  | h s lower =>
    intro names
    have full := ae_fullSum_symmetric (ell := ell) two hd positive tau fA cumulant ellPositive f0 finite factorL1 previousL1 s names
    have proper := ae_lowerSum_symmetric (ell := ell) two hd positive tau fA cumulant lower names
    filter_upwards [full, proper] with z fullRead lowerRead
    have first := fullSum_eq_raw_add_lower (ell := ell) two hd positive tau fA cumulant s (fun label => z (names label))
    have second := fullSum_eq_raw_add_lower (ell := ell) two hd positive tau fA cumulant s z
    have compared := ((first.symm.trans fullRead).trans second).trans
      (congrArg (fun value => raw (ell := ell) two hd positive tau fA cumulant (Finset.Icc 1 s) z + value) lowerRead.symm)
    exact add_right_cancel compared

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
