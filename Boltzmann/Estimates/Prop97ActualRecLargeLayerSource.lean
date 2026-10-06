module

public import Boltzmann.Estimates.Prop1213ActualPrefixRank
public import Boltzmann.Estimates.Section6InitialGainProfile
public import Boltzmann.Molecule.Cutting.Proposition1211

/-!
# The actual large-recollision source of (12.15)

The complementary small-root target does not assume Reduction One's
recollision bound. In its complementary branch, the SAME original total
and the already selected constants produce a nonempty candidate set.
The published maximum-layer selection then runs once. Genuine original
forests and cluster caps pay that layer's literal cyclic-cluster count.

This is a source for the recLarge execution, not a cutting, Word, or gain
estimate. No physical datum, desired count, or successful run is an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem actual_layer_cyclic_credit (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) (Gamma : ℕ)
    (forest : M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (caps : ∀ cluster : M.data.ExactLayerCluster layer,
      M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster ≤ (Gamma : ℤ)) :
    layerSelectionLayerRecollisions M.data.layers M.wellFormed.bondOrientation layer ≤
      Gamma * ((Finset.univ : Finset (M.data.ExactLayerCluster layer)).filter fun cluster =>
        0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster).card := by
  let positive := (Finset.univ : Finset (M.data.ExactLayerCluster layer)).filter fun cluster =>
    0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster
  have castRank :
      (layerSelectionLayerRecollisions M.data.layers M.wellFormed.bondOrientation layer : ℤ) =
        ∑ cluster : M.data.ExactLayerCluster layer,
          M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster := by
    rw [layerSelectionLayerRecollisions,
      Int.toNat_of_nonneg (M.data.incidence.recollisionNumber_nonneg M.wellFormed.bondOrientation _)]
    exact q1213_physical_recollision_eq_cluster_sum M layer forest
  have indicator : (positive.card : ℤ) =
      ∑ cluster : M.data.ExactLayerCluster layer,
        if 0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster then
          (1 : ℤ) else 0 := Finset.natCast_card_filter _ _
  have bound :
      (layerSelectionLayerRecollisions M.data.layers M.wellFormed.bondOrientation layer : ℤ) ≤
        (Gamma : ℤ) * (positive.card : ℤ) := by
    rw [castRank, indicator, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro cluster _member
    by_cases live : 0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster
    · simpa only [ite_eq_left live, mul_one] using caps cluster
    · rw [ite_eq_right live, mul_zero]
      have nonnegative := M.data.exactLayerClusterRecollisionNumber_nonneg M.wellFormed layer cluster
      omega
  exact_mod_cast bound

private theorem actual_rec_large_candidate
    (source : InitialGainMolecule) (L Gamma : ℕ) (K : LayerSelectionConstants)
    (lowest : source.molecule.data.layers.bounds.ellLo = 1)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ L)
    (fiveThin : 10 * ((L * (Gamma + 2) : ℕ) : ℝ) ≤ K.cFive)
    (hierarchy : (3 * (Gamma : ℝ) + 14) * K.cFive ≤ K.cSix)
    (gainSmall : source.gain.ends.card < 8 * source.molecule.definition71Rho)
    (recLarge : ¬ (layerSelectionTotalRecollisions source.molecule.data.layers
      source.molecule.wellFormed.bondOrientation : ℝ) ≤
        K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ)) :
    ∃ layer : AtomLayer source.molecule.data.layers.bounds,
      K.cSix⁻¹ ^ layer.val * (K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ)) <
        (layerSelectionLayerRecollisions source.molecule.data.layers
          source.molecule.wellFormed.bondOrientation layer : ℝ) := by
  let M := source.molecule
  let threshold : ℝ := K.cTen⁻¹ * (M.definition71Rho : ℝ)
  have rhoPositive : 0 < M.definition71Rho := by
    dsimp only [M]
    omega
  have thresholdPositive : 0 < threshold :=
    mul_pos (inv_pos.mpr (lt_of_lt_of_le zero_lt_one K.one_le_cTen))
      (Nat.cast_pos.mpr rhoPositive)
  have layerCount : Fintype.card (AtomLayer M.data.layers.bounds) ≤ L := by
    have lowestM : M.data.layers.bounds.ellLo = 1 := lowest
    have highestM : M.data.layers.bounds.ellHi ≤ L := highest
    rw [LayerBounds.card_atomLayer, lowestM]
    have nonempty := M.data.layers.bounds.nonempty
    omega
  have sixLarge : 2 * (L : ℝ) ≤ K.cSix := by
    have gammaNonnegative : 0 ≤ (Gamma : ℝ) := Nat.cast_nonneg _
    have Lnonnegative : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
    have fiveNonnegative : 0 ≤ K.cFive := zero_le_one.trans K.one_le_cFive
    have tenL : 10 * (L : ℝ) ≤ K.cFive := by
      have expand : ((L * (Gamma + 2) : ℕ) : ℝ) = (L : ℝ) * ((Gamma : ℝ) + 2) := by
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
      rw [expand] at fiveThin
      nlinarith only [fiveThin, mul_nonneg Lnonnegative gammaNonnegative]
    have fourteenFive : 14 * K.cFive ≤ K.cSix := by
      nlinarith only [hierarchy, mul_nonneg gammaNonnegative fiveNonnegative]
    linarith only [tenL, fourteenFive]
  have halfRate : (L : ℝ) * K.cSix⁻¹ ≤ (1 / 2 : ℝ) := by
    have positiveSix : 0 < K.cSix := lt_of_lt_of_le zero_lt_one K.one_le_cSix
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    calc
      ((L : ℝ) * K.cSix⁻¹) * 2 = (2 * (L : ℝ)) * K.cSix⁻¹ := by ring
      _ ≤ K.cSix * K.cSix⁻¹ := mul_le_mul_of_nonneg_right sixLarge
        (inv_nonneg.mpr positiveSix.le)
      _ = 1 := mul_inv_cancel₀ positiveSix.ne'
  by_contra missing
  push Not at missing
  have layerBound (layer : AtomLayer M.data.layers.bounds) :
      (layerSelectionLayerRecollisions M.data.layers M.wellFormed.bondOrientation layer : ℝ) ≤
        K.cSix⁻¹ * threshold := by
    have positiveIndex : 1 ≤ layer.val := by
      have lower := (Finset.mem_Icc.mp layer.property).1
      exact (show M.data.layers.bounds.ellLo = 1 from lowest).symm.le.trans lower
    have power := layerSelection_inv_pow_le K.one_le_cSix positiveIndex
    have estimate := missing layer
    exact estimate.trans (by
      simpa only [pow_one] using mul_le_mul_of_nonneg_right power thresholdPositive.le)
  have totalBound :
      (layerSelectionTotalRecollisions M.data.layers M.wellFormed.bondOrientation : ℝ) ≤
        (L : ℝ) * (K.cSix⁻¹ * threshold) := by
    calc
      _ = ∑ layer : AtomLayer M.data.layers.bounds,
          (layerSelectionLayerRecollisions M.data.layers M.wellFormed.bondOrientation layer : ℝ) := by
        simp only [layerSelectionTotalRecollisions, Nat.cast_sum]
      _ ≤ ∑ _layer : AtomLayer M.data.layers.bounds, K.cSix⁻¹ * threshold :=
        Finset.sum_le_sum (fun layer _ => layerBound layer)
      _ = (Fintype.card (AtomLayer M.data.layers.bounds) : ℝ) * (K.cSix⁻¹ * threshold) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr layerCount)
        (mul_nonneg (inv_nonneg.mpr (zero_le_one.trans K.one_le_cSix)) thresholdPositive.le)
  have paid : (L : ℝ) * (K.cSix⁻¹ * threshold) ≤ threshold / 2 := by
    calc
      (L : ℝ) * (K.cSix⁻¹ * threshold) = ((L : ℝ) * K.cSix⁻¹) * threshold := by ring
      _ ≤ (1 / 2 : ℝ) * threshold := mul_le_mul_of_nonneg_right halfRate thresholdPositive.le
      _ = threshold / 2 := by ring
  have actualLarge : threshold <
      (layerSelectionTotalRecollisions M.data.layers M.wellFormed.bondOrientation : ℝ) :=
    lt_of_not_ge recLarge
  linarith only [totalBound, paid, actualLarge, thresholdPositive]

/-- The SAME original large-recollision branch provides the genuine (12.15)
maximum layer and its complete positive-rank cluster credit. The numeric
inputs are fields of the constants chosen before epsilon. -/
theorem q97_actual_recLarge_layer_source
    (source : InitialGainMolecule) (d L Gamma : ℕ) (K : LayerSelectionConstants)
    (lowest : source.molecule.data.layers.bounds.ellLo = 1)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ L)
    (forests : ∀ layer,
      source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
    (caps : ∀ layer, ∀ cluster : source.molecule.data.ExactLayerCluster layer,
      source.molecule.data.exactLayerClusterRecollisionNumber source.molecule.wellFormed layer cluster ≤
        (Gamma : ℤ))
    (fiveThin : 10 * ((L * (Gamma + 2) : ℕ) : ℝ) ≤ K.cFive)
    (hierarchy : (3 * (Gamma : ℝ) + 14) * K.cFive ≤ K.cSix)
    (gainSmall : source.gain.ends.card < 8 * source.molecule.definition71Rho)
    (recLarge : ¬ (layerSelectionTotalRecollisions source.molecule.data.layers
      source.molecule.wellFormed.bondOrientation : ℝ) ≤
        K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ)) :
    0 < source.molecule.definition71Rho ∧ 0 < L ∧ 1 ≤ Gamma ∧
    ∃ layer : AtomLayer source.molecule.data.layers.bounds,
      K.cSix⁻¹ ^ layer.val * (K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ)) <
        (layerSelectionLayerRecollisions source.molecule.data.layers
          source.molecule.wellFormed.bondOrientation layer : ℝ) ∧
      (∀ later : AtomLayer source.molecule.data.layers.bounds, layer.val < later.val →
        (layerSelectionLayerRecollisions source.molecule.data.layers
          source.molecule.wellFormed.bondOrientation later : ℝ) ≤
          K.cSix⁻¹ ^ later.val * (K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ)) ∧
        K.cSix⁻¹ ^ later.val * (K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ)) <
          K.cSix⁻¹ * (layerSelectionLayerRecollisions source.molecule.data.layers
            source.molecule.wellFormed.bondOrientation layer : ℝ)) ∧
      layerSelectionLayerRecollisions source.molecule.data.layers
          source.molecule.wellFormed.bondOrientation layer ≤
        Gamma * ((Finset.univ : Finset (source.molecule.data.ExactLayerCluster layer)).filter fun cluster =>
          0 < source.molecule.data.exactLayerClusterRecollisionNumber source.molecule.wellFormed layer cluster).card := by
  have rhoPositive : 0 < source.molecule.definition71Rho := by omega
  have Lpositive : 0 < L := by
    have nonempty := source.molecule.data.layers.bounds.nonempty
    omega
  obtain ⟨candidate, present⟩ := actual_rec_large_candidate source L Gamma K lowest highest
    fiveThin hierarchy gainSmall recLarge
  have candidatePositive : 0 < layerSelectionLayerRecollisions source.molecule.data.layers
      source.molecule.wellFormed.bondOrientation candidate := by
    have nonnegative : 0 ≤ K.cSix⁻¹ ^ candidate.val *
        (K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ)) :=
      mul_nonneg (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans K.one_le_cSix)) _)
        (mul_nonneg (inv_nonneg.mpr (zero_le_one.trans K.one_le_cTen)) (Nat.cast_nonneg _))
    exact Nat.cast_pos.mp (lt_of_le_of_lt nonnegative present)
  have candidateCredit := actual_layer_cyclic_credit source.molecule candidate Gamma
    (forests candidate) (caps candidate)
  have gammaPositive : 1 ≤ Gamma := by
    by_contra absent
    have zero : Gamma = 0 := by omega
    rw [zero, zero_mul] at candidateCredit
    omega
  let printed : P1211Constants :=
    { cTwo := K.cFive
      cFive := K.cFive
      cSix := K.cSix
      cTen := K.cTen
      cTwelve := K.cTwelve
      gamma := Gamma
      upsilon := upsilon d
      dConst := d
      one_le_cTwo := K.one_le_cFive
      one_le_cFive := K.one_le_cFive
      one_le_cSix := K.one_le_cSix
      one_le_cTen := K.one_le_cTen
      one_le_cTwelve := K.one_le_cTwelve
      one_le_gamma := gammaPositive
      upsilon_nonneg := (upsilon_pos d).le
      dConst_nonneg := Nat.cast_nonneg _ }
  obtain ⟨layer, lower, tail⟩ := p1211_exists_layerOne printed
    (layerSelectionLayerRecollisions source.molecule.data.layers source.molecule.wellFormed.bondOrientation)
    (source.molecule.definition71Rho : ℝ) (Nat.cast_nonneg _) ⟨candidate, present⟩
  exact ⟨rhoPositive, Lpositive, gammaPositive, layer, lower, tail,
    actual_layer_cyclic_credit source.molecule layer Gamma (forests layer) (caps layer)⟩

end
end Boltzmann.HardSphere
