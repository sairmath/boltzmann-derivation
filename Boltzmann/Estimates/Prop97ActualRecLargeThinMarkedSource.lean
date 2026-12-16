module

public import Boltzmann.Estimates.Prop97ActualRecLargeTailComponentBudget
public import Boltzmann.Estimates.Prop97ActualRecLargeCyclicSeeds
public import Boltzmann.Estimates.Prop97ActualHalfNoneCombinationConstants
public import Boltzmann.Estimates.Section6InitialGainProfile

/-!
# Genuine recLarge top payment and thin marked count selection

Use the already chosen common constants and the SAME actual upper-only
prefix. The original small root and maximum-layer lower bound pay the
top component count; the actual marked count at the bottom is then split
into the printed small/large alternatives. No target count, htop or
successful physical execution is an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.HardSphere.Proposition97Qualified
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem common_recLarge_capacity
    (L Gamma : ℕ) (K : LayerSelectionConstants) (cEight : ℝ)
    (eightTwo : 2 ≤ cEight)
    (fiveThin : 10 * ((L * (Gamma + 2) : ℕ) : ℝ) ≤ K.cFive)
    (sixGrowth : 10 * K.cFive ^ (L * (Gamma + 2) + 1) + 1 ≤ K.cSix)
    (sevenGrowth : 2 * K.cSix ^ (Gamma + 1) *
      K.cFive ^ (L * (Gamma + 2) + 1) ≤ K.cSeven)
    (scale : 4 * K.cSeven ^ L * K.cSix ^ (Gamma + 1) *
      K.cFive ^ (L * (Gamma + 2)) ≤ cEight)
    (tenPower : K.cTen = (cEight ^ 100) ^ 100)
    (twelvePower : K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100) :
    2 * (K.cTen * K.cSix ^ L) * K.cFive ^ (L * (Gamma + 2)) ≤ K.cTwelve ∧
      2 * ((2 * (Gamma : ℝ) + 4) * (L : ℝ)) *
        K.cFive ^ (L * (Gamma + 2)) ≤ K.cSix := by
  let A := L * (Gamma + 2)
  have fivePositive : 0 < K.cFive := zero_lt_one.trans_le K.one_le_cFive
  have sixPositive : 0 < K.cSix := zero_lt_one.trans_le K.one_le_cSix
  have sevenPositive : 0 < K.cSeven := zero_lt_one.trans_le K.one_le_cSeven
  have tenPositive : 0 < K.cTen := zero_lt_one.trans_le K.one_le_cTen
  have eightOne : 1 ≤ cEight := by linarith only [eightTwo]
  have fivePowerNonnegative : 0 ≤ K.cFive ^ A := pow_nonneg fivePositive.le _
  have sixPowerNonnegative : 0 ≤ K.cSix ^ L := pow_nonneg sixPositive.le _
  have sixGammaOne : 1 ≤ K.cSix ^ (Gamma + 1) := one_le_pow₀ K.one_le_cSix
  have fiveNextOne : 1 ≤ K.cFive ^ (A + 1) := one_le_pow₀ K.one_le_cFive
  have sixSeven : K.cSix ≤ K.cSeven := by
    have sixPower : K.cSix ≤ K.cSix ^ (Gamma + 1) :=
      le_self_pow₀ K.one_le_cSix (by omega)
    have product : K.cSix ^ (Gamma + 1) ≤
        K.cSix ^ (Gamma + 1) * K.cFive ^ (A + 1) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left fiveNextOne
        (pow_nonneg sixPositive.le (Gamma + 1))
    have doubled : K.cSix ^ (Gamma + 1) * K.cFive ^ (A + 1) ≤
        2 * K.cSix ^ (Gamma + 1) * K.cFive ^ (A + 1) := by
      have positive := mul_nonneg (pow_nonneg sixPositive.le (Gamma + 1))
        (pow_nonneg fivePositive.le (A + 1))
      nlinarith only [positive]
    exact sixPower.trans (product.trans (doubled.trans sevenGrowth))
  have powerSeven := pow_le_pow_left₀ sixPositive.le sixSeven L
  have smallScale : 2 * K.cSix ^ L * K.cFive ^ A ≤ cEight := by
    calc
      _ ≤ 4 * K.cSix ^ L * K.cFive ^ A := by
        nlinarith only [mul_nonneg sixPowerNonnegative fivePowerNonnegative]
      _ ≤ 4 * K.cSeven ^ L * K.cFive ^ A :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left powerSeven (by norm_num)) fivePowerNonnegative
      _ ≤ 4 * K.cSeven ^ L * K.cSix ^ (Gamma + 1) * K.cFive ^ A := by
        have enlarge := mul_le_mul_of_nonneg_left sixGammaOne
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (pow_nonneg sevenPositive.le L))
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_right enlarge fivePowerNonnegative
      _ ≤ _ := scale
  have eightTen : cEight ≤ K.cTen := by
    rw [tenPower]
    exact (le_self_pow₀ eightOne (by norm_num : (100 : ℕ) ≠ 0)).trans
      (le_self_pow₀ (one_le_pow₀ eightOne) (by norm_num : (100 : ℕ) ≠ 0))
  have squareTwelve : K.cTen ^ 2 ≤ K.cTwelve := by
    rw [twelvePower, ← tenPower]
    exact (pow_le_pow_right₀ K.one_le_cTen (by norm_num : 2 ≤ (100 : ℕ))).trans
      (le_self_pow₀ (one_le_pow₀ K.one_le_cTen) (by norm_num : (100 : ℕ) ≠ 0))
  have twelveCapacity : 2 * (K.cTen * K.cSix ^ L) * K.cFive ^ A ≤ K.cTwelve := by
    calc
      _ = K.cTen * (2 * K.cSix ^ L * K.cFive ^ A) := by ring
      _ ≤ K.cTen * cEight := mul_le_mul_of_nonneg_left smallScale tenPositive.le
      _ ≤ K.cTen * K.cTen := mul_le_mul_of_nonneg_left eightTen tenPositive.le
      _ = K.cTen ^ 2 := by ring
      _ ≤ _ := squareTwelve
  have exponentRate : 2 * ((2 * (Gamma : ℝ) + 4) * (L : ℝ)) ≤ 10 * K.cFive := by
    have castA : ((L * (Gamma + 2) : ℕ) : ℝ) = (L : ℝ) * ((Gamma : ℝ) + 2) := by
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    rw [castA] at fiveThin
    have fiveNonnegative := fivePositive.le
    nlinarith only [fiveThin, fiveNonnegative]
  have sixCapacity : 2 * ((2 * (Gamma : ℝ) + 4) * (L : ℝ)) * K.cFive ^ A ≤ K.cSix := by
    calc
      _ ≤ 10 * K.cFive * K.cFive ^ A :=
        mul_le_mul_of_nonneg_right exponentRate fivePowerNonnegative
      _ = 10 * K.cFive ^ (A + 1) := by rw [pow_succ]; ring
      _ ≤ K.cSix := by linarith only [sixGrowth]
  exact ⟨twelveCapacity, sixCapacity⟩

private theorem recLarge_scale_cancel (six ten r : ℝ) (n : ℕ)
    (sixPositive : 0 < six) (tenPositive : 0 < ten) :
    (ten * six ^ n) * (six⁻¹ ^ n * (ten⁻¹ * r)) = r := by
  calc
    _ = (ten * ten⁻¹) * (six ^ n * (six ^ n)⁻¹) * r := by rw [inv_pow]; ring
    _ = _ := by simp only [mul_inv_cancel₀ tenPositive.ne',
      mul_inv_cancel₀ (pow_pos sixPositive n).ne', one_mul]

/-- All rates are literal fields of the SAME already chosen common hierarchy.
The original small root and actual maximum-layer lower bound give the real
top payment, without supplying a target component count or htop. -/
theorem q97_actual_recLarge_common_top_payment
    (source : InitialGainMolecule) (L Gamma : ℕ) (K : LayerSelectionConstants)
    (cEight : ℝ) (constants : CombinationConstants)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ L)
    (eightTwo : 2 ≤ cEight)
    (fiveThin : 10 * ((L * (Gamma + 2) : ℕ) : ℝ) ≤ K.cFive)
    (sixGrowth : 10 * K.cFive ^ (L * (Gamma + 2) + 1) + 1 ≤ K.cSix)
    (sevenGrowth : 2 * K.cSix ^ (Gamma + 1) *
      K.cFive ^ (L * (Gamma + 2) + 1) ≤ K.cSeven)
    (scale : 4 * K.cSeven ^ L * K.cSix ^ (Gamma + 1) *
      K.cFive ^ (L * (Gamma + 2)) ≤ cEight)
    (tenPower : K.cTen = (cEight ^ 100) ^ 100)
    (twelvePower : K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100)
    (rootPayment : 9 * K.cTwelve ≤ constants.cTwelve)
    (gainSmall : source.gain.ends.card < 8 * source.molecule.definition71Rho)
    (rootSmall : (source.molecule.data.layers.rootLineNumber : ℝ) <
      constants.cTwelve⁻¹ * (source.definition71Rho : ℝ))
    (one : AtomLayer source.molecule.data.layers.bounds)
    (oneLower : K.cSix⁻¹ ^ one.val * (K.cTen⁻¹ *
        (source.molecule.definition71Rho : ℝ)) <
      (layerSelectionLayerRecollisions source.molecule.data.layers
        source.molecule.wellFormed.bondOrientation one : ℝ)) :
    (source.molecule.data.layers.rootLineNumber : ℝ) +
      (2 * (Gamma : ℝ) + 4) * ((L : ℝ) * (K.cSix⁻¹ *
        (layerSelectionLayerRecollisions source.molecule.data.layers
          source.molecule.wellFormed.bondOrientation one : ℝ))) <
      K.cFive⁻¹ ^ (L * (Gamma + 2)) *
        (layerSelectionLayerRecollisions source.molecule.data.layers
          source.molecule.wellFormed.bondOrientation one : ℝ) := by
  let A := L * (Gamma + 2)
  have fivePositive : 0 < K.cFive := zero_lt_one.trans_le K.one_le_cFive
  have sixPositive : 0 < K.cSix := zero_lt_one.trans_le K.one_le_cSix
  have tenPositive : 0 < K.cTen := zero_lt_one.trans_le K.one_le_cTen
  let H : ℝ := source.molecule.data.layers.rootLineNumber
  let r : ℝ := layerSelectionLayerRecollisions source.molecule.data.layers
    source.molecule.wellFormed.bondOrientation one
  let factor := K.cTen * K.cSix ^ L
  obtain ⟨twelveCapacity, sixCapacity⟩ := common_recLarge_capacity L Gamma K cEight eightTwo
    fiveThin sixGrowth sevenGrowth scale tenPower twelvePower
  have hNonnegative : 0 ≤ H := Nat.cast_nonneg _
  have rNonnegative : 0 ≤ r := Nat.cast_nonneg _
  have rhoNine : (source.definition71Rho : ℝ) <
      9 * (source.molecule.definition71Rho : ℝ) := by
    have natural : source.definition71Rho < 9 * source.molecule.definition71Rho := by
      rw [source.definition71Rho_eq]
      omega
    exact_mod_cast natural
  have rootFraction : H < (source.definition71Rho : ℝ) / constants.cTwelve := by
    simpa only [div_eq_mul_inv, mul_comm] using rootSmall
  have rootProduct := (lt_div_iff₀ constants.cTwelve_pos).mp rootFraction
  have rootSelected := mul_le_mul_of_nonneg_left rootPayment hNonnegative
  have rootBare : H * K.cTwelve < (source.molecule.definition71Rho : ℝ) := by
    nlinarith only [rootProduct, rootSelected, rhoNine]
  have lowerWeighted := mul_lt_mul_of_pos_left oneLower
    (mul_pos tenPositive (pow_pos sixPositive one.val))
  rw [recLarge_scale_cancel K.cSix K.cTen _ one.val sixPositive tenPositive] at lowerWeighted
  have oneLeL : one.val ≤ L := (AtomLayer.le_upper one).trans highest
  have onePower := pow_le_pow_right₀ K.one_le_cSix oneLeL
  have factorPaid := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left onePower tenPositive.le) rNonnegative
  have rhoToOne : (source.molecule.definition71Rho : ℝ) < factor * r :=
    lowerWeighted.trans_le factorPaid
  have capacityPaid := mul_le_mul_of_nonneg_left twelveCapacity hNonnegative
  have rootToOne := capacityPaid.trans_lt (rootBare.trans rhoToOne)
  have rootCredit : 2 * H * K.cFive ^ A < r := by
    apply (mul_lt_mul_iff_of_pos_right (mul_pos tenPositive (pow_pos sixPositive L))).mp
    dsimp only [factor] at rootToOne
    nlinarith only [rootToOne]
  let cost := (2 * (Gamma : ℝ) + 4) * ((L : ℝ) * (K.cSix⁻¹ * r))
  have tailPaid := mul_le_mul_of_nonneg_right sixCapacity rNonnegative
  have tailCancel : (cost * K.cFive ^ A) * K.cSix =
      (2 * (Gamma : ℝ) + 4) * (L : ℝ) * r * K.cFive ^ A := by
    calc
      _ = (K.cSix * K.cSix⁻¹) *
          ((2 * (Gamma : ℝ) + 4) * (L : ℝ) * r * K.cFive ^ A) := by dsimp only [cost]; ring
      _ = _ := by simp only [mul_inv_cancel₀ sixPositive.ne', one_mul]
  have tailCredit : 2 * cost * K.cFive ^ A ≤ r := by
    apply (mul_le_mul_iff_of_pos_right sixPositive).mp
    have doubled : (2 * cost * K.cFive ^ A) * K.cSix =
        2 * ((cost * K.cFive ^ A) * K.cSix) := by ring
    rw [doubled, tailCancel]
    nlinarith only [tailPaid]
  have paid : H + cost < r / K.cFive ^ A := by
    apply (lt_div_iff₀ (pow_pos fivePositive A)).mpr
    nlinarith only [rootCredit, tailCredit]
  have reciprocal : r / K.cFive ^ A = K.cFive⁻¹ ^ A * r := by
    rw [div_eq_mul_inv, inv_pow, mul_comm]
  rw [reciprocal] at paid
  exact paid

private theorem actual_top_thin_interval
    (N : LabeledMolecule) (R : N.data.layers.Refinement) (Gamma : ℕ)
    (empty : R.deleted = ∅) (cap : ∀ atom, R.index atom ≤ Gamma + 1)
    (lo : AtomLayer N.data.layers.bounds) :
    R.atomsThinIcc ⟨lo, 0⟩ ⟨N.data.layers.bounds.top, Gamma + 1⟩ =
      Finset.univ.filter (fun atom : N.data.incidence.Atom =>
        lo.val ≤ (N.data.layers.atomLayer atom).val) := by
  ext atom
  rw [R.mem_atomsThinIcc]
  constructor
  · intro member
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have lower := member.2.1
    change lo.val < (N.data.layers.atomLayer atom).val ∨
      (lo.val = (N.data.layers.atomLayer atom).val ∧ 0 ≤ R.index atom) at lower
    omega
  · intro member
    refine ⟨?_, ?_, ?_⟩
    · rw [empty]
      exact Finset.notMem_empty _
    · change lo.val < (N.data.layers.atomLayer atom).val ∨
        (lo.val = (N.data.layers.atomLayer atom).val ∧ 0 ≤ R.index atom)
      have lower := (Finset.mem_filter.mp member).2
      omega
    · change (N.data.layers.atomLayer atom).val < N.data.layers.bounds.top.val ∨
        ((N.data.layers.atomLayer atom).val = N.data.layers.bounds.top.val ∧
          R.index atom ≤ Gamma + 1)
      have upper : (N.data.layers.atomLayer atom).val ≤ N.data.layers.bounds.top.val :=
        AtomLayer.le_upper (N.data.layers.atomLayer atom)
      have index := cap atom
      omega

private theorem actual_thin_depth_le
    (bounds : LayerBounds) (L Gamma : ℕ)
    (lowest : bounds.ellLo = 1) (highest : bounds.ellHi ≤ L)
    (lo : AtomLayer bounds) :
    p1211ThinDepth bounds Gamma ⟨lo, 0⟩ ⟨bounds.top, Gamma + 1⟩ ≤ L * (Gamma + 2) := by
  have layerCount : Fintype.card (AtomLayer bounds) ≤ L := by
    rw [LayerBounds.card_atomLayer, lowest]
    have nonempty := bounds.nonempty
    omega
  have total : (layerSelectionAdmissibleThin bounds Gamma).card ≤ L * (Gamma + 2) := by
    unfold layerSelectionAdmissibleThin
    calc
      _ ≤ ∑ layer : AtomLayer bounds,
          ((Finset.range (Gamma + 2)).image (fun k => ThinLayer.mk layer k)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _layer : AtomLayer bounds, (Gamma + 2) := by
        apply Finset.sum_le_sum
        intro layer _
        exact (Finset.card_image_le (s := Finset.range (Gamma + 2))
          (f := fun k => (⟨layer, k⟩ : ThinLayer bounds))).trans (by rw [Finset.card_range])
      _ = Fintype.card (AtomLayer bounds) * (Gamma + 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Nat.cast_id]
      _ ≤ _ := Nat.mul_le_mul_right _ layerCount
  have botAdmissible : (⟨lo, 0⟩ : ThinLayer bounds) ∈
      layerSelectionAdmissibleThin bounds Gamma :=
    (layerSelection_mem_admissibleThin bounds Gamma _).mpr (by
      change 0 < Gamma + 2
      omega)
  have botCount : 1 ≤ layerSelectionThinCount bounds Gamma ⟨lo, 0⟩ := by
    apply Finset.one_le_card.mpr
    exact ⟨⟨lo, 0⟩, Finset.mem_filter.mpr ⟨botAdmissible, ThinLayer.le_refl _⟩⟩
  have topCount : layerSelectionThinCount bounds Gamma ⟨bounds.top, Gamma + 1⟩ ≤
      (layerSelectionAdmissibleThin bounds Gamma).card := Finset.card_filter_le _ _
  unfold p1211ThinDepth
  omega

/-- Index the SAME cyclic seeds by positive original exact clusters. Repeated
complete owners remain repeated seeds; the marked component counter below
counts components, rather than this index type's cardinality. -/
def q97ActualRecLargeCyclicSeedFamily (M N : LabeledMolecule)
    (trace : ODeletionPrefix M.data N.data) (one : AtomLayer M.data.layers.bounds) :
    {cluster : M.data.ExactLayerCluster one //
      0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed one cluster} →
        Finset N.data.incidence.Atom :=
  fun cluster => q97ActualRecLargeCyclicSeed M N trace one cluster.val

/-- The actual common hierarchy pays (12.17) on the SAME upper-only prefix.
The true marked component number then gives the small-bottom branch or the
printed maximal thin layer. No desired top/bottom count or distinct-owner
certificate is supplied, and no prefix/refinement is selected again. -/
theorem q97_actual_recLarge_thin_marked_count_source
    {parameters : MoleculeData.Definition320Parameters}
    (source : InitialGainMolecule) (N : LabeledMolecule)
    (trace : ODeletionPrefix source.molecule.data N.data)
    (one : AtomLayer source.molecule.data.layers.bounds)
    (d L : ℕ) (K : LayerSelectionConstants) (cEight : ℝ) (constants : CombinationConstants)
    (lowest : source.molecule.data.layers.bounds.ellLo = 1)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ L)
    (clauseB : ∀ layer, source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
    (forests : ∀ layer,
      source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
    (gammaPositive : 1 ≤ parameters.recollisionCap)
    (eightTwo : 2 ≤ cEight)
    (fiveThin : 10 * ((L * (parameters.recollisionCap + 2) : ℕ) : ℝ) ≤ K.cFive)
    (sixGrowth : 10 * K.cFive ^ (L * (parameters.recollisionCap + 2) + 1) + 1 ≤ K.cSix)
    (sevenGrowth : 2 * K.cSix ^ (parameters.recollisionCap + 1) *
      K.cFive ^ (L * (parameters.recollisionCap + 2) + 1) ≤ K.cSeven)
    (scale : 4 * K.cSeven ^ L * K.cSix ^ (parameters.recollisionCap + 1) *
      K.cFive ^ (L * (parameters.recollisionCap + 2)) ≤ cEight)
    (tenPower : K.cTen = (cEight ^ 100) ^ 100)
    (twelvePower : K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100)
    (rootPayment : 9 * K.cTwelve ≤ constants.cTwelve)
    (gainSmall : source.gain.ends.card < 8 * source.molecule.definition71Rho)
    (rootSmall : (source.molecule.data.layers.rootLineNumber : ℝ) <
      constants.cTwelve⁻¹ * (source.definition71Rho : ℝ))
    (oneLower : K.cSix⁻¹ ^ one.val * (K.cTen⁻¹ *
        (source.molecule.definition71Rho : ℝ)) <
      (layerSelectionLayerRecollisions source.molecule.data.layers
        source.molecule.wellFormed.bondOrientation one : ℝ))
    (tail : ∀ later : AtomLayer source.molecule.data.layers.bounds, one.val < later.val →
      (layerSelectionLayerRecollisions source.molecule.data.layers
        source.molecule.wellFormed.bondOrientation later : ℝ) ≤
        K.cSix⁻¹ * (layerSelectionLayerRecollisions source.molecule.data.layers
          source.molecule.wellFormed.bondOrientation one : ℝ))
    (indices : ∀ layer : AtomLayer N.data.layers.bounds,
      (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ)
    (actual : q97ActualRecLargeUpperThinSource source.molecule N trace one L
      parameters.recollisionCap K indices) :
    let R := actualGlobalThinRefinement N.data N.wellFormed indices
    let bot : ThinLayer N.data.layers.bounds := ⟨AtomLayer.cast trace.bounds_eq one, 0⟩
    let top : ThinLayer N.data.layers.bounds := ⟨N.data.layers.bounds.top, parameters.recollisionCap + 1⟩
    let X := q97ActualRecLargeCyclicSeedFamily source.molecule N trace one
    let Nz := fun thin => N.data.incidence.p1211ComponentNumber (R.atomsThinIcc bot thin) X
    let r : ℝ := layerSelectionLayerRecollisions source.molecule.data.layers
      source.molecule.wellFormed.bondOrientation one
    (∀ cluster, X cluster ⊆ N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq one) ∧
      N.data.incidence.IsCyclic N.wellFormed.bondOrientation (X cluster)) ∧
    ((Nz bot : ℝ) < K.cFive⁻¹ * r ∨
      ∃ thin : ThinLayer N.data.layers.bounds,
        thin.index < parameters.recollisionCap + 2 ∧ bot.Le thin ∧ thin.Lt top ∧
        K.cFive⁻¹ ^ p1211ThinDepth N.data.layers.bounds parameters.recollisionCap bot thin * r ≤
          (Nz thin : ℝ) ∧
        ∀ later : ThinLayer N.data.layers.bounds, later.index < parameters.recollisionCap + 2 →
          thin.Lt later → later.Le top →
            (Nz later : ℝ) < K.cFive⁻¹ ^
              p1211ThinDepth N.data.layers.bounds parameters.recollisionCap bot later * r ∧
            K.cFive⁻¹ ^ p1211ThinDepth N.data.layers.bounds parameters.recollisionCap bot later * r ≤
              K.cFive⁻¹ * (Nz thin : ℝ)) := by
  intro R bot top X Nz r
  have seeds : ∀ cluster, X cluster ⊆
      N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq one) ∧
      N.data.incidence.IsCyclic N.wellFormed.bondOrientation (X cluster) := by
    intro cluster
    exact q97_actual_recLarge_cyclic_seed_source source.molecule N trace one
      (forests one) cluster.val cluster.property
  refine ⟨seeds, ?_⟩
  have sameInterval := actual_top_thin_interval N R parameters.recollisionCap
    actual.empty actual.cap (AtomLayer.cast trace.bounds_eq one)
  have topComponents := q97_actual_recLarge_top_interval_component_budget_real
    (parameters := parameters) source.molecule N clauseB forests trace one L K highest lowest
    tail indices actual
  have topPayment := q97_actual_recLarge_common_top_payment source L parameters.recollisionCap
    K cEight constants highest eightTwo fiveThin sixGrowth sevenGrowth scale tenPower twelvePower
    rootPayment gainSmall rootSmall one oneLower
  have countTop : (Nz top : ℝ) < K.cFive⁻¹ ^ (L * (parameters.recollisionCap + 2)) * r := by
    have count : Nz top ≤ N.data.incidence.bondComponentNumber (R.atomsThinIcc bot top) :=
      N.data.incidence.p1211_componentNumber_le_comp _ X
    rw [sameInterval] at count
    have target : (Nz top : ℝ) ≤ (source.molecule.data.layers.rootLineNumber : ℝ) +
        (2 * (parameters.recollisionCap : ℝ) + 4) * ((L : ℝ) * (K.cSix⁻¹ * r)) :=
      (Nat.cast_le.mpr count).trans (by
        simpa only [AtomLayer.val_cast] using topComponents)
    exact target.trans_lt topPayment
  have lowestN : N.data.layers.bounds.ellLo = 1 := by rw [← trace.bounds_eq]; exact lowest
  have highestN : N.data.layers.bounds.ellHi ≤ L := by rw [← trace.bounds_eq]; exact highest
  have depth := actual_thin_depth_le N.data.layers.bounds L parameters.recollisionCap
    lowestN highestN (AtomLayer.cast trace.bounds_eq one)
  have rNonnegative : 0 ≤ r := Nat.cast_nonneg _
  have depthRate := mul_le_mul_of_nonneg_right
    (layerSelection_inv_pow_le K.one_le_cFive depth) rNonnegative
  have topSmall : (Nz top : ℝ) <
      K.cFive⁻¹ ^ p1211ThinDepth N.data.layers.bounds parameters.recollisionCap bot top * r :=
    countTop.trans_le depthRate
  by_cases small : (Nz bot : ℝ) < K.cFive⁻¹ * r
  · exact Or.inl small
  · let printed : P1211Constants :=
      { cTwo := K.cFive, cFive := K.cFive, cSix := K.cSix, cTen := K.cTen,
        cTwelve := K.cTwelve, gamma := parameters.recollisionCap, upsilon := upsilon d, dConst := d,
        one_le_cTwo := K.one_le_cFive, one_le_cFive := K.one_le_cFive,
        one_le_cSix := K.one_le_cSix, one_le_cTen := K.one_le_cTen,
        one_le_cTwelve := K.one_le_cTwelve, one_le_gamma := gammaPositive,
        upsilon_nonneg := (upsilon_pos d).le, dConst_nonneg := Nat.cast_nonneg _ }
    have bottomToTop : bot.Le top := by
      dsimp only [bot, top, ThinLayer.Le]
      have upper : (AtomLayer.cast trace.bounds_eq one).val ≤
          N.data.layers.bounds.top.val :=
        AtomLayer.le_upper (AtomLayer.cast trace.bounds_eq one)
      simp only [AtomLayer.val_cast] at upper ⊢
      omega
    exact Or.inr (p1211_exists_thinZeta printed parameters.recollisionCap bot top Nz r
      rNonnegative (by change 0 < parameters.recollisionCap + 2; omega) bottomToTop
      (le_of_not_gt small) topSmall)

end
end Boltzmann.HardSphere
