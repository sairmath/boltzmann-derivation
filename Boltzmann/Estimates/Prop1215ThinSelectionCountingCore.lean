module

public import Boltzmann.Estimates.Prop1213HalfSomeOriginalBoundary
public import Boltzmann.Molecule.Cutting.Prop1215Counting

/-!
# The selected-line combinatorial proof with only its actual thin hypotheses

Factor the original S1/S2/S3 proof from (12.24)-(12.25). These two records
contain only the physical predecessor, actual thin indices and the displayed
avoidance/connected-line inequalities used by that proof. No (12.23)
positive-only rho field or erroneous bottom-layer stopping rule is assumed.
The unchanged combinatorial proofs are replayed with these smaller inputs.
The actual half-selector adapter is supplied separately.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

variable {M : RawIncidence}

structure q1215ThinUpper (data : LayerData M)
    (hbond : M.BondOrientationWellFormed) (Rf : data.Refinement) (gamma : ℕ)
    (K : LayerSelectionConstants) where

  layerBelow : AtomLayer data.bounds

  layerOne : AtomLayer data.bounds

  layerBelow_succ : layerBelow.1 + 1 = layerOne.1

  thinIndex : ℕ

  thinIndex_le : thinIndex ≤ gamma + 1

  u_ge : K.cSix⁻¹ ^ thinIndex *
      (layerSelectionCrossingCount data layerBelow : ℝ) ≤
    (layerSelectionUShift data Rf layerBelow layerOne thinIndex : ℝ)

  u_lt :
    (layerSelectionUShift data Rf layerBelow layerOne (thinIndex + 1) : ℝ) <
      K.cSix⁻¹ ^ (thinIndex + 1) *
        (layerSelectionCrossingCount data layerBelow : ℝ)

namespace q1215ThinUpper

variable {data : LayerData M} {hbond : M.BondOrientationWellFormed}
variable {Rf : data.Refinement} {gamma : ℕ} {K : LayerSelectionConstants}

def zetaU (sel : q1215ThinUpper data hbond Rf gamma K) :
    ThinLayer data.bounds :=
  ThinLayer.mk sel.layerOne sel.thinIndex

def rhoPrime (sel : q1215ThinUpper data hbond Rf gamma K) : ℕ :=
  layerSelectionCrossingCount data sel.layerBelow

def lineSet (sel : q1215ThinUpper data hbond Rf gamma K) : Finset M.Line :=
  definition1212LineSet data Rf sel.layerBelow sel.layerOne sel.thinIndex

def rhoSecond (sel : q1215ThinUpper data hbond Rf gamma K) : ℕ :=
  sel.lineSet.card

def zetaZero (sel : q1215ThinUpper data hbond Rf gamma K) :
    ThinLayer data.bounds :=
  layerSelectionZetaZero gamma sel.layerBelow sel.zetaU

noncomputable def vStar (sel : q1215ThinUpper data hbond Rf gamma K)
    (zeta : ThinLayer data.bounds) : ℕ :=
  definition1212VStar Rf hbond sel.lineSet
    (data.linesCrossingAt sel.layerBelow) zeta sel.zetaZero

theorem rhoSecond_le_rhoPrime
    (sel : q1215ThinUpper data hbond Rf gamma K) :
    sel.rhoSecond ≤ sel.rhoPrime :=
  definition1212_card_lineSet_le data Rf sel.layerBelow sel.layerOne
    sel.thinIndex

theorem vStar_le_rhoSecond (sel : q1215ThinUpper data hbond Rf gamma K)
    (zeta : ThinLayer data.bounds) : sel.vStar zeta ≤ sel.rhoSecond :=
  definition1212VStar_le Rf hbond sel.lineSet _ zeta sel.zetaZero

theorem zetaZero_lt (sel : q1215ThinUpper data hbond Rf gamma K) :
    sel.zetaZero.Lt sel.zetaU :=
  layerSelectionZetaZero_lt gamma sel.layerBelow_succ

end q1215ThinUpper

structure q1215ThinChoice (data : LayerData M)
    (hbond : M.BondOrientationWellFormed) (Rf : data.Refinement) (gamma : ℕ)
    (K : LayerSelectionConstants) where

  upper : q1215ThinUpper data hbond Rf gamma K

  zetaD : Option (ThinLayer data.bounds)

  zetaD_index_lt : ∀ z : ThinLayer data.bounds, zetaD = some z →
    z.index < gamma + 2

  zetaD_le : ∀ z : ThinLayer data.bounds, zetaD = some z →
    z.Le upper.zetaZero

  v_ge : ∀ z : ThinLayer data.bounds, zetaD = some z →
    K.cFive⁻¹ ^ layerSelectionThinCount data.bounds gamma z *
        (upper.rhoSecond : ℝ) ≤ (upper.vStar z : ℝ)

  v_lt : ∀ z : ThinLayer data.bounds, zetaD = some z →
    ∀ xi : ThinLayer data.bounds, xi.index < gamma + 2 → z.Lt xi →
      xi.Le upper.zetaZero →
        (upper.vStar xi : ℝ) <
          K.cFive⁻¹ ^ layerSelectionThinCount data.bounds gamma xi *
            (upper.rhoSecond : ℝ)

namespace q1215ThinChoice

variable {data : LayerData M} {hbond : M.BondOrientationWellFormed}
variable {Rf : data.Refinement} {gamma : ℕ} {K : LayerSelectionConstants}

noncomputable def rhoThird (sel : q1215ThinChoice data hbond Rf gamma K) :
    ℕ :=
  match sel.zetaD with
  | none => sel.upper.rhoSecond
  | some z => sel.upper.vStar z

theorem rhoThird_le_rhoSecond (sel : q1215ThinChoice data hbond Rf gamma K) :
    sel.rhoThird ≤ sel.upper.rhoSecond := by
  unfold rhoThird
  cases hzeta : sel.zetaD with
  | none => exact Nat.le_refl _
  | some z => exact sel.upper.vStar_le_rhoSecond z

end q1215ThinChoice

theorem q1215_thin_u_chain {data : LayerData M}
    {hbond : M.BondOrientationWellFormed} {Rf : data.Refinement} {gamma : ℕ}
    {K : LayerSelectionConstants}
    (sel : q1215ThinUpper data hbond Rf gamma K) :
    K.cSix⁻¹ ^ (sel.thinIndex + 1) * (sel.rhoPrime : ℝ) ≤
      K.cSix⁻¹ *
        (layerSelectionUShift data Rf sel.layerBelow sel.layerOne
          sel.thinIndex : ℝ) := by
  have hnonneg : (0 : ℝ) ≤ K.cSix⁻¹ :=
    LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cSix
  calc K.cSix⁻¹ ^ (sel.thinIndex + 1) * (sel.rhoPrime : ℝ)
      = K.cSix⁻¹ * (K.cSix⁻¹ ^ sel.thinIndex * (sel.rhoPrime : ℝ)) := by
        rw [pow_succ', mul_assoc]
    _ ≤ K.cSix⁻¹ *
          (layerSelectionUShift data Rf sel.layerBelow sel.layerOne
            sel.thinIndex : ℝ) :=
        mul_le_mul_of_nonneg_left sel.u_ge hnonneg

theorem q1215_thin_v_chain {data : LayerData M}
    {hbond : M.BondOrientationWellFormed} {Rf : data.Refinement} {gamma : ℕ}
    {K : LayerSelectionConstants} (sel : q1215ThinChoice data hbond Rf gamma K)
    (z : ThinLayer data.bounds) (hz : sel.zetaD = some z)
    (xi : ThinLayer data.bounds) (hxi : xi.index < gamma + 2)
    (hlt : z.Lt xi) :
    K.cFive⁻¹ ^ layerSelectionThinCount data.bounds gamma xi *
        (sel.upper.rhoSecond : ℝ) ≤
      K.cFive⁻¹ * (sel.upper.vStar z : ℝ) := by
  have hnonneg : (0 : ℝ) ≤ K.cFive⁻¹ :=
    LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cFive
  have hcount := layerSelectionThinCount_lt data.bounds gamma hlt hxi
  have hstep : K.cFive⁻¹ ^ layerSelectionThinCount data.bounds gamma xi ≤
      K.cFive⁻¹ ^ (layerSelectionThinCount data.bounds gamma z + 1) :=
    layerSelection_inv_pow_le K.one_le_cFive (by omega)
  calc K.cFive⁻¹ ^ layerSelectionThinCount data.bounds gamma xi *
        (sel.upper.rhoSecond : ℝ)
      ≤ K.cFive⁻¹ ^ (layerSelectionThinCount data.bounds gamma z + 1) *
          (sel.upper.rhoSecond : ℝ) :=
        mul_le_mul_of_nonneg_right hstep (Nat.cast_nonneg _)
    _ = K.cFive⁻¹ * (K.cFive⁻¹ ^ layerSelectionThinCount data.bounds gamma z *
          (sel.upper.rhoSecond : ℝ)) := by
        rw [pow_succ', mul_assoc]
    _ ≤ K.cFive⁻¹ * (sel.upper.vStar z : ℝ) :=
        mul_le_mul_of_nonneg_left (sel.v_ge z hz) hnonneg

variable {data : LayerData M} {hbond : M.BondOrientationWellFormed}
variable {Rf : data.Refinement} {gamma : ℕ} {K : LayerSelectionConstants}

def q1215CoreS1 (sel : q1215ThinUpper data hbond Rf gamma K) :
    Finset M.Line :=
  layerSelectionAvoiding data Rf sel.layerBelow sel.layerOne
    (sel.thinIndex + 1)

theorem q1215Corecard_S1 (sel : q1215ThinUpper data hbond Rf gamma K) :
    (q1215CoreS1 sel).card =
      layerSelectionUShift data Rf sel.layerBelow sel.layerOne
        (sel.thinIndex + 1) :=
  rfl

theorem q1215Corenot_mem_S1_of_mem_lineSet
    {sel : q1215ThinUpper data hbond Rf gamma K} {p : M.Line}
    (hp : p ∈ sel.lineSet) : p ∉ q1215CoreS1 sel := by
  intro hmem
  have hfilter : p ∈ (layerSelectionAvoiding data Rf sel.layerBelow
      sel.layerOne sel.thinIndex).filter fun q =>
        M.LineIntersectsAtomSet
          (Rf.atomsAtThin (ThinLayer.mk sel.layerOne sel.thinIndex)) q := hp
  have hmeets := (Finset.mem_filter.mp hfilter).2
  have havoid : p ∈ (data.linesCrossingAt sel.layerBelow).filter fun q =>
      ∀ k < sel.thinIndex + 1, ¬ M.LineIntersectsAtomSet
        (Rf.atomsAtThin (ThinLayer.mk sel.layerOne k)) q := hmem
  exact (Finset.mem_filter.mp havoid).2 sel.thinIndex
    (Nat.lt_succ_self _) hmeets

theorem q1215Coredisjoint_S1_lineSet
    (sel : q1215ThinUpper data hbond Rf gamma K) :
    Disjoint (q1215CoreS1 sel) sel.lineSet :=
  Finset.disjoint_right.mpr fun _ hp => q1215Corenot_mem_S1_of_mem_lineSet hp

theorem q1215Corecard_S1_lt_cSix
    (sel : q1215ThinUpper data hbond Rf gamma K) :
    ((q1215CoreS1 sel).card : ℝ) < K.cSix⁻¹ * (sel.rhoPrime : ℝ) := by
  have hpow : K.cSix⁻¹ ^ (sel.thinIndex + 1) ≤ K.cSix⁻¹ := by
    have h := layerSelection_inv_pow_le K.one_le_cSix (m := 1)
      (n := sel.thinIndex + 1) (by omega)
    rwa [pow_one] at h
  have hrho : (sel.rhoPrime : ℝ) =
      (layerSelectionCrossingCount data sel.layerBelow : ℝ) := rfl
  calc ((q1215CoreS1 sel).card : ℝ)
      = (layerSelectionUShift data Rf sel.layerBelow sel.layerOne
          (sel.thinIndex + 1) : ℝ) := by rw [q1215Corecard_S1]
    _ < K.cSix⁻¹ ^ (sel.thinIndex + 1) *
          (layerSelectionCrossingCount data sel.layerBelow : ℝ) := sel.u_lt
    _ ≤ K.cSix⁻¹ * (layerSelectionCrossingCount data sel.layerBelow : ℝ) :=
        mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)
    _ = K.cSix⁻¹ * (sel.rhoPrime : ℝ) := by rw [hrho]

theorem q1215CorerhoThird_eq (sel : q1215ThinChoice data hbond Rf gamma K)
    {zetaD : ThinLayer data.bounds} (hzD : sel.zetaD = some zetaD) :
    sel.rhoThird = sel.upper.vStar zetaD := by
  unfold q1215ThinChoice.rhoThird
  rw [hzD]

theorem q1215Coreten_cFive_mul_card_S1_lt
    (sel : q1215ThinChoice data hbond Rf gamma K)
    (hK : C1215Constants data.bounds gamma K)
    {zetaD : ThinLayer data.bounds} (hzD : sel.zetaD = some zetaD) :
    10 * K.cFive * ((q1215CoreS1 sel.upper).card : ℝ) < (sel.rhoThird : ℝ) := by
  classical
  set n := layerSelectionThinCount data.bounds gamma zetaD with hn
  set a := ((q1215CoreS1 sel.upper).card : ℝ) with ha
  set b := (sel.upper.rhoSecond : ℝ) with hb
  set t := (sel.rhoThird : ℝ) with ht
  have hanonneg : (0 : ℝ) ≤ a := by rw [ha]; exact Nat.cast_nonneg _
  have hcFivePos : (0 : ℝ) < K.cFive :=
    lt_of_lt_of_le zero_lt_one K.one_le_cFive
  have hcSixPos : (0 : ℝ) < K.cSix :=
    lt_of_lt_of_le zero_lt_one K.one_le_cSix
  have hpowPos : (0 : ℝ) < K.cFive ^ n := pow_pos hcFivePos n
  have hsum : b + a =
      (layerSelectionUShift data Rf sel.upper.layerBelow sel.upper.layerOne
        sel.upper.thinIndex : ℝ) := by
    rw [ha, hb]
    have hnat := definition1212_card_lineSet_add data Rf sel.upper.layerBelow
      sel.upper.layerOne sel.upper.thinIndex
    exact_mod_cast congrArg (fun m : ℕ => (m : ℝ)) hnat
  have hstep : a < K.cSix⁻¹ * (b + a) := by
    rw [hsum]
    exact lt_of_lt_of_le sel.upper.u_lt (q1215_thin_u_chain sel.upper)
  have hmul : K.cSix * a < b + a := by
    have h := mul_lt_mul_of_pos_left hstep hcSixPos
    rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hcSixPos), one_mul] at h
  have hpowle : K.cFive ^ (n + 1) ≤
      K.cFive ^ ((layerSelectionAdmissibleThin data.bounds gamma).card + 1) :=
    pow_le_pow_right₀ K.one_le_cFive
      (Nat.succ_le_succ (c1215thinCount_le data.bounds gamma zetaD))
  have hconst : 10 * K.cFive ^ (n + 1) + 1 ≤ K.cSix := by
    refine le_trans ?_ hK.cSix_ge_cFive_pow
    exact add_le_add
      (mul_le_mul_of_nonneg_left hpowle (by norm_num : (0 : ℝ) ≤ 10)) le_rfl
  have hbig : a * (10 * K.cFive ^ (n + 1)) < b := by
    have hle : a * (10 * K.cFive ^ (n + 1) + 1) ≤ K.cSix * a := by
      rw [mul_comm K.cSix a]
      exact mul_le_mul_of_nonneg_left hconst hanonneg
    have hlt : a * (10 * K.cFive ^ (n + 1)) + a < b + a := by
      have hexpand : a * (10 * K.cFive ^ (n + 1) + 1) =
          a * (10 * K.cFive ^ (n + 1)) + a := by
        rw [mul_add, mul_one]
      rw [← hexpand]
      exact lt_of_le_of_lt hle hmul
    exact (add_lt_add_iff_right a).mp hlt
  have hvge := sel.v_ge zetaD hzD
  have hrho : b ≤ K.cFive ^ n * t := by
    have h := mul_le_mul_of_nonneg_left hvge (le_of_lt hpowPos)
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (ne_of_gt hcFivePos),
      one_pow, one_mul] at h
    rw [ht, q1215CorerhoThird_eq sel hzD]
    exact h
  have hfinal : K.cFive ^ n * (10 * K.cFive * a) < K.cFive ^ n * t := by
    have hkey : K.cFive ^ n * (10 * K.cFive * a) =
        a * (10 * K.cFive ^ (n + 1)) := by
      rw [pow_succ]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    rw [hkey]
    exact lt_of_lt_of_le hbig hrho
  exact lt_of_mul_lt_mul_left hfinal (le_of_lt hpowPos)

theorem q1215Corecard_S1_lt_rhoThird
    (sel : q1215ThinChoice data hbond Rf gamma K)
    (hK : C1215Constants data.bounds gamma K)
    {zetaD : ThinLayer data.bounds} (hzD : sel.zetaD = some zetaD) :
    ((q1215CoreS1 sel.upper).card : ℝ) <
      (10 * K.cFive)⁻¹ * (sel.rhoThird : ℝ) := by
  have hcFivePos : (0 : ℝ) < K.cFive :=
    lt_of_lt_of_le zero_lt_one K.one_le_cFive
  have hpos : (0 : ℝ) < 10 * K.cFive := by positivity
  have hcore := q1215Coreten_cFive_mul_card_S1_lt sel hK hzD
  have h := mul_lt_mul_of_pos_left hcore (inv_pos.mpr hpos)
  rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), one_mul] at h

theorem q1215Corecard_S1_le_tenth
    (sel : q1215ThinChoice data hbond Rf gamma K)
    (hK : C1215Constants data.bounds gamma K)
    {zetaD : ThinLayer data.bounds} (hzD : sel.zetaD = some zetaD) :
    ((q1215CoreS1 sel.upper).card : ℝ) ≤ (1 / 10 : ℝ) * (sel.rhoThird : ℝ) := by
  have hcore := q1215Coreten_cFive_mul_card_S1_lt sel hK hzD
  have hanonneg : (0 : ℝ) ≤ ((q1215CoreS1 sel.upper).card : ℝ) :=
    Nat.cast_nonneg _
  have hten : 10 * ((q1215CoreS1 sel.upper).card : ℝ) ≤
      10 * K.cFive * ((q1215CoreS1 sel.upper).card : ℝ) := by
    refine mul_le_mul_of_nonneg_right ?_ hanonneg
    calc (10 : ℝ) = 10 * 1 := by norm_num
      _ ≤ 10 * K.cFive :=
        mul_le_mul_of_nonneg_left K.one_le_cFive (by norm_num)
  have hlt : 10 * ((q1215CoreS1 sel.upper).card : ℝ) < (sel.rhoThird : ℝ) :=
    lt_of_le_of_lt hten hcore
  have h := mul_le_mul_of_nonneg_left (le_of_lt hlt)
    (by norm_num : (0 : ℝ) ≤ 1 / 10)
  rwa [← mul_assoc, show (1 / 10 : ℝ) * 10 = 1 by norm_num, one_mul] at h

noncomputable def q1215CoreConnectedSet
    (sel : q1215ThinUpper data hbond Rf gamma K)
    (zeta : ThinLayer data.bounds) : Finset M.Line := by
  classical
  exact sel.lineSet.filter fun p =>
    M.LineConnectedToCycleWithin hbond
        (Rf.atomsThinIcc zeta sel.zetaZero) p ∨
      ∃ q ∈ data.linesCrossingAt sel.layerBelow, q ≠ p ∧
        M.LinesConnectedVia (Rf.atomsThinIcc zeta sel.zetaZero) p q

theorem q1215Coremem_connectedSet
    (sel : q1215ThinUpper data hbond Rf gamma K)
    (zeta : ThinLayer data.bounds) (p : M.Line) :
    p ∈ q1215CoreConnectedSet sel zeta ↔
      p ∈ sel.lineSet ∧
        (M.LineConnectedToCycleWithin hbond
            (Rf.atomsThinIcc zeta sel.zetaZero) p ∨
          ∃ q ∈ data.linesCrossingAt sel.layerBelow, q ≠ p ∧
            M.LinesConnectedVia (Rf.atomsThinIcc zeta sel.zetaZero) p q) := by
  classical
  unfold q1215CoreConnectedSet
  exact Finset.mem_filter

theorem q1215CoreconnectedSet_subset
    (sel : q1215ThinUpper data hbond Rf gamma K)
    (zeta : ThinLayer data.bounds) :
    q1215CoreConnectedSet sel zeta ⊆ sel.lineSet := by
  intro p hp
  exact ((q1215Coremem_connectedSet sel zeta p).mp hp).1

theorem q1215Corecard_connectedSet
    (sel : q1215ThinUpper data hbond Rf gamma K)
    (zeta : ThinLayer data.bounds) :
    (q1215CoreConnectedSet sel zeta).card = sel.vStar zeta := by
  classical
  unfold q1215CoreConnectedSet q1215ThinUpper.vStar definition1212VStar
  refine congrArg Finset.card ?_
  ext p
  simp only [Finset.mem_filter]

noncomputable def q1215CoreS2 (sel : q1215ThinUpper data hbond Rf gamma K)
    (zetaD : ThinLayer data.bounds) : Finset M.Line := by
  classical
  exact (q1215CoreConnectedSet sel zetaD).filter fun p =>
    ∀ xi ∈ c1215AboveSet data.bounds gamma zetaD sel.zetaZero,
      p ∉ q1215CoreConnectedSet sel xi

theorem q1215Coremem_S2 (sel : q1215ThinUpper data hbond Rf gamma K)
    (zetaD : ThinLayer data.bounds) (p : M.Line) :
    p ∈ q1215CoreS2 sel zetaD ↔
      p ∈ q1215CoreConnectedSet sel zetaD ∧
        ∀ xi ∈ c1215AboveSet data.bounds gamma zetaD sel.zetaZero,
          p ∉ q1215CoreConnectedSet sel xi := by
  classical
  unfold q1215CoreS2
  exact Finset.mem_filter

theorem q1215CoreS2_subset_lineSet
    (sel : q1215ThinUpper data hbond Rf gamma K)
    (zetaD : ThinLayer data.bounds) : q1215CoreS2 sel zetaD ⊆ sel.lineSet := by
  intro p hp
  exact q1215CoreconnectedSet_subset sel zetaD ((q1215Coremem_S2 sel zetaD p).mp hp).1

theorem q1215Coredisjoint_S1_S2 (sel : q1215ThinUpper data hbond Rf gamma K)
    (zetaD : ThinLayer data.bounds) :
    Disjoint (q1215CoreS1 sel) (q1215CoreS2 sel zetaD) :=
  Finset.disjoint_right.mpr fun _ hp =>
    q1215Corenot_mem_S1_of_mem_lineSet (q1215CoreS2_subset_lineSet sel zetaD hp)

theorem q1215CoreS2_eq_sdiff (sel : q1215ThinUpper data hbond Rf gamma K)
    (zetaD : ThinLayer data.bounds) :
    q1215CoreS2 sel zetaD =
      q1215CoreConnectedSet sel zetaD \
        (c1215AboveSet data.bounds gamma zetaD sel.zetaZero).biUnion
          fun xi => q1215CoreConnectedSet sel xi := by
  classical
  ext p
  rw [q1215Coremem_S2, Finset.mem_sdiff, Finset.mem_biUnion]
  constructor
  · rintro ⟨hp, hall⟩
    refine ⟨hp, ?_⟩
    rintro ⟨xi, hxi, hmem⟩
    exact hall xi hxi hmem
  · rintro ⟨hp, hnot⟩
    exact ⟨hp, fun xi hxi hmem => hnot ⟨xi, hxi, hmem⟩⟩

theorem q1215Corecard_S2_ge (sel : q1215ThinChoice data hbond Rf gamma K)
    (hK : C1215Constants data.bounds gamma K)
    {zetaD : ThinLayer data.bounds} (hzD : sel.zetaD = some zetaD) :
    (9 / 10 : ℝ) * (sel.rhoThird : ℝ) ≤
      ((q1215CoreS2 sel.upper zetaD).card : ℝ) := by
  classical
  have hcFivePos : (0 : ℝ) < K.cFive :=
    lt_of_lt_of_le zero_lt_one K.one_le_cFive
  have hinvnonneg : (0 : ℝ) ≤ K.cFive⁻¹ := le_of_lt (inv_pos.mpr hcFivePos)
  have htnonneg : (0 : ℝ) ≤ (sel.rhoThird : ℝ) := Nat.cast_nonneg _
  have hcardEq : (q1215CoreConnectedSet sel.upper zetaD).card = sel.rhoThird := by
    rw [q1215Corecard_connectedSet, q1215CorerhoThird_eq sel hzD]
  have hsplit :
      sel.rhoThird ≤ (q1215CoreS2 sel.upper zetaD).card +
        ∑ xi ∈ c1215AboveSet data.bounds gamma zetaD sel.upper.zetaZero,
          (q1215CoreConnectedSet sel.upper xi).card := by
    have h1 := Finset.card_sdiff_add_card_inter
      (q1215CoreConnectedSet sel.upper zetaD)
      ((c1215AboveSet data.bounds gamma zetaD sel.upper.zetaZero).biUnion
        fun xi => q1215CoreConnectedSet sel.upper xi)
    have h2 : ((q1215CoreConnectedSet sel.upper zetaD) ∩
        ((c1215AboveSet data.bounds gamma zetaD sel.upper.zetaZero).biUnion
          fun xi => q1215CoreConnectedSet sel.upper xi)).card ≤
        ((c1215AboveSet data.bounds gamma zetaD sel.upper.zetaZero).biUnion
          fun xi => q1215CoreConnectedSet sel.upper xi).card :=
      Finset.card_le_card Finset.inter_subset_right
    have h3 :
        ((c1215AboveSet data.bounds gamma zetaD sel.upper.zetaZero).biUnion
          fun xi => q1215CoreConnectedSet sel.upper xi).card ≤
          ∑ xi ∈ c1215AboveSet data.bounds gamma zetaD sel.upper.zetaZero,
            (q1215CoreConnectedSet sel.upper xi).card :=
      Finset.card_biUnion_le
    have h4 := q1215CoreS2_eq_sdiff sel.upper zetaD
    rw [h4, hcardEq] at *
    omega
  have hRsplit : (sel.rhoThird : ℝ) ≤ ((q1215CoreS2 sel.upper zetaD).card : ℝ) +
      ∑ xi ∈ c1215AboveSet data.bounds gamma zetaD sel.upper.zetaZero,
        ((q1215CoreConnectedSet sel.upper xi).card : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hsplit
    push_cast at h
    exact h
  have hterm : ∀ xi ∈ c1215AboveSet data.bounds gamma zetaD
      sel.upper.zetaZero,
      ((q1215CoreConnectedSet sel.upper xi).card : ℝ) ≤
        K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
    intro xi hxi
    rw [c1215mem_aboveSet] at hxi
    obtain ⟨hadm, hlt, hle⟩ := hxi
    have h1 := sel.v_lt zetaD hzD xi hadm hlt hle
    have h2 := q1215_thin_v_chain sel zetaD hzD xi hadm hlt
    rw [q1215Corecard_connectedSet, q1215CorerhoThird_eq sel hzD]
    exact le_of_lt (lt_of_lt_of_le h1 h2)
  have hNc5 :
      ((layerSelectionAdmissibleThin data.bounds gamma).card : ℝ) *
        K.cFive⁻¹ ≤ 1 / 10 := by
    have h := mul_le_mul_of_nonneg_right hK.ten_thin_le_cFive hinvnonneg
    rw [mul_inv_cancel₀ (ne_of_gt hcFivePos), mul_assoc] at h
    have h2 := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rwa [← mul_assoc, show (1 / 10 : ℝ) * 10 = 1 by norm_num, one_mul,
      mul_one] at h2
  have hsum :
      (∑ xi ∈ c1215AboveSet data.bounds gamma zetaD sel.upper.zetaZero,
        ((q1215CoreConnectedSet sel.upper xi).card : ℝ)) ≤
      (1 / 10 : ℝ) * (sel.rhoThird : ℝ) := by
    have hb1 := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at hb1
    have hTle :
        (((c1215AboveSet data.bounds gamma zetaD sel.upper.zetaZero).card :
            ℕ) : ℝ) ≤
          ((layerSelectionAdmissibleThin data.bounds gamma).card : ℝ) := by
      have hcard := Finset.card_le_card
        (c1215aboveSet_subset data.bounds gamma zetaD sel.upper.zetaZero)
      exact_mod_cast hcard
    refine le_trans hb1 ?_
    calc (((c1215AboveSet data.bounds gamma zetaD sel.upper.zetaZero).card :
            ℕ) : ℝ) * (K.cFive⁻¹ * (sel.rhoThird : ℝ))
        ≤ ((layerSelectionAdmissibleThin data.bounds gamma).card : ℝ) *
            (K.cFive⁻¹ * (sel.rhoThird : ℝ)) :=
          mul_le_mul_of_nonneg_right hTle (mul_nonneg hinvnonneg htnonneg)
      _ = (((layerSelectionAdmissibleThin data.bounds gamma).card : ℝ) *
            K.cFive⁻¹) * (sel.rhoThird : ℝ) := by rw [mul_assoc]
      _ ≤ (1 / 10 : ℝ) * (sel.rhoThird : ℝ) :=
          mul_le_mul_of_nonneg_right hNc5 htnonneg
  have hgoal : (9 / 10 : ℝ) * (sel.rhoThird : ℝ) +
      (1 / 10 : ℝ) * (sel.rhoThird : ℝ) ≤
        ((q1215CoreS2 sel.upper zetaD).card : ℝ) +
          (1 / 10 : ℝ) * (sel.rhoThird : ℝ) := by
    have hcollapse : (9 / 10 : ℝ) * (sel.rhoThird : ℝ) +
        (1 / 10 : ℝ) * (sel.rhoThird : ℝ) = (sel.rhoThird : ℝ) := by
      rw [← add_mul]
      norm_num
    rw [hcollapse]
    exact le_trans hRsplit (add_le_add le_rfl hsum)
  exact (add_le_add_iff_right ((1 / 10 : ℝ) * (sel.rhoThird : ℝ))).mp hgoal

noncomputable def q1215CorePartner
    (sel : q1215ThinUpper data hbond Rf gamma K)
    (zeta : ThinLayer data.bounds) (p : M.Line) : M.Line := by
  classical
  exact if h : ∃ q, q ∈ data.linesCrossingAt sel.layerBelow ∧ q ≠ p ∧
      M.LinesConnectedVia (Rf.atomsThinIcc zeta sel.zetaZero) p q then
    h.choose else p

theorem q1215Corepartner_spec (sel : q1215ThinUpper data hbond Rf gamma K)
    (zeta : ThinLayer data.bounds) {p : M.Line}
    (h : ∃ q, q ∈ data.linesCrossingAt sel.layerBelow ∧ q ≠ p ∧
      M.LinesConnectedVia (Rf.atomsThinIcc zeta sel.zetaZero) p q) :
    q1215CorePartner sel zeta p ∈ data.linesCrossingAt sel.layerBelow ∧
      q1215CorePartner sel zeta p ≠ p ∧
        M.LinesConnectedVia (Rf.atomsThinIcc zeta sel.zetaZero) p
          (q1215CorePartner sel zeta p) := by
  classical
  unfold q1215CorePartner
  rw [dite_eq_left h]
  exact h.choose_spec

noncomputable def q1215CoreS3 (sel : q1215ThinUpper data hbond Rf gamma K)
    (zetaD : ThinLayer data.bounds) : Finset M.Line := by
  classical
  exact (q1215CoreS2 sel zetaD).filter fun p =>
    M.LineConnectedToCycleWithin hbond
        (Rf.atomsThinIcc zetaD sel.zetaZero) p ∨
      ∃ q ∈ data.linesCrossingAt sel.layerBelow, q ∉ q1215CoreS1 sel ∧ q ≠ p ∧
        M.LinesConnectedVia (Rf.atomsThinIcc zetaD sel.zetaZero) p q

theorem q1215Coremem_S3 (sel : q1215ThinUpper data hbond Rf gamma K)
    (zetaD : ThinLayer data.bounds) (p : M.Line) :
    p ∈ q1215CoreS3 sel zetaD ↔
      p ∈ q1215CoreS2 sel zetaD ∧
        (M.LineConnectedToCycleWithin hbond
            (Rf.atomsThinIcc zetaD sel.zetaZero) p ∨
          ∃ q ∈ data.linesCrossingAt sel.layerBelow, q ∉ q1215CoreS1 sel ∧
            q ≠ p ∧ M.LinesConnectedVia
              (Rf.atomsThinIcc zetaD sel.zetaZero) p q) := by
  classical
  unfold q1215CoreS3
  exact Finset.mem_filter

theorem q1215CoreS3_subset_S2 (sel : q1215ThinUpper data hbond Rf gamma K)
    (zetaD : ThinLayer data.bounds) :
    q1215CoreS3 sel zetaD ⊆ q1215CoreS2 sel zetaD := by
  intro p hp
  exact ((q1215Coremem_S3 sel zetaD p).mp hp).1

theorem q1215Corenot_S3_property
    (sel : q1215ThinUpper data hbond Rf gamma K)
    (zetaD : ThinLayer data.bounds) {p : M.Line}
    (hp2 : p ∈ q1215CoreS2 sel zetaD) (hp3 : p ∉ q1215CoreS3 sel zetaD) :
    ¬ (M.LineConnectedToCycleWithin hbond
          (Rf.atomsThinIcc zetaD sel.zetaZero) p ∨
        ∃ q ∈ data.linesCrossingAt sel.layerBelow, q ∉ q1215CoreS1 sel ∧
          q ≠ p ∧ M.LinesConnectedVia
            (Rf.atomsThinIcc zetaD sel.zetaZero) p q) := by
  intro hyes
  exact hp3 ((q1215Coremem_S3 sel zetaD p).mpr ⟨hp2, hyes⟩)

theorem q1215Coreexists_partner
    (sel : q1215ThinUpper data hbond Rf gamma K)
    (zetaD : ThinLayer data.bounds) {p : M.Line}
    (hp2 : p ∈ q1215CoreS2 sel zetaD) (hp3 : p ∉ q1215CoreS3 sel zetaD) :
    ∃ q, q ∈ data.linesCrossingAt sel.layerBelow ∧ q ≠ p ∧
      M.LinesConnectedVia (Rf.atomsThinIcc zetaD sel.zetaZero) p q := by
  have hnot := q1215Corenot_S3_property sel zetaD hp2 hp3
  have hmem2 := (q1215Coremem_S2 sel zetaD p).mp hp2
  have hconn := (q1215Coremem_connectedSet sel zetaD p).mp hmem2.1
  rcases hconn.2 with hcycle | ⟨q, hq, hne, hlink⟩
  · exact absurd (Or.inl hcycle) hnot
  · exact ⟨q, hq, hne, hlink⟩

theorem q1215Corepartner_mem_S1
    (sel : q1215ThinUpper data hbond Rf gamma K)
    (zetaD : ThinLayer data.bounds) {p : M.Line}
    (hp2 : p ∈ q1215CoreS2 sel zetaD) (hp3 : p ∉ q1215CoreS3 sel zetaD) :
    q1215CorePartner sel zetaD p ∈ q1215CoreS1 sel := by
  have hnot := q1215Corenot_S3_property sel zetaD hp2 hp3
  obtain ⟨hmemq, hneq, hlinkq⟩ :=
    q1215Corepartner_spec sel zetaD (q1215Coreexists_partner sel zetaD hp2 hp3)
  by_contra hS1
  exact hnot (Or.inr ⟨q1215CorePartner sel zetaD p, hmemq, hS1, hneq, hlinkq⟩)

theorem q1215Corepartner_injOn
    (sel : q1215ThinUpper data hbond Rf gamma K)
    (zetaD : ThinLayer data.bounds)
    (hRemark : c1215Remark105 M (Rf.atomsThinIcc zetaD sel.zetaZero))
    {p₁ p₂ : M.Line} (h₁ : p₁ ∈ q1215CoreS2 sel zetaD)
    (h₁' : p₁ ∉ q1215CoreS3 sel zetaD) (h₂ : p₂ ∈ q1215CoreS2 sel zetaD)
    (h₂' : p₂ ∉ q1215CoreS3 sel zetaD)
    (heq : q1215CorePartner sel zetaD p₁ = q1215CorePartner sel zetaD p₂) :
    p₁ = p₂ := by
  obtain ⟨-, -, hlink₁⟩ :=
    q1215Corepartner_spec sel zetaD (q1215Coreexists_partner sel zetaD h₁ h₁')
  obtain ⟨-, -, hlink₂⟩ :=
    q1215Corepartner_spec sel zetaD (q1215Coreexists_partner sel zetaD h₂ h₂')
  rw [heq] at hlink₁
  have hsymm : M.LinesConnectedVia (Rf.atomsThinIcc zetaD sel.zetaZero)
      (q1215CorePartner sel zetaD p₂) p₂ :=
    M.linesConnectedVia_symm _ hlink₂
  have htrans : M.LinesConnectedVia (Rf.atomsThinIcc zetaD sel.zetaZero)
      p₁ p₂ := c1215thinConnected_trans hRemark hlink₁ hsymm
  by_contra hne
  have hmemLine := q1215CoreS2_subset_lineSet sel zetaD h₂
  have hcross : p₂ ∈ data.linesCrossingAt sel.layerBelow :=
    definition1212LineSet_subset data Rf sel.layerBelow sel.layerOne
      sel.thinIndex hmemLine
  have hS1 : p₂ ∉ q1215CoreS1 sel := q1215Corenot_mem_S1_of_mem_lineSet hmemLine
  exact q1215Corenot_S3_property sel zetaD h₁ h₁'
    (Or.inr ⟨p₂, hcross, hS1, fun hEq => hne hEq.symm, htrans⟩)

theorem q1215Corecard_S2_le_card_S1_add_card_S3
    (sel : q1215ThinUpper data hbond Rf gamma K)
    (zetaD : ThinLayer data.bounds)
    (hRemark : c1215Remark105 M (Rf.atomsThinIcc zetaD sel.zetaZero)) :
    (q1215CoreS2 sel zetaD).card ≤
      (q1215CoreS1 sel).card + (q1215CoreS3 sel zetaD).card :=
  plexcCardLeOfInjOn (q1215CoreS2 sel zetaD) (q1215CoreS3 sel zetaD)
    (q1215CorePartner sel zetaD) (q1215CoreS1 sel)
    (fun _ hp hp3 => q1215Corepartner_mem_S1 sel zetaD hp hp3)
    (fun _ h₁ _ h₂ hn₁ hn₂ heq =>
      q1215Corepartner_injOn sel zetaD hRemark h₁ hn₁ h₂ hn₂ heq)

theorem q1215Corecard_S3_ge (sel : q1215ThinChoice data hbond Rf gamma K)
    (hK : C1215Constants data.bounds gamma K)
    {zetaD : ThinLayer data.bounds} (hzD : sel.zetaD = some zetaD)
    (hRemark : c1215Remark105 M
      (Rf.atomsThinIcc zetaD sel.upper.zetaZero)) :
    (8 / 10 : ℝ) * (sel.rhoThird : ℝ) ≤
      ((q1215CoreS3 sel.upper zetaD).card : ℝ) := by
  have hcount := q1215Corecard_S2_le_card_S1_add_card_S3 sel.upper zetaD hRemark
  have hcast : ((q1215CoreS2 sel.upper zetaD).card : ℝ) ≤
      ((q1215CoreS1 sel.upper).card : ℝ) +
        ((q1215CoreS3 sel.upper zetaD).card : ℝ) := by
    exact_mod_cast hcount
  have hchain : (9 / 10 : ℝ) * (sel.rhoThird : ℝ) ≤
      ((q1215CoreS3 sel.upper zetaD).card : ℝ) +
        (1 / 10 : ℝ) * (sel.rhoThird : ℝ) := by
    calc (9 / 10 : ℝ) * (sel.rhoThird : ℝ)
        ≤ ((q1215CoreS2 sel.upper zetaD).card : ℝ) := q1215Corecard_S2_ge sel hK hzD
      _ ≤ ((q1215CoreS1 sel.upper).card : ℝ) +
            ((q1215CoreS3 sel.upper zetaD).card : ℝ) := hcast
      _ ≤ (1 / 10 : ℝ) * (sel.rhoThird : ℝ) +
            ((q1215CoreS3 sel.upper zetaD).card : ℝ) :=
          add_le_add (q1215Corecard_S1_le_tenth sel hK hzD) le_rfl
      _ = ((q1215CoreS3 sel.upper zetaD).card : ℝ) +
            (1 / 10 : ℝ) * (sel.rhoThird : ℝ) := add_comm _ _
  have hcollapse : (8 / 10 : ℝ) * (sel.rhoThird : ℝ) +
      (1 / 10 : ℝ) * (sel.rhoThird : ℝ) =
        (9 / 10 : ℝ) * (sel.rhoThird : ℝ) := by
    rw [← add_mul]
    norm_num
  rw [← hcollapse] at hchain
  exact (add_le_add_iff_right ((1 / 10 : ℝ) * (sel.rhoThird : ℝ))).mp hchain

end Boltzmann.HardSphere
