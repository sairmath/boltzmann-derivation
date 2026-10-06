module

public import Boltzmann.HardSphere.Section14TErrorCounting
public import Boltzmann.HardSphere.ExactDefinition57Definition320Bridge
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The Section 14.3 class counts on the natural caps

Locked source: arXiv:2408.07818v3, Section 14.3, printed page 175: "The same
proof of Proposition 7.2 allows us to bound the number of molecules `M` by
`C^n |log eps|^{C* rho}`", for the sub-leading `T` classes and the `T^err`
classes, with `n = |M|` and `rho = rho(M)`; Definition 1.6(2)-(3) (constants
`C` independent of `L`, constants `C*` depending on `L`, the caps (1.32)).

Both counts use the EXISTING natural caps of `Proposition325Parameters`:
`Lambda_ell = A_ell^{10 d}`, `A_{ell - 1} = Lambda_ell^{10 d}` and
`A_L <= |log eps|`. Unrolling gives
`A_ell <= |log eps|^{((10 d)^2 + 1)^L}`, so the complete `T` atom and line
bounds are at most `|log eps|^e` with
`e = ((10 d)^2 + 1)^L (1 + 20 d) + 2`, once `Gamma + 2 <= |log eps|`.
The power `e` depends on `d` and `L`: for `ell < L` the caps themselves are
`|log eps|`-powers growing with `L - ell`, as in the paper's `C*`.

* `T` classes (`Definition511T ⟨Lambda_ell, Gamma⟩ ell`): a supported class
  (`IsFull`, no initial link) has an exact `T` representative by the
  Definition 5.7/3.20 bridge, and the existing complete `T` code
  (`proposition72TActualCompleteCode`) injects the fiber with fixed atom count
  and fixed recollision number into a finite code carrier.
* `T^err` classes: the single-root code of `Section14TErrorCounting`.

Definition 7.1's `rho` of a single-root class is `1 + rho(M)` (the root
crossing), so both counts are `C^n |log eps|^{K (1 + rho(M))}` with the
universal `C = 3125 * 2^33` and `K = 2 e + 4`.

The two main theorems are stated in the literal form of the counting heads
`CoveredSubleadingClassCount` and `CoveredErrorClassCount` of
`Main.Proposition61ClassRateHeads` (whose `coveredMoleculeRho` is the
`toNat` of the whole recollision number, written out here).

No analytic bound, rate or class sum is proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Proposition72NaturalTCounting

open Classical Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.HardSphere.Section14TErrorCounting

noncomputable section

/-! ## Natural-cap logarithmic powers -/

/-- The natural-cap size exponent `((10 d)^2 + 1)^L (1 + 20 d) + 2`. -/
def naturalTSizeExponent (d L : ℕ) : ℕ :=
  ((10 * d) ^ 2 + 1) ^ L * (1 + 20 * d) + 2

/-- The count exponent `2 e + 4`. -/
def naturalTCountExponent (d L : ℕ) : ℕ :=
  2 * naturalTSizeExponent d L + 4

/-- Exact unrolling of the natural particle caps from the terminal one. -/
theorem A_eq_terminal_pow (p : Proposition325Parameters) {k : ℕ} (index : k ≤ p.L) :
    p.A k = p.A p.L ^ (((10 * p.scaleDimension) ^ 2) ^ (p.L - k)) := by
  induction index using Nat.decreasingInduction with
  | self => simp
  | of_succ k index induction =>
    have previous : p.A k = p.Lambda (k + 1) ^ (10 * p.scaleDimension) := by
      simpa using p.A_previous_eq (k + 1) (by omega) index
    rw [previous, p.Lambda_eq (k + 1) index, induction, ← pow_mul, ← pow_mul]
    congr 1
    have difference : p.L - k = p.L - (k + 1) + 1 := by omega
    rw [difference, pow_succ]
    ring

/-- Every natural particle cap is at most `|log eps|^{((10 d)^2 + 1)^L}`. -/
theorem A_cast_le_log_pow (p : Proposition325Parameters) {k : ℕ} (index : k ≤ p.L)
    (large : 1 ≤ |Real.log p.epsilon|) :
    (p.A k : ℝ) ≤ |Real.log p.epsilon| ^ (((10 * p.scaleDimension) ^ 2 + 1) ^ p.L) := by
  rw [A_eq_terminal_pow p index, Nat.cast_pow]
  calc
    _ ≤ |Real.log p.epsilon| ^ (((10 * p.scaleDimension) ^ 2) ^ (p.L - k)) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) p.A_terminal_cast_le_log _
    _ ≤ _ := by
      apply pow_le_pow_right₀ large
      calc
        ((10 * p.scaleDimension) ^ 2) ^ (p.L - k) ≤ ((10 * p.scaleDimension) ^ 2 + 1) ^ (p.L - k) :=
          Nat.pow_le_pow_left (Nat.le_succ _) _
        _ ≤ _ := Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.sub_le _ _)

/-- Cap arithmetic: from `A ≤ q^m`, `Lambda = A^{10 d}` and `1 + Gamma ≤ q`,
the `T` atom bound plus one and the `T` line bound are at most
`q^{m (1 + 20 d) + 2}`. -/
theorem cap_arith (A G q : ℝ) (m d : ℕ) (large : 2 ≤ q) (positiveA : 1 ≤ A) (capA : A ≤ q ^ m)
    (nonnegativeG : 0 ≤ G) (gamma : 1 + G ≤ q) :
    A * (A ^ (10 * d)) ^ 2 * (1 + G) + A * A ^ (10 * d) + 1 ≤ q ^ (m * (1 + 20 * d) + 2) ∧
      A * (A ^ (10 * d)) ^ 2 ≤ q ^ (m * (1 + 20 * d) + 2) := by
  have q0 : 0 ≤ q := by linarith
  have one : 1 ≤ q := by linarith
  have A0 : 0 ≤ A := by linarith
  have lambdaOne : 1 ≤ A ^ (10 * d) := one_le_pow₀ positiveA
  have capLambda : A ^ (10 * d) ≤ q ^ (m * (10 * d)) := by
    rw [pow_mul q m (10 * d)]
    exact pow_le_pow_left₀ A0 capA _
  have line : A * (A ^ (10 * d)) ^ 2 ≤ q ^ (m * (1 + 20 * d)) := by
    calc
      A * (A ^ (10 * d)) ^ 2 ≤ q ^ m * (q ^ (m * (10 * d))) ^ 2 :=
        mul_le_mul capA (pow_le_pow_left₀ (pow_nonneg A0 _) capLambda 2) (by positivity) (pow_nonneg q0 _)
      _ = q ^ (m * (1 + 20 * d)) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        ring
  have single : A * A ^ (10 * d) ≤ q ^ (m * (1 + 20 * d)) := by
    calc
      A * A ^ (10 * d) ≤ A * (A ^ (10 * d)) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ A0
        nlinarith
      _ ≤ _ := line
  have powerOne : 1 ≤ q ^ (m * (1 + 20 * d)) := one_le_pow₀ one
  have atomPart : A * (A ^ (10 * d)) ^ 2 * (1 + G) ≤ q ^ (m * (1 + 20 * d)) * q :=
    mul_le_mul line gamma (by linarith) (pow_nonneg q0 _)
  have split : q ^ (m * (1 + 20 * d) + 2) = q ^ (m * (1 + 20 * d)) * q ^ 2 := pow_add _ _ _
  have hint : 0 ≤ (q - 2) * (q + 1) * q ^ (m * (1 + 20 * d)) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (pow_nonneg q0 _)
  constructor
  · rw [split]
    nlinarith
  · rw [split]
    nlinarith

/-- The complete `T` atom bound (plus the possible extra O-atom) and line
bound at a layer are at most `|log eps|^e`, `e = naturalTSizeExponent d L`. -/
theorem tParameters_bounds (p : Proposition325Parameters) {d : ℕ} (compatible : p.DimensionCompatible d)
    (small : (p.Gamma : ℝ) + 2 ≤ |Real.log p.epsilon|) (ell : PositiveCumulantLayerIndex p.L) :
    ((p.tParameters ell).exactTAtomBound + 1 : ℝ) ≤
        |Real.log p.epsilon| ^ naturalTSizeExponent d p.L ∧
      ((p.tParameters ell).exactTLineBound : ℝ) ≤
        |Real.log p.epsilon| ^ naturalTSizeExponent d p.L := by
  have dimension : p.scaleDimension = d := compatible
  have gammaNonnegative : (0 : ℝ) ≤ p.Gamma := Nat.cast_nonneg _
  have large : 2 ≤ |Real.log p.epsilon| := by linarith
  have index : ell.1 ≤ p.L := (Finset.mem_Icc.mp ell.2).2
  have capA : (p.A ell.1 : ℝ) ≤ |Real.log p.epsilon| ^ (((10 * d) ^ 2 + 1) ^ p.L) := by
    have bound := A_cast_le_log_pow p index (by linarith)
    rwa [dimension] at bound
  have positiveA : (1 : ℝ) ≤ p.A ell.1 := by exact_mod_cast p.A_positive ell.1 index
  have lambdaEq : (p.Lambda ell.1 : ℝ) = (p.A ell.1 : ℝ) ^ (10 * d) := by
    rw [p.Lambda_eq ell.1 index, dimension, Nat.cast_pow]
  have arithmetic := cap_arith (p.A ell.1 : ℝ) (p.Gamma : ℝ) |Real.log p.epsilon|
    (((10 * d) ^ 2 + 1) ^ p.L) d large positiveA capA gammaNonnegative (by linarith)
  have exponent : naturalTSizeExponent d p.L = ((10 * d) ^ 2 + 1) ^ p.L * (1 + 20 * d) + 2 := rfl
  constructor
  · change (((p.A ell.1 * p.Lambda ell.1 ^ 2 * (1 + p.Gamma) + p.A ell.1 * p.Lambda ell.1 : ℕ) : ℝ) + 1) ≤
      |Real.log p.epsilon| ^ naturalTSizeExponent d p.L
    push_cast
    rw [lambdaEq, exponent]
    exact arithmetic.1
  · change ((p.A ell.1 * p.Lambda ell.1 ^ 2 : ℕ) : ℝ) ≤ |Real.log p.epsilon| ^ naturalTSizeExponent d p.L
    push_cast
    rw [lambdaEq, exponent]
    exact arithmetic.2

/-! ## Count arithmetic -/

/-- The finite code count is at most `C^n q^{(2 e + 4)(1 + r)}`. -/
theorem code_count_le (n r c P e : ℕ) (q : ℝ) (large : 2 ≤ q)
    (atoms : (n : ℝ) ≤ q ^ e) (lines : (P : ℝ) ≤ q ^ e) (factor : (c : ℝ) ≤ q ^ (e + 1)) :
    ((((3125 * 2 ^ 33) ^ n * (4 * n) ^ (2 * r) * c) * P : ℕ) : ℝ) ≤
      (3125 * 2 ^ 33 : ℝ) ^ n * q ^ ((2 * e + 4) * (1 + r)) := by
  have one : 1 ≤ q := by linarith
  have four : (4 : ℝ) ≤ q ^ 2 := by nlinarith
  have base : 4 * (n : ℝ) ≤ q ^ (e + 2) := by
    calc
      4 * (n : ℝ) ≤ q ^ 2 * q ^ e := mul_le_mul four atoms (Nat.cast_nonneg _) (by positivity)
      _ = q ^ (e + 2) := by rw [← pow_add, Nat.add_comm]
  have extra : (4 * (n : ℝ)) ^ (2 * r) ≤ q ^ ((e + 2) * (2 * r)) := by
    rw [pow_mul q (e + 2) (2 * r)]
    exact pow_le_pow_left₀ (by positivity) base _
  have q0 : 0 ≤ q := by linarith
  have product : (4 * (n : ℝ)) ^ (2 * r) * (c : ℝ) * (P : ℝ) ≤
      q ^ ((e + 2) * (2 * r)) * q ^ (e + 1) * q ^ e :=
    mul_le_mul (mul_le_mul extra factor (Nat.cast_nonneg _) (pow_nonneg q0 _)) lines
      (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg q0 _) (pow_nonneg q0 _))
  have exponent : (e + 2) * (2 * r) + (e + 1) + e ≤ (2 * e + 4) * (1 + r) := by
    nlinarith
  have power : q ^ ((e + 2) * (2 * r)) * q ^ (e + 1) * q ^ e ≤ q ^ ((2 * e + 4) * (1 + r)) := by
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ one exponent
  have cast : ((((3125 * 2 ^ 33) ^ n * (4 * n) ^ (2 * r) * c) * P : ℕ) : ℝ) =
      (3125 * 2 ^ 33 : ℝ) ^ n * ((4 * (n : ℝ)) ^ (2 * r) * (c : ℝ) * (P : ℝ)) := by
    push_cast
    ring
  rw [cast]
  exact mul_le_mul_of_nonneg_left (product.trans power) (by positivity)

/-- The natural power is the real power `K (1 + r)` with `K = 2 e + 4`. -/
theorem natural_pow_eq_rpow (q : ℝ) (e r : ℕ) :
    q ^ ((2 * e + 4) * (1 + r)) = q ^ (((2 * e + 4 : ℕ) : ℝ) * (1 + (r : ℝ))) := by
  rw [show ((2 * e + 4 : ℕ) : ℝ) * (1 + (r : ℝ)) = (((2 * e + 4) * (1 + r) : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast]

/-- The threshold `exp(-(Gamma + 2))` gives `Gamma + 2 ≤ |log eps|`. -/
theorem gamma_small_of_epsilon_le (p : Proposition325Parameters)
    (threshold : p.epsilon ≤ Real.exp (-((p.Gamma : ℝ) + 2))) :
    (p.Gamma : ℝ) + 2 ≤ |Real.log p.epsilon| := by
  have logBound : Real.log p.epsilon ≤ -((p.Gamma : ℝ) + 2) := by
    calc
      Real.log p.epsilon ≤ Real.log (Real.exp (-((p.Gamma : ℝ) + 2))) :=
        Real.log_le_log p.epsilon_positive threshold
      _ = _ := Real.log_exp _
  have := Nat.cast_nonneg (α := ℝ) p.Gamma
  rw [abs_of_neg (by linarith)]
  linarith

/-! ## The sub-leading `T` classes -/

/-- The supported classes of `Definition511T parameters ell` with `n` atoms
and whole recollision number `r`: the literal fiber of
`CoveredSubleadingClassFiber`. -/
abbrev NaturalTSubleadingFiber (parameters : Definition57Parameters) (ell n r : ℕ) :=
  {cls : Definition511T parameters ell //
    ((Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0) ∧
      (Quotient.out cls).1.data.incidence.atomCount = n ∧
      ((Quotient.out cls).1.data.incidence.recollisionNumber
        (Quotient.out cls).1.wellFormed.bondOrientation Finset.univ).toNat = r}

section Subleading

variable (p : Proposition325Parameters) (ell : ℕ) (positive : 1 ≤ ell) (bounded : ell ≤ p.L)

/-- The literal `T` parameters at layer `ell`. -/
abbrev layerT : MoleculeData.Definition320TParameters :=
  p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩

/-- The natural `T` parameters agree with the Definition 5.7 caps. -/
theorem layerT_agreement :
    Definition57320ExactTParameterAgreement ⟨p.Lambda ell, p.Gamma⟩ ell (layerT p ell positive bounded) :=
  ⟨rfl, rfl, rfl⟩

/-- A class with no initial link has an exact `T` representative. -/
theorem out_isExactT (cls : Definition511T ⟨p.Lambda ell, p.Gamma⟩ ell)
    (links : (Quotient.out cls).1.data.incidence.linkCount = 0) :
    MoleculeData.ExactIsTRepresentative (layerT p ell positive bounded) (Quotient.out cls).1 :=
  (definition57ExactIsFRepresentative_one_and_noInitialLinks_iff_exactIsTRepresentative
    ⟨p.Lambda ell, p.Gamma⟩ ell (layerT p ell positive bounded)
    (layerT_agreement p ell positive bounded) _).mp ⟨(Quotient.out cls).2, links⟩

include positive bounded in
/-- Definition 7.1's `rho` of a fiber member is `1 + r`. -/
theorem subleading_budget {n r : ℕ} (cls : NaturalTSubleadingFiber ⟨p.Lambda ell, p.Gamma⟩ ell n r) :
    (Quotient.out cls.1).1.definition71Rho = 1 + r :=
  (exactT_singleRootShape (out_isExactT p ell positive bounded cls.1 cls.2.1.2)).definition71Rho_eq_one_add_recollisionNumber.trans
    (congrArg (fun value => 1 + value) cls.2.2.2)

/-- The complete actual `T` code of a fiber member, with the natural line cap. -/
def subleadingClassCode (n r : ℕ) (cls : NaturalTSubleadingFiber ⟨p.Lambda ell, p.Gamma⟩ ell n r) :
    Proposition72TCompleteCode n (1 + r) (layerT p ell positive bounded).exactTLineBound :=
  proposition72TActualCompleteCode (out_isExactT p ell positive bounded cls.1 cls.2.1.2) n (1 + r)
    (layerT p ell positive bounded).exactTLineBound cls.2.2.1 (subleading_budget p ell positive bounded cls)
    (out_isExactT p ell positive bounded cls.1 cls.2.1.2).lineCount_le_exactTLineBound

/-- Equal codes are equal classes. -/
theorem subleadingClassCode_injective (n r : ℕ) :
    Function.Injective (subleadingClassCode p ell positive bounded n r) := by
  intro first second same
  have iso := proposition72TActualCompleteCode_eq_labeledIso
    (out_isExactT p ell positive bounded first.1 first.2.1.2) n (1 + r)
    (layerT p ell positive bounded).exactTLineBound first.2.2.1 (subleading_budget p ell positive bounded first)
    (out_isExactT p ell positive bounded first.1 first.2.1.2).lineCount_le_exactTLineBound
    (out_isExactT p ell positive bounded second.1 second.2.1.2) second.2.2.1
    (subleading_budget p ell positive bounded second)
    (out_isExactT p ell positive bounded second.1 second.2.1.2).lineCount_le_exactTLineBound same
  have classes : Quotient.mk (definition57ExactFRepresentativeSetoid ⟨p.Lambda ell, p.Gamma⟩ ell 1)
        (Quotient.out first.1) =
      Quotient.mk (definition57ExactFRepresentativeSetoid ⟨p.Lambda ell, p.Gamma⟩ ell 1)
        (Quotient.out second.1) :=
    Quotient.sound ⟨iso⟩
  apply Subtype.ext
  exact (Quotient.out_eq first.1).symm.trans (classes.trans (Quotient.out_eq second.1))

/-- The fiber is finite, with the explicit code count. -/
theorem subleadingFiber_finite_card_le (n r : ℕ) :
    Finite (NaturalTSubleadingFiber ⟨p.Lambda ell, p.Gamma⟩ ell n r) ∧
      Nat.card (NaturalTSubleadingFiber ⟨p.Lambda ell, p.Gamma⟩ ell n r) ≤
        ((3125 * 2 ^ 33) ^ n * (4 * n) ^ (2 * r) * 2) * (layerT p ell positive bounded).exactTLineBound := by
  refine ⟨Finite.of_injective _ (subleadingClassCode_injective p ell positive bounded n r), ?_⟩
  have count := (Nat.card_le_card_of_injective _ (subleadingClassCode_injective p ell positive bounded n r)).trans
    (proposition72TCompleteCode_card_le n (1 + r) (layerT p ell positive bounded).exactTLineBound)
  simpa only [Nat.add_sub_cancel_left] using count

end Subleading

/-- **The Section 14.3 count of the sub-leading `T` classes on the natural
caps**, in the literal form of `CoveredSubleadingClassCount`: `C = 3125 * 2^33`,
`L1 = 1`, `K L = 2 e + 4` with `e = ((10 d)^2 + 1)^L (1 + 20 d) + 2`, and
`epsilon1 L = exp(-(Gamma + 2))`. -/
theorem naturalTSubleadingCount (d Gamma : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ L1 : ℕ, 1 ≤ L1 ∧ ∃ K : {L : ℕ // L1 ≤ L} → ℝ, (∀ L, 0 ≤ K L) ∧
    ∃ epsilon1 : {L : ℕ // L1 ≤ L} → ℝ, (∀ L, 0 < epsilon1 L) ∧
      ∀ (L : {L : ℕ // L1 ≤ L}) (p : Proposition325Parameters),
        p.DimensionCompatible d → p.L = L.1 → p.Gamma = Gamma → p.epsilon ≤ epsilon1 L →
        ∀ (ell : ℕ), 1 ≤ ell → ell ≤ p.L → ∀ n r : ℕ,
          Finite (NaturalTSubleadingFiber ⟨p.Lambda ell, p.Gamma⟩ ell n r) ∧
            (Nat.card (NaturalTSubleadingFiber ⟨p.Lambda ell, p.Gamma⟩ ell n r) : ℝ) ≤
              C ^ n * |Real.log p.epsilon| ^ (K L * (1 + (r : ℝ))) := by
  refine ⟨3125 * 2 ^ 33, by norm_num, 1, le_rfl, fun L => (naturalTCountExponent d L.1 : ℝ),
    fun L => Nat.cast_nonneg _, fun _ => Real.exp (-((Gamma : ℝ) + 2)), fun _ => Real.exp_pos _, ?_⟩
  intro L p compatible layers gamma threshold ell positive bounded n r
  beta_reduce
  obtain ⟨finite, count⟩ := subleadingFiber_finite_card_le p ell positive bounded n r
  refine ⟨finite, ?_⟩
  have small : (p.Gamma : ℝ) + 2 ≤ |Real.log p.epsilon| :=
    gamma_small_of_epsilon_le p (by rw [gamma]; exact threshold)
  have large : 2 ≤ |Real.log p.epsilon| := by
    have := Nat.cast_nonneg (α := ℝ) p.Gamma
    linarith
  obtain ⟨atomCap, lineCap⟩ := tParameters_bounds p compatible small
    ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩
  have exponent : naturalTCountExponent d L.1 = 2 * naturalTSizeExponent d p.L + 4 := by
    rw [layers]
    rfl
  rw [exponent, ← natural_pow_eq_rpow]
  by_cases inhabited : Nonempty (NaturalTSubleadingFiber ⟨p.Lambda ell, p.Gamma⟩ ell n r)
  · obtain ⟨cls⟩ := inhabited
    have atoms : (n : ℝ) ≤ |Real.log p.epsilon| ^ naturalTSizeExponent d p.L := by
      have bound := (out_isExactT p ell positive bounded cls.1 cls.2.1.2).atomCount_le_exactTAtomBound
      rw [cls.2.2.1] at bound
      have cast : (n : ℝ) ≤
          ((p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩).exactTAtomBound : ℝ) := by
        exact_mod_cast bound
      linarith
    have factor : ((2 : ℕ) : ℝ) ≤ |Real.log p.epsilon| ^ (naturalTSizeExponent d p.L + 1) := by
      have : |Real.log p.epsilon| ≤ |Real.log p.epsilon| ^ (naturalTSizeExponent d p.L + 1) :=
        le_self_pow₀ (by linarith) (by omega)
      push_cast
      linarith
    calc
      (Nat.card (NaturalTSubleadingFiber ⟨p.Lambda ell, p.Gamma⟩ ell n r) : ℝ) ≤
          ((((3125 * 2 ^ 33) ^ n * (4 * n) ^ (2 * r) * 2) *
            (p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩).exactTLineBound : ℕ) : ℝ) := by
        exact_mod_cast count
      _ ≤ _ := code_count_le n r 2 _ _ _ large atoms lineCap factor
  · letI : IsEmpty (NaturalTSubleadingFiber ⟨p.Lambda ell, p.Gamma⟩ ell n r) := not_nonempty_iff.mp inhabited
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
    positivity

/-! ## The `T^err` classes -/

/-- The classes of `ExactDefinition320TError earlier` with `n` atoms and whole
recollision number `r`: the literal fiber of `CoveredErrorClassFiber`. -/
abbrev NaturalTErrorFiber (earlier : MoleculeData.Definition320TParameters) (n r : ℕ) :=
  {errorClass : ExactDefinition320TError earlier //
    (Quotient.out errorClass).1.data.incidence.atomCount = n ∧
      ((Quotient.out errorClass).1.data.incidence.recollisionNumber
        (Quotient.out errorClass).1.wellFormed.bondOrientation Finset.univ).toNat = r}

/-- Reading the whole recollision number as Definition 7.1's `rho - 1`. -/
def errorFiberToRhoClass (earlier : MoleculeData.Definition320TParameters) (n r : ℕ)
    (errorClass : NaturalTErrorFiber earlier n r) : TErrorFixedSizeRhoClass earlier n (1 + r) :=
  ⟨errorClass.1, errorClass.2.1,
    (TErrorRepresentative.singleRootShape (Quotient.out errorClass.1).2).definition71Rho_eq_one_add_recollisionNumber.trans
      (congrArg (fun value => 1 + value) errorClass.2.2)⟩

theorem errorFiberToRhoClass_injective (earlier : MoleculeData.Definition320TParameters) (n r : ℕ) :
    Function.Injective (errorFiberToRhoClass earlier n r) := by
  intro first second same
  exact Subtype.ext (congrArg (fun errorClass : TErrorFixedSizeRhoClass earlier n (1 + r) => errorClass.1) same)

/-- The error fiber is finite, with the explicit code count. -/
theorem errorFiber_finite_card_le (earlier : MoleculeData.Definition320TParameters) (n r : ℕ) :
    Finite (NaturalTErrorFiber earlier n r) ∧
      Nat.card (NaturalTErrorFiber earlier n r) ≤
        ((3125 * 2 ^ 33) ^ n * (4 * n) ^ (2 * r) * (earlier.exactTLineBound + 1)) *
          earlier.exactTLineBound := by
  letI := tErrorFixedSizeRhoClass_finite earlier n (1 + r)
  refine ⟨Finite.of_injective _ (errorFiberToRhoClass_injective earlier n r), ?_⟩
  have count := (Nat.card_le_card_of_injective _ (errorFiberToRhoClass_injective earlier n r)).trans
    (tErrorFixedSizeRhoClass_card_le earlier n (1 + r))
  simpa only [Nat.add_sub_cancel_left] using count

/-- **The count of the `T^err` classes on the natural caps**, in the literal
form of `CoveredErrorClassCount`, with the same constants as
`naturalTSubleadingCount`. -/
theorem naturalTErrorCount (d Gamma : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ L1 : ℕ, 1 ≤ L1 ∧ ∃ K : {L : ℕ // L1 ≤ L} → ℝ, (∀ L, 0 ≤ K L) ∧
    ∃ epsilon1 : {L : ℕ // L1 ≤ L} → ℝ, (∀ L, 0 < epsilon1 L) ∧
      ∀ (L : {L : ℕ // L1 ≤ L}) (p : Proposition325Parameters),
        p.DimensionCompatible d → p.L = L.1 → p.Gamma = Gamma → p.epsilon ≤ epsilon1 L →
        ∀ (ell : ℕ) (positive : 1 ≤ ell) (bounded : ell ≤ p.L) (n r : ℕ),
          Finite (NaturalTErrorFiber
            (p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩) n r) ∧
            (Nat.card (NaturalTErrorFiber
              (p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩) n r) : ℝ) ≤
              C ^ n * |Real.log p.epsilon| ^ (K L * (1 + (r : ℝ))) := by
  refine ⟨3125 * 2 ^ 33, by norm_num, 1, le_rfl, fun L => (naturalTCountExponent d L.1 : ℝ),
    fun L => Nat.cast_nonneg _, fun _ => Real.exp (-((Gamma : ℝ) + 2)), fun _ => Real.exp_pos _, ?_⟩
  intro L p compatible layers gamma threshold ell positive bounded n r
  beta_reduce
  obtain ⟨finite, count⟩ := errorFiber_finite_card_le
    (p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩) n r
  refine ⟨finite, ?_⟩
  have small : (p.Gamma : ℝ) + 2 ≤ |Real.log p.epsilon| :=
    gamma_small_of_epsilon_le p (by rw [gamma]; exact threshold)
  have large : 2 ≤ |Real.log p.epsilon| := by
    have := Nat.cast_nonneg (α := ℝ) p.Gamma
    linarith
  obtain ⟨atomCap, lineCap⟩ := tParameters_bounds p compatible small
    ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩
  have exponent : naturalTCountExponent d L.1 = 2 * naturalTSizeExponent d p.L + 4 := by
    rw [layers]
    rfl
  rw [exponent, ← natural_pow_eq_rpow]
  by_cases inhabited : Nonempty (NaturalTErrorFiber
      (p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩) n r)
  · obtain ⟨errorClass⟩ := inhabited
    have atoms : (n : ℝ) ≤ |Real.log p.epsilon| ^ naturalTSizeExponent d p.L := by
      have bound := MoleculeData.ExactIsTErrorRepresentative.atomCount_le (Quotient.out errorClass.1).2
      rw [errorClass.2.1] at bound
      have cast : (n : ℝ) ≤
          ((p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩).exactTAtomBound + 1 : ℝ) := by
        exact_mod_cast bound
      linarith
    have factor : (((p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩).exactTLineBound + 1 : ℕ) : ℝ) ≤
        |Real.log p.epsilon| ^ (naturalTSizeExponent d p.L + 1) := by
      have power : 1 ≤ |Real.log p.epsilon| ^ naturalTSizeExponent d p.L := one_le_pow₀ (by linarith)
      have hint : 0 ≤ (|Real.log p.epsilon| - 2) * |Real.log p.epsilon| ^ naturalTSizeExponent d p.L :=
        mul_nonneg (by linarith) (by linarith)
      rw [pow_succ]
      push_cast
      nlinarith
    calc
      (Nat.card (NaturalTErrorFiber
          (p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩) n r) : ℝ) ≤
          ((((3125 * 2 ^ 33) ^ n * (4 * n) ^ (2 * r) *
            ((p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩).exactTLineBound + 1)) *
            (p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩).exactTLineBound : ℕ) : ℝ) := by
        exact_mod_cast count
      _ ≤ _ := code_count_le n r _ _ _ _ large atoms lineCap factor
  · letI : IsEmpty (NaturalTErrorFiber
        (p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩) n r) := not_nonempty_iff.mp inhabited
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
    positivity

end
end Boltzmann.Estimates.Proposition72NaturalTCounting
