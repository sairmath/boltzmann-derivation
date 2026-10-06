module

public import Boltzmann.Main.Proposition61ClassRateHeads
public import Boltzmann.Main.Proposition61CoveredClosureOfContextualPieceRates
public import Boltzmann.Kinetic.BolNormTsum
public import Boltzmann.Molecule.Section14TreeParticleCount

/-!
# Summing the per-class (14.28) bounds of the covered Proposition 6.1

Locked arXiv:2408.07818v3, Section 14.3: the sub-leading sum is bounded by
the number of molecules with `|M| = n` and `rho(M) = rho`, at most
`C^n |log eps|^{C* rho}`, times the per-class bound (14.28), and the result is
summed over `n` and `rho`.

This module performs that summation at one fixed layer, from the per-class
heads of `Boltzmann.Main.Proposition61ClassRateHeads`:

* `tsum_le_tsum_mul_of_card_le`: a selected class sum is at most the sum over
  the keys of (number of classes with that key) times the per-key bound;
* `subleadingClassSum_le`: the `T` class sum of the piece
  `coveredSubleadingPieceBound`, split into the `rho > 0` classes and the
  `rho = 0`, `Lambda ≤ |M|_p` tree tail, is at most
  `4 eps^{9 upsilon/20} |log eps|^{J+K} + 2 |log eps|^{J+K'} (1/2)^{Lambda-1}`;
* `errorClassSum_le`: the `T^err` class sum of the piece
  `coveredResidualPieceBound` is at most
  `(1 + 2D) 2 eps^{9 upsilon/20} |log eps|^{J+K}`.

Both integer good-count forms give `g ≥ 9/20 + rho/(20 Gamma)`, so the sum over
`rho` is geometric with ratio `|log eps|^{J+K} eps^{upsilon/(20 Gamma)}`; the sum
over `n` is geometric with ratio `D C width^{1/9}`, where `width` is the layer
width of the rates (the heads use `Delta = T / L`; the masses keep the actual
`tau`). The hypotheses on these two ratios are explicit; the final comparison
with `2 eps^{theta_ell} / 5` is made in
`Boltzmann.Main.Proposition61PieceRatesOfClassRates`.

No per-class bound, count or piece-rate is assumed beyond the displayed
hypotheses, and none is produced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Classical MeasureTheory Filter Topology
open Boltzmann.Kinetic Boltzmann.Estimates Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Section14ActualCompletePointwiseCoveredNativeRecursion
open Boltzmann.Estimates.BlueprintActualCoveredNativeLayerRecursion
open Boltzmann.Estimates.Section14ActualFNativePaperStep
open RetainedFixedTopDisintegration MixedFixedRootCompositionTopFixed
open scoped ENNReal NNReal

noncomputable section

/-! ## Generic summation lemmas -/

/-- Group a selected sum by a key: if the selected terms are bounded by a
function of their key and the other terms vanish, the sum is at most the sum
over the keys of the number of selected terms with that key times the bound. -/
theorem tsum_le_tsum_mul_of_card_le {ι κ : Type*} (S : ι → Prop) (key : ι → κ)
    (f : ι → ℝ≥0∞) (F c : κ → ℝ≥0∞)
    (zero : ∀ i, ¬ S i → f i = 0) (bound : ∀ i, S i → f i ≤ F (key i))
    (count : ∀ k, (ENat.card {i // S i ∧ key i = k} : ℝ≥0∞) ≤ c k) :
    ∑' i, f i ≤ ∑' k, c k * F k := by
  let s : Set ι := {i | S i}
  let g : s → κ := fun i => key i.1
  have support : ∑' i : s, f i = ∑' i, f i := by
    apply tsum_subtype_eq_of_support_subset
    intro i hi
    by_contra hS
    exact hi (zero i hS)
  rw [← support, ← ENNReal.tsum_fiberwise (fun i : s => f i) g]
  apply ENNReal.tsum_le_tsum
  intro k
  calc ∑' b : g ⁻¹' {k}, f b.1.1
      ≤ ∑' _ : g ⁻¹' {k}, F k := by
        apply ENNReal.tsum_le_tsum
        intro b
        have hk : key b.1.1 = k := b.2
        have hS : S b.1.1 := b.1.2
        exact (bound _ hS).trans (le_of_eq (congrArg F hk))
    _ = (ENat.card (g ⁻¹' {k}) : ℝ≥0∞) * F k := ENNReal.tsum_const _
    _ ≤ c k * F k := by
        gcongr
        refine le_trans ?_ (count k)
        apply ENat.toENNReal_le.mpr
        apply ENat.card_le_card_of_injective
          (f := fun b : g ⁻¹' {k} => (⟨b.1.1, b.1.2, b.2⟩ : {i // S i ∧ key i = k}))
        intro a b hab
        have h1 := congrArg Subtype.val hab
        exact Subtype.ext (Subtype.ext h1)

/-- A finite real count bound on a type into which `α` injects bounds the
extended cardinality of `α`. -/
theorem enatCard_le_ofReal_of_injective {α β : Type*} [Finite β] {g : α → β}
    (hg : Function.Injective g) {B : ℝ} (hB : (Nat.card β : ℝ) ≤ B) :
    (ENat.card α : ℝ≥0∞) ≤ ENNReal.ofReal B := by
  have h1 : ENat.card α ≤ ENat.card β := ENat.card_le_card_of_injective hg
  haveI := Fintype.ofFinite β
  have h2 : ENat.card β = (Nat.card β : ℕ∞) := by
    rw [ENat.card_eq_coe_fintype_card, Nat.card_eq_fintype_card]
  calc (ENat.card α : ℝ≥0∞) ≤ (ENat.card β : ℝ≥0∞) := ENat.toENNReal_le.mpr h1
    _ = (Nat.card β : ℝ≥0∞) := by rw [h2, ENat.toENNReal_coe]
    _ = ENNReal.ofReal (Nat.card β : ℝ) := (ENNReal.ofReal_natCast _).symm
    _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal hB

/-- A geometric series with ratio at most one half sums to at most two. -/
theorem tsum_pow_le_two {X : ℝ≥0∞} (hX : X ≤ 2⁻¹) : ∑' n : ℕ, X ^ n ≤ 2 := by
  rw [ENNReal.tsum_geometric, ENNReal.inv_le_iff_inv_le]
  apply ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top (by simp) hX)
  calc X + 2⁻¹ ≤ 2⁻¹ + 2⁻¹ := by gcongr
    _ = 1 := ENNReal.inv_two_add_inv_two

/-- Every power of `|log eps|` is beaten by every positive power of `eps` for
small `eps`. -/
theorem exists_abs_log_rpow_mul_rpow_le (M δ c : ℝ) (hδ : 0 < δ) (hc : 0 < c) :
    ∃ e : ℝ, 0 < e ∧ ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ e →
      |Real.log epsilon| ^ M * epsilon ^ δ ≤ c := by
  have quotient : Tendsto (fun x : ℝ => |Real.log x| ^ M / x ^ (-δ)) (𝓝[>] 0) (𝓝 0) :=
    (isLittleO_abs_log_rpow_rpow_nhdsGT_zero M (by linarith : -δ < 0)).tendsto_div_nhds_zero
  have decay : Tendsto (fun x : ℝ => |Real.log x| ^ M * x ^ δ) (𝓝[>] 0) (𝓝 0) := by
    apply quotient.congr'
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    rw [Real.rpow_neg hx.out.le, div_inv_eq_mul]
  have small : ∀ᶠ x : ℝ in 𝓝[>] 0, |Real.log x| ^ M * x ^ δ < c :=
    decay.eventually (Iio_mem_nhds hc)
  obtain ⟨radius, radiusPositive, ball⟩ := Metric.mem_nhdsWithin_iff.mp small
  refine ⟨radius / 2, half_pos radiusPositive, ?_⟩
  intro epsilon positive bound
  have nearby : epsilon ∈ Metric.ball (0 : ℝ) radius := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos positive]
    linarith
  exact le_of_lt (ball ⟨nearby, positive⟩)

/-! ## Real-number algebra of the rates -/

/-- `lam^{K(1+r)} = lam^K (lam^K)^r`. -/
theorem rpow_mul_one_add_natCast {lam : ℝ} (h : 0 < lam) (K : ℝ) (r : ℕ) :
    lam ^ (K * (1 + (r : ℝ))) = lam ^ K * (lam ^ K) ^ r := by
  rw [mul_add, mul_one, Real.rpow_add h, Real.rpow_mul h.le, Real.rpow_natCast]

/-- The integer good count pays `eps^{9 upsilon/20} (eps^{upsilon/(20 Gamma)})^r`
as soon as `9 Gamma + r ≤ 20 Gamma g`. -/
theorem rpow_good_le {epsilon u : ℝ} (he : 0 < epsilon) (he1 : epsilon ≤ 1) (hu : 0 ≤ u)
    {Gamma good r : ℕ} (hGamma : 1 ≤ Gamma) (hgood : 9 * Gamma + r ≤ 20 * Gamma * good) :
    epsilon ^ (u * (good : ℝ)) ≤
      epsilon ^ (9 * u / 20) * (epsilon ^ (u / (20 * (Gamma : ℝ)))) ^ r := by
  have hG : (0 : ℝ) < Gamma := by exact_mod_cast hGamma
  rw [← Real.rpow_natCast (epsilon ^ (u / (20 * (Gamma : ℝ)))) r, ← Real.rpow_mul he.le,
    ← Real.rpow_add he]
  apply Real.rpow_le_rpow_of_exponent_ge he he1
  have cast : (9 : ℝ) * Gamma + r ≤ 20 * Gamma * good := by exact_mod_cast hgood
  have key : 9 * u / 20 + u / (20 * (Gamma : ℝ)) * r =
      u * ((9 * Gamma + r) / (20 * Gamma)) := by
    field_simp
  rw [key]
  apply mul_le_mul_of_nonneg_left _ hu
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- The good-count condition of the `rho > 0` head implies `9 Gamma + r ≤ 20 Gamma g`. -/
theorem nine_add_le_of_subleading {Gamma good r : ℕ} (hgood : 1 ≤ good)
    (hr : r ≤ 10 * Gamma * good) : 9 * Gamma + r ≤ 20 * Gamma * good := by
  have hP : Gamma ≤ Gamma * good := Nat.le_mul_of_pos_right Gamma hgood
  have e1 : 10 * Gamma * good = 10 * (Gamma * good) := by ring
  have e2 : 20 * Gamma * good = 20 * (Gamma * good) := by ring
  omega

/-- The good-count condition of the `T^err` head implies `9 Gamma + r ≤ 20 Gamma g`. -/
theorem nine_add_le_of_error {Gamma good r : ℕ} (hGamma : 1 ≤ Gamma) (hgood : 1 ≤ good)
    (hr : r ≤ 10 * Gamma * good + 1) : 9 * Gamma + r ≤ 20 * Gamma * good := by
  have hP : Gamma ≤ Gamma * good := Nat.le_mul_of_pos_right Gamma hgood
  have e1 : 10 * Gamma * good = 10 * (Gamma * good) := by ring
  have e2 : 20 * Gamma * good = 20 * (Gamma * good) := by ring
  omega

/-- The `ε`-free real `1/2` bound passes to `ENNReal.ofReal`. -/
theorem ofReal_le_inv_two {x : ℝ} (h : x ≤ 2⁻¹) : ENNReal.ofReal x ≤ 2⁻¹ := by
  calc ENNReal.ofReal x ≤ ENNReal.ofReal 2⁻¹ := ENNReal.ofReal_le_ofReal h
    _ = 2⁻¹ := by rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; simp

/-- A product of a key sum in `n` and a geometric sum in `r`. -/
theorem tsum_prod_mul_pow_le {P Y : ℝ≥0∞} (W : ℕ → ℝ≥0∞) (hY : Y ≤ 2⁻¹) :
    ∑' k : ℕ × ℕ, P * W k.1 * Y ^ k.2 ≤ P * (∑' n, W n) * 2 := by
  rw [ENNReal.tsum_prod']
  calc ∑' n, ∑' r, P * W (n, r).1 * Y ^ (n, r).2
      = ∑' n, P * W n * ∑' r, Y ^ r := by
        congr 1
        funext n
        show ∑' r, P * W n * Y ^ r = P * W n * ∑' r, Y ^ r
        exact ENNReal.tsum_mul_left
    _ = (∑' n, P * W n) * ∑' r, Y ^ r := ENNReal.tsum_mul_right
    _ = P * (∑' n, W n) * ∑' r, Y ^ r := by rw [ENNReal.tsum_mul_left]
    _ ≤ P * (∑' n, W n) * 2 := by gcongr; exact tsum_pow_le_two hY

/-! ## The per-key rates -/

/-- The per-key bound `|log eps|^{K(1+r)} (C width^{1/9})^n eps^{9 upsilon/20}
(eps^{upsilon/(20 Gamma)})^r` of a class with `n` atoms and `rho = r`. -/
def coveredKeyRate (d Gamma : ℕ) (C K epsilon width : ℝ) (n r : ℕ) : ℝ :=
  |Real.log epsilon| ^ (K * (1 + (r : ℝ))) * (C * width ^ ((1 : ℝ) / 9)) ^ n *
    (epsilon ^ (9 * initialLinkUpsilon d / 20) *
      (epsilon ^ (initialLinkUpsilon d / (20 * (Gamma : ℝ)))) ^ r)

/-- The per-class rate with an admissible integer good count is at most the
per-key rate. -/
theorem coveredClassRate_le_keyRate {d Gamma good r n : ℕ} {C K epsilon width : ℝ}
    (hC : 0 ≤ C) (hwidth : 0 ≤ width) (he : 0 < epsilon) (he1 : epsilon ≤ 1)
    (hGamma : 1 ≤ Gamma) (hgood : 9 * Gamma + r ≤ 20 * Gamma * good) :
    coveredClassRate d C K epsilon width n r good ≤ coveredKeyRate d Gamma C K epsilon width n r := by
  unfold coveredClassRate coveredKeyRate
  apply mul_le_mul_of_nonneg_left
    (rpow_good_le he he1 (initialLinkUpsilon_pos d).le hGamma hgood)
  exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (pow_nonneg (mul_nonneg hC (Real.rpow_nonneg hwidth _)) _)

/-- Count times per-key rate, as a product of a constant, an `n`-power and an
`r`-power. -/
theorem count_mul_keyRate {d Gamma : ℕ} {D J C K epsilon width : ℝ} (m n r : ℕ)
    (hlam : 0 < |Real.log epsilon|) :
    D ^ m * |Real.log epsilon| ^ (J * (1 + (r : ℝ))) * coveredKeyRate d Gamma C K epsilon width n r =
      (epsilon ^ (9 * initialLinkUpsilon d / 20) * |Real.log epsilon| ^ (J + K)) *
        (D ^ m * (C * width ^ ((1 : ℝ) / 9)) ^ n) *
        (|Real.log epsilon| ^ (J + K) *
          epsilon ^ (initialLinkUpsilon d / (20 * (Gamma : ℝ)))) ^ r := by
  unfold coveredKeyRate
  rw [rpow_mul_one_add_natCast hlam J r, rpow_mul_one_add_natCast hlam K r, Real.rpow_add hlam]
  ring

/-- The `ENNReal` form of `count_mul_keyRate`. -/
theorem ofReal_count_mul_keyRate {d Gamma : ℕ} {D J C K epsilon width : ℝ} (m n r : ℕ)
    (hD : 0 ≤ D) (hC : 0 ≤ C) (hwidth : 0 ≤ width) (he : 0 < epsilon)
    (hlam : 0 < |Real.log epsilon|) :
    ENNReal.ofReal (D ^ m * |Real.log epsilon| ^ (J * (1 + (r : ℝ)))) *
        ENNReal.ofReal (coveredKeyRate d Gamma C K epsilon width n r) =
      ENNReal.ofReal (epsilon ^ (9 * initialLinkUpsilon d / 20) * |Real.log epsilon| ^ (J + K)) *
        ENNReal.ofReal (D ^ m * (C * width ^ ((1 : ℝ) / 9)) ^ n) *
        ENNReal.ofReal (|Real.log epsilon| ^ (J + K) *
          epsilon ^ (initialLinkUpsilon d / (20 * (Gamma : ℝ)))) ^ r := by
  have hP : 0 ≤ epsilon ^ (9 * initialLinkUpsilon d / 20) * |Real.log epsilon| ^ (J + K) :=
    mul_nonneg (Real.rpow_nonneg he.le _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hW : 0 ≤ D ^ m * (C * width ^ ((1 : ℝ) / 9)) ^ n :=
    mul_nonneg (pow_nonneg hD m) (pow_nonneg (mul_nonneg hC (Real.rpow_nonneg hwidth _)) n)
  have hY : 0 ≤ |Real.log epsilon| ^ (J + K) *
      epsilon ^ (initialLinkUpsilon d / (20 * (Gamma : ℝ))) :=
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg he.le _)
  rw [← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hD m) (Real.rpow_nonneg (abs_nonneg _) _)),
    count_mul_keyRate m n r hlam, ENNReal.ofReal_mul (mul_nonneg hP hW), ENNReal.ofReal_mul hP,
    ENNReal.ofReal_pow hY]

/-- The `rho = 0` tree-tail rate, for `n ≥ N`, is at most
`|log eps|^K (2 C width^{1/9})^n (1/2)^N`. -/
theorem treeTailRate_le {d : ℕ} {C K epsilon width : ℝ} (hC : 0 ≤ C) (hwidth : 0 ≤ width)
    {n N : ℕ} (hnN : N ≤ n) :
    coveredClassRate d C K epsilon width n 0 0 ≤
      |Real.log epsilon| ^ K * (2 * C * width ^ ((1 : ℝ) / 9)) ^ n * (2⁻¹ : ℝ) ^ N := by
  unfold coveredClassRate
  simp only [Nat.cast_zero, add_zero, mul_one, mul_zero, Real.rpow_zero]
  have split : (C * width ^ ((1 : ℝ) / 9)) ^ n =
      (2 * C * width ^ ((1 : ℝ) / 9)) ^ n * (2⁻¹ : ℝ) ^ n := by
    rw [← mul_pow]
    congr 1
    ring
  rw [split]
  calc |Real.log epsilon| ^ K * ((2 * C * width ^ ((1 : ℝ) / 9)) ^ n * (2⁻¹ : ℝ) ^ n)
      ≤ |Real.log epsilon| ^ K * ((2 * C * width ^ ((1 : ℝ) / 9)) ^ n * (2⁻¹ : ℝ) ^ N) := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (abs_nonneg _) _)
        apply mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hnN)
        exact pow_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) (Real.rpow_nonneg hwidth _)) n
    _ = _ := by ring

/-! ## The literal summand of the sub-leading piece -/

/-- The summand of `coveredSubleadingPieceBound` at one class: zero off the
supported positive-atom classes and on the leading trees, the own-root mass
otherwise. -/
def coveredSubleadingClassTerm {d : ℕ} (parameters : Definition57Parameters) (ell : ℕ)
    (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (cls : Definition511T parameters ell) (phase : PhasePoint d) : ℝ≥0∞ :=
  if supported : (Quotient.out cls).1.data.IsFull ∧
      (Quotient.out cls).1.data.incidence.linkCount = 0 then
    if hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom then
      if (Quotient.out cls).1.data.incidence.recollisionNumber
            (Quotient.out cls).1.wellFormed.bondOrientation Finset.univ = 0 ∧
          (Quotient.out cls).1.data.incidence.lineCount < parameters.Lambda then 0 else
        coveredSubleadingClassMass parameters ell cls supported hasAtom epsilon tau g phase
    else 0
  else 0

/-- The sub-leading piece bound is the bound on the sum of the class terms. -/
theorem coveredSubleadingPieceBound_iff {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ ell, 1 ≤ ell → ell ≤ p.L → 2 ≤ p.Lambda ell)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
    (beta : ℝ) (ell : ℕ) (positive : 1 ≤ ell) (bounded : ell ≤ p.L) :
    coveredSubleadingPieceBound p hd two f0 finite beta ell positive bounded ↔
      Kinetic.bolNorm (Boltzmann.layerBeta p.L beta ell)
          (fun phase => ∑' cls : Definition511T ⟨p.Lambda ell, p.Gamma⟩ ell,
            coveredSubleadingClassTerm ⟨p.Lambda ell, p.Gamma⟩ ell p.epsilon p.tau
              (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite (ell - 1)).1
              cls phase) ≤
        ENNReal.ofReal (2 * (p.epsilon ^ Boltzmann.layerTheta p.L d ell) / 5) :=
  Iff.rfl

/-- The residual piece bound from a bound on the constant times the Bol norm
of the error class sum. -/
theorem coveredResidualPieceBound_of_le {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ ell, 1 ≤ ell → ell ≤ p.L → 2 ≤ p.Lambda ell)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
    (beta : ℝ) (ell : ℕ) (positive : 1 ≤ ell) (bounded : ell ≤ p.L)
    (h : (4 * ((p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩).exactTAtomBound +
          1) : ℝ≥0∞) *
        Kinetic.bolNorm (Boltzmann.layerBeta p.L beta ell)
          (fun phase => ∑' errorClass : ExactDefinition320TError
              (p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩),
            coveredErrorClassMass errorClass p.epsilon p.tau
              (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite (ell - 1)).1
              phase) ≤
        ENNReal.ofReal (2 * (p.epsilon ^ Boltzmann.layerTheta p.L d ell) / 5)) :
    coveredResidualPieceBound p hd two f0 finite beta ell positive bounded := by
  unfold coveredResidualPieceBound
  show Kinetic.bolNorm (Boltzmann.layerBeta p.L beta ell)
      (fun phase => (4 * ((p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩).exactTAtomBound +
          1) : ℝ≥0∞) *
        ∑' errorClass : ExactDefinition320TError
            (p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩),
          coveredErrorClassMass errorClass p.epsilon p.tau
            (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite (ell - 1)).1
            phase) ≤ _
  rw [Boltzmann.Estimates.bolNorm_const_mul]
  exact h

/-! ## The two class sums at one layer -/

/-- **The sub-leading `T` class sum at one layer.** From the `rho > 0` class
rate (constants `CS`, `KS`), the tree-tail class rate (constants `CT`, `KT`)
and the class count (constants `D`, `J`), when the two `n`-ratios and the
`rho`-ratio are at most one half, the Bol norm of the class sum is at most
`4 eps^{9 upsilon/20} |log eps|^{J+KS} + 2 |log eps|^{J+KT} (1/2)^{Lambda-1}`.
The tree tail uses `|M|_p = |M| + 1` at `rho = 0`
(`section14_tree_particle_count`). -/
theorem subleadingClassSum_le {d : ℕ} (parameters : Definition57Parameters) (ell Gamma : ℕ)
    (hGamma : 1 ≤ Gamma) (beta epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (width : ℝ) (hwidth : 0 ≤ width)
    (CS KS CT KT D J : ℝ) (hCS : 0 ≤ CS) (hCT : 0 ≤ CT) (hD : 0 ≤ D)
    (he : 0 < epsilon) (he1 : epsilon < 1)
    (rateS : ∀ (cls : Definition511T parameters ell)
      (supported : (Quotient.out cls).1.data.IsFull ∧
        (Quotient.out cls).1.data.incidence.linkCount = 0)
      (hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom),
      0 < coveredMoleculeRho (Quotient.out cls).1 →
      ∃ good : ℕ, 1 ≤ good ∧ coveredMoleculeRho (Quotient.out cls).1 ≤ 10 * Gamma * good ∧
        Kinetic.bolNorm beta
            (coveredSubleadingClassMass parameters ell cls supported hasAtom epsilon tau g) ≤
          ENNReal.ofReal (coveredClassRate d CS KS epsilon width
            (Quotient.out cls).1.data.incidence.atomCount
            (coveredMoleculeRho (Quotient.out cls).1) good))
    (rateT : ∀ (cls : Definition511T parameters ell)
      (supported : (Quotient.out cls).1.data.IsFull ∧
        (Quotient.out cls).1.data.incidence.linkCount = 0)
      (hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom),
      coveredMoleculeRho (Quotient.out cls).1 = 0 →
      parameters.Lambda ≤ (Quotient.out cls).1.data.incidence.lineCount →
        Kinetic.bolNorm beta
            (coveredSubleadingClassMass parameters ell cls supported hasAtom epsilon tau g) ≤
          ENNReal.ofReal (coveredClassRate d CT KT epsilon width
            (Quotient.out cls).1.data.incidence.atomCount 0 0))
    (count : ∀ n r : ℕ, Finite (CoveredSubleadingClassFiber parameters ell n r) ∧
      (Nat.card (CoveredSubleadingClassFiber parameters ell n r) : ℝ) ≤
        D ^ n * |Real.log epsilon| ^ (J * (1 + (r : ℝ))))
    (smallS : D * (CS * width ^ ((1 : ℝ) / 9)) ≤ 2⁻¹)
    (smallT : D * (2 * CT * width ^ ((1 : ℝ) / 9)) ≤ 2⁻¹)
    (ratio : |Real.log epsilon| ^ (J + KS) *
      epsilon ^ (initialLinkUpsilon d / (20 * (Gamma : ℝ))) ≤ 2⁻¹) :
    Kinetic.bolNorm beta (fun phase => ∑' cls : Definition511T parameters ell,
        coveredSubleadingClassTerm parameters ell epsilon tau g cls phase) ≤
      ENNReal.ofReal (4 * (epsilon ^ (9 * initialLinkUpsilon d / 20) *
          |Real.log epsilon| ^ (J + KS))) +
        ENNReal.ofReal (2 * (|Real.log epsilon| ^ (J + KT) *
          (2⁻¹ : ℝ) ^ (parameters.Lambda - 1))) := by
  have hlam : 0 < |Real.log epsilon| := abs_pos.mpr (Real.log_neg he he1).ne
  let SPred : Definition511T parameters ell → Prop := fun cls =>
    ((Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0) ∧
      0 < coveredMoleculeRho (Quotient.out cls).1
  let TPred : Definition511T parameters ell → Prop := fun cls =>
    ((Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0) ∧
      coveredMoleculeRho (Quotient.out cls).1 = 0 ∧
      parameters.Lambda ≤ (Quotient.out cls).1.data.incidence.lineCount
  let keyS : Definition511T parameters ell → ℕ × ℕ := fun cls =>
    ((Quotient.out cls).1.data.incidence.atomCount, coveredMoleculeRho (Quotient.out cls).1)
  let keyT : Definition511T parameters ell → ℕ := fun cls =>
    (Quotient.out cls).1.data.incidence.atomCount
  let FS : ℕ × ℕ → ℝ≥0∞ := fun k =>
    ENNReal.ofReal (coveredKeyRate d Gamma CS KS epsilon width k.1 k.2)
  let FT : ℕ → ℝ≥0∞ := fun n =>
    ENNReal.ofReal (|Real.log epsilon| ^ KT * (2 * CT * width ^ ((1 : ℝ) / 9)) ^ n *
      (2⁻¹ : ℝ) ^ (parameters.Lambda - 1))
  let fS : Definition511T parameters ell → ℝ≥0∞ := fun cls =>
    if SPred cls then FS (keyS cls) else 0
  let fT : Definition511T parameters ell → ℝ≥0∞ := fun cls =>
    if TPred cls then FT (keyT cls) else 0
  have perClass : ∀ cls, Kinetic.bolNorm beta
      (coveredSubleadingClassTerm parameters ell epsilon tau g cls) ≤ fS cls + fT cls := by
    intro cls
    by_cases hsup : (Quotient.out cls).1.data.IsFull ∧
      (Quotient.out cls).1.data.incidence.linkCount = 0
    swap
    · have hz : coveredSubleadingClassTerm parameters ell epsilon tau g cls = fun _ => 0 := by
        funext phase
        unfold coveredSubleadingClassTerm
        rw [dite_eq_right hsup]
      rw [hz, bolNorm_zero]
      exact zero_le
    by_cases hatom : Nonempty (Quotient.out cls).1.data.incidence.Atom
    swap
    · have hz : coveredSubleadingClassTerm parameters ell epsilon tau g cls = fun _ => 0 := by
        funext phase
        unfold coveredSubleadingClassTerm
        rw [dite_eq_left hsup, dite_eq_right hatom]
      rw [hz, bolNorm_zero]
      exact zero_le
    by_cases hlead : (Quotient.out cls).1.data.incidence.recollisionNumber
        (Quotient.out cls).1.wellFormed.bondOrientation Finset.univ = 0 ∧
        (Quotient.out cls).1.data.incidence.lineCount < parameters.Lambda
    · have hz : coveredSubleadingClassTerm parameters ell epsilon tau g cls = fun _ => 0 := by
        funext phase
        unfold coveredSubleadingClassTerm
        rw [dite_eq_left hsup, dite_eq_left hatom, ite_eq_left hlead]
      rw [hz, bolNorm_zero]
      exact zero_le
    have hmass : coveredSubleadingClassTerm parameters ell epsilon tau g cls =
        coveredSubleadingClassMass parameters ell cls hsup hatom epsilon tau g := by
      funext phase
      unfold coveredSubleadingClassTerm
      rw [dite_eq_left hsup, dite_eq_left hatom, ite_eq_right hlead]
    rw [hmass]
    rcases Nat.eq_zero_or_pos (coveredMoleculeRho (Quotient.out cls).1) with hr | hr
    · have hrZ := (coveredMoleculeRho_eq_zero_iff (Quotient.out cls).1).mp hr
      have hline : parameters.Lambda ≤ (Quotient.out cls).1.data.incidence.lineCount := by
        by_contra hlt
        exact hlead ⟨hrZ, lt_of_not_ge hlt⟩
      have hT : TPred cls := ⟨hsup, hr, hline⟩
      let root := (actualFNativePaperGeometry parameters ell).rooted (Quotient.out cls) hsup hatom
      have hcount := section14_tree_particle_count (Quotient.out cls).1
        ((Quotient.out cls).1.section14RootLine root.uniqueRoot) root.connected hrZ
      have hnN : parameters.Lambda - 1 ≤ (Quotient.out cls).1.data.incidence.atomCount := by
        omega
      calc Kinetic.bolNorm beta
            (coveredSubleadingClassMass parameters ell cls hsup hatom epsilon tau g)
          ≤ ENNReal.ofReal (coveredClassRate d CT KT epsilon width
              (Quotient.out cls).1.data.incidence.atomCount 0 0) :=
            rateT cls hsup hatom hr hline
        _ ≤ FT (keyT cls) := ENNReal.ofReal_le_ofReal (treeTailRate_le hCT hwidth hnN)
        _ = fT cls := (ite_eq_left hT).symm
        _ ≤ fS cls + fT cls := le_add_self
    · have hS : SPred cls := ⟨hsup, hr⟩
      obtain ⟨good, hgood, hrg, hbound⟩ := rateS cls hsup hatom hr
      calc Kinetic.bolNorm beta
            (coveredSubleadingClassMass parameters ell cls hsup hatom epsilon tau g)
          ≤ ENNReal.ofReal (coveredClassRate d CS KS epsilon width
              (Quotient.out cls).1.data.incidence.atomCount
              (coveredMoleculeRho (Quotient.out cls).1) good) := hbound
        _ ≤ FS (keyS cls) := ENNReal.ofReal_le_ofReal
            (coveredClassRate_le_keyRate hCS hwidth he he1.le hGamma
              (nine_add_le_of_subleading hgood hrg))
        _ = fS cls := (ite_eq_left hS).symm
        _ ≤ fS cls + fT cls := le_self_add
  have groupS : ∑' cls, fS cls ≤ ∑' k : ℕ × ℕ,
      ENNReal.ofReal (D ^ k.1 * |Real.log epsilon| ^ (J * (1 + (k.2 : ℝ)))) * FS k := by
    apply tsum_le_tsum_mul_of_card_le SPred keyS fS FS
    · intro cls h
      exact ite_eq_right h
    · intro cls h
      exact le_of_eq (ite_eq_left h)
    · intro k
      obtain ⟨hfin, hcard⟩ := count k.1 k.2
      haveI := hfin
      exact enatCard_le_ofReal_of_injective
        (g := fun x : {cls // SPred cls ∧ keyS cls = k} =>
          (⟨x.1, x.2.1.1, congrArg Prod.fst x.2.2, congrArg Prod.snd x.2.2⟩ :
            CoveredSubleadingClassFiber parameters ell k.1 k.2))
        (by
          intro a b hab
          have h1 := congrArg Subtype.val hab
          exact Subtype.ext h1)
        hcard
  have groupT : ∑' cls, fT cls ≤ ∑' n : ℕ,
      ENNReal.ofReal (D ^ n * |Real.log epsilon| ^ (J * (1 + ((0 : ℕ) : ℝ)))) * FT n := by
    apply tsum_le_tsum_mul_of_card_le TPred keyT fT FT
    · intro cls h
      exact ite_eq_right h
    · intro cls h
      exact le_of_eq (ite_eq_left h)
    · intro n
      obtain ⟨hfin, hcard⟩ := count n 0
      haveI := hfin
      exact enatCard_le_ofReal_of_injective
        (g := fun x : {cls // TPred cls ∧ keyT cls = n} =>
          (⟨x.1, x.2.1.1, x.2.2, x.2.1.2.1⟩ : CoveredSubleadingClassFiber parameters ell n 0))
        (by
          intro a b hab
          have h1 := congrArg Subtype.val hab
          exact Subtype.ext h1)
        hcard
  have hP : 0 ≤ epsilon ^ (9 * initialLinkUpsilon d / 20) * |Real.log epsilon| ^ (J + KS) :=
    mul_nonneg (Real.rpow_nonneg he.le _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hXS : 0 ≤ D * (CS * width ^ ((1 : ℝ) / 9)) :=
    mul_nonneg hD (mul_nonneg hCS (Real.rpow_nonneg hwidth _))
  have sumS : ∑' k : ℕ × ℕ,
      ENNReal.ofReal (D ^ k.1 * |Real.log epsilon| ^ (J * (1 + (k.2 : ℝ)))) * FS k ≤
      ENNReal.ofReal (4 * (epsilon ^ (9 * initialLinkUpsilon d / 20) *
        |Real.log epsilon| ^ (J + KS))) := by
    calc ∑' k : ℕ × ℕ,
          ENNReal.ofReal (D ^ k.1 * |Real.log epsilon| ^ (J * (1 + (k.2 : ℝ)))) * FS k
        = ∑' k : ℕ × ℕ, ENNReal.ofReal (epsilon ^ (9 * initialLinkUpsilon d / 20) *
              |Real.log epsilon| ^ (J + KS)) *
            ENNReal.ofReal (D ^ k.1 * (CS * width ^ ((1 : ℝ) / 9)) ^ k.1) *
            ENNReal.ofReal (|Real.log epsilon| ^ (J + KS) *
              epsilon ^ (initialLinkUpsilon d / (20 * (Gamma : ℝ)))) ^ k.2 := by
          congr 1
          funext k
          exact ofReal_count_mul_keyRate k.1 k.1 k.2 hD hCS hwidth he hlam
      _ ≤ ENNReal.ofReal (epsilon ^ (9 * initialLinkUpsilon d / 20) *
              |Real.log epsilon| ^ (J + KS)) *
            (∑' n : ℕ, ENNReal.ofReal (D ^ n * (CS * width ^ ((1 : ℝ) / 9)) ^ n)) * 2 :=
          tsum_prod_mul_pow_le
            (fun n => ENNReal.ofReal (D ^ n * (CS * width ^ ((1 : ℝ) / 9)) ^ n))
            (ofReal_le_inv_two ratio)
      _ ≤ ENNReal.ofReal (epsilon ^ (9 * initialLinkUpsilon d / 20) *
              |Real.log epsilon| ^ (J + KS)) * 2 * 2 := by
          gcongr
          calc ∑' n : ℕ, ENNReal.ofReal (D ^ n * (CS * width ^ ((1 : ℝ) / 9)) ^ n)
              = ∑' n : ℕ, ENNReal.ofReal (D * (CS * width ^ ((1 : ℝ) / 9))) ^ n := by
                congr 1
                funext n
                rw [← mul_pow, ENNReal.ofReal_pow hXS]
            _ ≤ 2 := tsum_pow_le_two (ofReal_le_inv_two smallS)
      _ = ENNReal.ofReal (4 * (epsilon ^ (9 * initialLinkUpsilon d / 20) *
            |Real.log epsilon| ^ (J + KS))) := by
          rw [ENNReal.ofReal_mul (p := 4) (by norm_num), ENNReal.ofReal_ofNat]
          ring
  have hPT : 0 ≤ |Real.log epsilon| ^ (J + KT) * (2⁻¹ : ℝ) ^ (parameters.Lambda - 1) :=
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (pow_nonneg (by norm_num) _)
  have hXT : 0 ≤ D * (2 * CT * width ^ ((1 : ℝ) / 9)) :=
    mul_nonneg hD (mul_nonneg (mul_nonneg (by norm_num) hCT) (Real.rpow_nonneg hwidth _))
  have sumT : ∑' n : ℕ,
      ENNReal.ofReal (D ^ n * |Real.log epsilon| ^ (J * (1 + ((0 : ℕ) : ℝ)))) * FT n ≤
      ENNReal.ofReal (2 * (|Real.log epsilon| ^ (J + KT) *
        (2⁻¹ : ℝ) ^ (parameters.Lambda - 1))) := by
    calc ∑' n : ℕ,
          ENNReal.ofReal (D ^ n * |Real.log epsilon| ^ (J * (1 + ((0 : ℕ) : ℝ)))) * FT n
        = ∑' n : ℕ, ENNReal.ofReal (|Real.log epsilon| ^ (J + KT) *
              (2⁻¹ : ℝ) ^ (parameters.Lambda - 1)) *
            ENNReal.ofReal (D * (2 * CT * width ^ ((1 : ℝ) / 9))) ^ n := by
          congr 1
          funext n
          rw [← ENNReal.ofReal_mul
              (mul_nonneg (pow_nonneg hD n) (Real.rpow_nonneg (abs_nonneg _) _)),
            ← ENNReal.ofReal_pow hXT, ← ENNReal.ofReal_mul hPT]
          congr 1
          rw [Nat.cast_zero, add_zero, mul_one, Real.rpow_add hlam]
          ring
      _ = ENNReal.ofReal (|Real.log epsilon| ^ (J + KT) * (2⁻¹ : ℝ) ^ (parameters.Lambda - 1)) *
            ∑' n : ℕ, ENNReal.ofReal (D * (2 * CT * width ^ ((1 : ℝ) / 9))) ^ n :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (|Real.log epsilon| ^ (J + KT) *
            (2⁻¹ : ℝ) ^ (parameters.Lambda - 1)) * 2 := by
          gcongr
          exact tsum_pow_le_two (ofReal_le_inv_two smallT)
      _ = ENNReal.ofReal (2 * (|Real.log epsilon| ^ (J + KT) *
            (2⁻¹ : ℝ) ^ (parameters.Lambda - 1))) := by
          rw [ENNReal.ofReal_mul (p := 2) (by norm_num), ENNReal.ofReal_ofNat]
          ring
  calc Kinetic.bolNorm beta (fun phase => ∑' cls : Definition511T parameters ell,
        coveredSubleadingClassTerm parameters ell epsilon tau g cls phase)
      ≤ ∑' cls, Kinetic.bolNorm beta
          (coveredSubleadingClassTerm parameters ell epsilon tau g cls) :=
        bolNorm_tsum_le beta _
    _ ≤ ∑' cls, (fS cls + fT cls) := ENNReal.tsum_le_tsum perClass
    _ = ∑' cls, fS cls + ∑' cls, fT cls := ENNReal.tsum_add
    _ ≤ _ := add_le_add (groupS.trans sumS) (groupT.trans sumT)

/-- **The `T^err` class sum at one layer.** From the error class rate
(constants `C`, `K`) and the error class count (constants `D`, `J`), when the
`n`-ratio and the `rho`-ratio are at most one half, the Bol norm of the error
class sum is at most `(1 + 2D) 2 eps^{9 upsilon/20} |log eps|^{J+K}`. -/
theorem errorClassSum_le {d : ℕ} (earlier : MoleculeData.Definition320TParameters) (Gamma : ℕ)
    (hGamma : 1 ≤ Gamma) (beta epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (width : ℝ) (hwidth : 0 ≤ width)
    (C K D J : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (he : 0 < epsilon) (he1 : epsilon < 1)
    (rate : ∀ errorClass : ExactDefinition320TError earlier,
      ∃ good : ℕ, 1 ≤ good ∧
        coveredMoleculeRho (Quotient.out errorClass).1 ≤ 10 * Gamma * good + 1 ∧
        Kinetic.bolNorm beta (coveredErrorClassMass errorClass epsilon tau g) ≤
          ENNReal.ofReal (coveredClassRate d C K epsilon width
            ((Quotient.out errorClass).1.data.incidence.atomCount - 1)
            (coveredMoleculeRho (Quotient.out errorClass).1) good))
    (count : ∀ n r : ℕ, Finite (CoveredErrorClassFiber earlier n r) ∧
      (Nat.card (CoveredErrorClassFiber earlier n r) : ℝ) ≤
        D ^ n * |Real.log epsilon| ^ (J * (1 + (r : ℝ))))
    (small : D * (C * width ^ ((1 : ℝ) / 9)) ≤ 2⁻¹)
    (ratio : |Real.log epsilon| ^ (J + K) *
      epsilon ^ (initialLinkUpsilon d / (20 * (Gamma : ℝ))) ≤ 2⁻¹) :
    Kinetic.bolNorm beta (fun phase => ∑' errorClass : ExactDefinition320TError earlier,
        coveredErrorClassMass errorClass epsilon tau g phase) ≤
      ENNReal.ofReal ((1 + 2 * D) * (2 * (epsilon ^ (9 * initialLinkUpsilon d / 20) *
        |Real.log epsilon| ^ (J + K)))) := by
  have hlam : 0 < |Real.log epsilon| := abs_pos.mpr (Real.log_neg he he1).ne
  let key : ExactDefinition320TError earlier → ℕ × ℕ := fun errorClass =>
    ((Quotient.out errorClass).1.data.incidence.atomCount,
      coveredMoleculeRho (Quotient.out errorClass).1)
  let F : ℕ × ℕ → ℝ≥0∞ := fun k =>
    ENNReal.ofReal (coveredKeyRate d Gamma C K epsilon width (k.1 - 1) k.2)
  have group : ∑' errorClass : ExactDefinition320TError earlier,
      Kinetic.bolNorm beta (coveredErrorClassMass errorClass epsilon tau g) ≤
      ∑' k : ℕ × ℕ, ENNReal.ofReal (D ^ k.1 * |Real.log epsilon| ^ (J * (1 + (k.2 : ℝ)))) * F k := by
    apply tsum_le_tsum_mul_of_card_le (fun _ => True) key _ F
    · intro errorClass h
      exact absurd trivial h
    · intro errorClass _
      obtain ⟨good, hgood, hrg, hbound⟩ := rate errorClass
      exact hbound.trans (ENNReal.ofReal_le_ofReal
        (coveredClassRate_le_keyRate hC hwidth he he1.le hGamma
          (nine_add_le_of_error hGamma hgood hrg)))
    · intro k
      obtain ⟨hfin, hcard⟩ := count k.1 k.2
      haveI := hfin
      exact enatCard_le_ofReal_of_injective
        (g := fun x : {errorClass // True ∧ key errorClass = k} =>
          (⟨x.1, congrArg Prod.fst x.2.2, congrArg Prod.snd x.2.2⟩ :
            CoveredErrorClassFiber earlier k.1 k.2))
        (by
          intro a b hab
          have h1 := congrArg Subtype.val hab
          exact Subtype.ext h1)
        hcard
  have hP : 0 ≤ epsilon ^ (9 * initialLinkUpsilon d / 20) * |Real.log epsilon| ^ (J + K) :=
    mul_nonneg (Real.rpow_nonneg he.le _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hX : 0 ≤ D * (C * width ^ ((1 : ℝ) / 9)) :=
    mul_nonneg hD (mul_nonneg hC (Real.rpow_nonneg hwidth _))
  have sumN : ∑' n : ℕ, ENNReal.ofReal (D ^ n * (C * width ^ ((1 : ℝ) / 9)) ^ (n - 1)) ≤
      ENNReal.ofReal (1 + 2 * D) := by
    rw [tsum_eq_zero_add' ENNReal.summable]
    calc ENNReal.ofReal (D ^ 0 * (C * width ^ ((1 : ℝ) / 9)) ^ (0 - 1)) +
          ∑' m : ℕ, ENNReal.ofReal (D ^ (m + 1) * (C * width ^ ((1 : ℝ) / 9)) ^ (m + 1 - 1))
        = 1 + ENNReal.ofReal D *
            ∑' m : ℕ, ENNReal.ofReal (D * (C * width ^ ((1 : ℝ) / 9))) ^ m := by
          congr 1
          · simp
          · rw [← ENNReal.tsum_mul_left]
            congr 1
            funext m
            rw [← ENNReal.ofReal_pow hX, ← ENNReal.ofReal_mul hD]
            congr 1
            rw [Nat.add_sub_cancel]
            ring
      _ ≤ 1 + ENNReal.ofReal D * 2 := by
          gcongr
          exact tsum_pow_le_two (ofReal_le_inv_two small)
      _ = ENNReal.ofReal (1 + 2 * D) := by
          rw [ENNReal.ofReal_add (by norm_num) (mul_nonneg (by norm_num) hD), ENNReal.ofReal_one,
            ENNReal.ofReal_mul (p := 2) (by norm_num), ENNReal.ofReal_ofNat]
          ring
  calc Kinetic.bolNorm beta (fun phase => ∑' errorClass : ExactDefinition320TError earlier,
        coveredErrorClassMass errorClass epsilon tau g phase)
      ≤ ∑' errorClass, Kinetic.bolNorm beta (coveredErrorClassMass errorClass epsilon tau g) :=
        bolNorm_tsum_le beta _
    _ ≤ ∑' k : ℕ × ℕ,
          ENNReal.ofReal (D ^ k.1 * |Real.log epsilon| ^ (J * (1 + (k.2 : ℝ)))) * F k := group
    _ = ∑' k : ℕ × ℕ, ENNReal.ofReal (epsilon ^ (9 * initialLinkUpsilon d / 20) *
              |Real.log epsilon| ^ (J + K)) *
            ENNReal.ofReal (D ^ k.1 * (C * width ^ ((1 : ℝ) / 9)) ^ (k.1 - 1)) *
            ENNReal.ofReal (|Real.log epsilon| ^ (J + K) *
              epsilon ^ (initialLinkUpsilon d / (20 * (Gamma : ℝ)))) ^ k.2 := by
        congr 1
        funext k
        exact ofReal_count_mul_keyRate k.1 (k.1 - 1) k.2 hD hC hwidth he hlam
    _ ≤ ENNReal.ofReal (epsilon ^ (9 * initialLinkUpsilon d / 20) *
              |Real.log epsilon| ^ (J + K)) *
            (∑' n : ℕ, ENNReal.ofReal (D ^ n * (C * width ^ ((1 : ℝ) / 9)) ^ (n - 1))) * 2 :=
        tsum_prod_mul_pow_le
          (fun n => ENNReal.ofReal (D ^ n * (C * width ^ ((1 : ℝ) / 9)) ^ (n - 1)))
          (ofReal_le_inv_two ratio)
    _ ≤ ENNReal.ofReal (epsilon ^ (9 * initialLinkUpsilon d / 20) *
              |Real.log epsilon| ^ (J + K)) * ENNReal.ofReal (1 + 2 * D) * 2 := by
        gcongr
    _ = ENNReal.ofReal ((1 + 2 * D) * (2 * (epsilon ^ (9 * initialLinkUpsilon d / 20) *
          |Real.log epsilon| ^ (J + K)))) := by
        rw [ENNReal.ofReal_mul (p := 1 + 2 * D) (by linarith),
          ENNReal.ofReal_mul (p := 2) (by norm_num), ENNReal.ofReal_ofNat]
        ring

end

end Boltzmann.Main
