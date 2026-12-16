module

public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateOuter
public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateSums
public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateSize
public import Boltzmann.Molecule.ActualNativeFreeSpine

/-!
# Assembly of the per-class (14.28) core from the per-piece bound (node B5)

Locked arXiv:2408.07818v3, Section 14.3 (printed pp. 175--177): Points 1 and 2
(the split over `V ⊆ E^-` and the localized pieces), the per-sub-case bound
(14.28), and the summation over the dyadic velocity scales; Definition 1.6
(constants `C` independent of `L`, `|log eps|` powers and the threshold
depending on `L`).

The per-piece bound `Section14PieceBoundStatement` is the estimate of ONE
localized piece `q` of `|Q_V|` (Gaussian dominated, supported in the original
strict clocks with every speed at most `S`), weighted by the output Maxwellian
`exp(beta_ell |v|^2)`, at EVERY root phase: it is at most
`|log eps|^{K(1+budget)} S^{c(1+budget)} (C Delta^{1/9})^n eps^{upsilon |I|}`
(`pieceRate`), with the polynomial degree in the speed cap linear in the
budget.

`section14GainCore_of_pieceBound` proves the frozen core
`Section14GainCoreStatement` from it: the class mass is reduced to the
localized pieces (`singleRootClassMass_bolNorm_le_sum`,
`subleading_density_bolNorm_le_localized`), the lattice counts are polynomial
in `2^k`, the dyadic Gaussian sum is `dyadic_gaussian_sum_le`, and the
factorial of the degree is a `|log eps|` power because the budget may be
replaced by `min budget (5n+3)` (Definition 7.1's `rho`, the gain blocks and
the non-`{3}` atoms are at most `5n+3`, `Section14ChoiceTwoClassBolRateSize`)
and `n + 1 ≤ |log eps|^{s(L)}` by (1.32).

## Nonclaims

The per-piece bound is NOT proved here; it is the remaining analytic producer
obligation of node B5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section14ChoiceTwoClassBolRate

open Classical MeasureTheory Kinetic
open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence RetainedFixedTopDisintegration
open Boltzmann.Estimates.Section14TErrorZeroClassRate
open scoped ENNReal NNReal BigOperators

noncomputable section

/-- The per-piece rate
`|log eps|^{K(1+budget)} S^{c(1+budget)} (C width^{1/9})^n eps^{upsilon good}`. -/
def pieceRate (d : ℕ) (C K epsilon width : ℝ) (c budget n good : ℕ) (S : ℝ) : ℝ :=
  |Real.log epsilon| ^ (K * (1 + (budget : ℝ))) * S ^ (c * (1 + budget)) *
    (C * width ^ ((1 : ℝ) / 9)) ^ n * epsilon ^ (initialLinkUpsilon d * (good : ℝ))

/-- **The per-piece (14.28) bound.** There are constants `C > 0` and `c`
chosen before the layer bound `L1`, and a log power `K L` and a threshold
`epsilon1 L` chosen after `L`, such that under the hypotheses of
`Section14GainCoreStatement` (without the input split), for every input subset
`V ⊆ E^-`, every speed cap `S ≥ 1` and every measurable localized piece `q`
dominated by the bottom Gaussian (with `gamma/2 = beta/(2 10^5 L)` deducted),
supported in the original strict clocks with every speed at most `S` and with
every edge position within some radius of fixed centers, the
output-weighted regularized density of `q` (with the canonical schedule and the
presentations of `M`) is at most `pieceRate` at EVERY root phase. -/
def Section14PieceBoundStatement (d Gamma : ℕ) (T beta : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ c : ℕ, ∃ L1 : ℕ, 1 ≤ L1 ∧ ∃ K : {L : ℕ // L1 ≤ L} → ℝ, (∀ L, 0 ≤ K L) ∧
  ∃ epsilon1 : {L : ℕ // L1 ≤ L} → ℝ, (∀ L, 0 < epsilon1 L) ∧
    ∀ (L : {L : ℕ // L1 ≤ L}) (p : Proposition325Parameters),
      p.DimensionCompatible d → p.L = L.1 → p.Gamma = Gamma → p.epsilon ≤ epsilon1 L →
      (L.1 : ℝ) * (p.tau.1 : ℝ) ≤ T →
      ∀ (ell : ℕ) (positive : 1 ≤ ell) (bounded : ell ≤ p.L)
        (M : LabeledMolecule) (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
        (connected : ∀ line : M.data.incidence.Line,
          HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
            HardSphere.definition57ExactComponentOfLine M line)
        (hasAtom : Nonempty M.data.incidence.Atom) (noLinks : M.data.incidence.linkCount = 0),
        M.data.layers.bounds =
          (p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩).exactTBounds →
        M.data.incidence.atomCount ≤
          (p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩).exactTAtomBound + 1 →
        M.data.incidence.NoTwoOvSegments →
      ∀ (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
        (width : PositiveLayerWidth), (width.1 : ℝ) = T / (L.1 : ℝ) →
        Section14ClockPrefactor M presentations p.L Gamma beta T width →
      ∀ (I : Type) [Fintype I]
        (pkg : Section14GainPackage (M.section14RegularizedData uniqueRoot connected hasAtom noLinks)
          p.epsilon (copiedContactSupport M uniqueRoot connected hasAtom noLinks presentations (d := d)
            p.epsilon) I)
        (budget : ℕ), M.definition71Rho ≤ budget → Fintype.card I ≤ budget →
        nonThreeAtoms pkg ≤ budget →
      ∀ (V : Finset (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Edge),
        V ⊆ (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.bottomEndEdges →
      ∀ (S : ℝ), 1 ≤ S →
      ∀ (q : Definition73AllEdgeRealAssociatedVariables d
          (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence → ℝ≥0∞),
        Measurable q →
        (∀ state, q state ≤
          ∏ edge : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.BottomEnd,
            ENNReal.ofReal (Real.exp (-(if edge.1 ∈ V then
                Boltzmann.layerBeta p.L beta (ell - 1) - (beta / (100000 * (p.L : ℝ))) / 2
              else beta - (beta / (100000 * (p.L : ℝ))) / 2) * ‖(state.1 edge.1).2‖ ^ 2))) →
        (∀ state, q state ≠ 0 →
          state.2 ∈ definition73RealAssociatedTimeDomain
            (M.section14RootBoundary uniqueRoot connected hasAtom).data.layers p.tau ∧
          ∀ edge, ‖(state.1 edge).2‖ ≤ S) →
      ∀ (centers : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Edge →
          Boltzmann.Position d) (radius : ℝ),
        (∀ state, q state ≠ 0 → ∀ edge, ‖(state.1 edge).1 - centers edge‖ ≤ radius) →
      ∀ phase : Boltzmann.PhasePoint d,
        maxwellianWeight (Boltzmann.layerBeta p.L beta ell) phase *
          M.section14RegularizedRetainedDensity uniqueRoot connected hasAtom
            (ActualNativeFreeSpine.canonicalSchedule
              (M.section14RootBoundary uniqueRoot connected hasAtom).wellFormed)
            (fun atom => M.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom atom
              (presentations atom))
            p.epsilon ((M.data.layers.bounds.ellHi : ℝ) * (p.tau.1 : ℝ)) q phase ≤
          ENNReal.ofReal (pieceRate d C (K L) p.epsilon (T / (L.1 : ℝ)) c budget
            M.data.incidence.atomCount (Fintype.card I) S)

/-! ## Lattice counts -/

/-- The lattice count of a ball of radius `Y ≤ Z`. -/
theorem ceil_count_le (d : ℕ) {Y Z : ℝ} (nonnegative : 0 ≤ Y) (le : Y ≤ Z) :
    ((((2 * (Int.ceil Y).toNat + 1) ^ d : ℕ)) : ℝ≥0∞) ≤ ENNReal.ofReal ((2 * Z + 3) ^ d) := by
  have ceilNonneg : 0 ≤ Int.ceil Y := Int.ceil_nonneg nonnegative
  have cast : (((Int.ceil Y).toNat : ℕ) : ℝ) = ((Int.ceil Y : ℤ) : ℝ) := by
    have toNat := Int.toNat_of_nonneg ceilNonneg
    exact_mod_cast toNat
  have ceil : (((Int.ceil Y).toNat : ℕ) : ℝ) ≤ Y + 1 := by
    rw [cast]
    exact (Int.ceil_lt_add_one Y).le
  rw [← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  have base : (((2 * (Int.ceil Y).toNat + 1 : ℕ)) : ℝ) ≤ 2 * Z + 3 := by
    push_cast
    linarith
  calc
    ((((2 * (Int.ceil Y).toNat + 1) ^ d : ℕ)) : ℝ) = (((2 * (Int.ceil Y).toNat + 1 : ℕ)) : ℝ) ^ d := by
      push_cast; ring
    _ ≤ (2 * Z + 3) ^ d := pow_le_pow_left₀ (by positivity) base d

/-- **The lattice count of the localized pieces** (the count of
`subleading_density_bolNorm_le_localized`) is at most
`(5 W (n+1))^d (2^k)^d` with `W = 10 T + sqrt d + d + 1`, when
`(ell+1) tau ≤ 2T`, `|query| ≤ T` and `|(lo - 1) tau| ≤ T`. -/
theorem outer_count_le (d n ell : ℕ) {tau T query lo : ℝ} (index : ℕ) (tauNonneg : 0 ≤ tau)
    (first : ((ell : ℝ) + 1) * tau ≤ 2 * T) (second : |query| ≤ T) (third : |(lo - 1) * tau| ≤ T) :
    ((((2 * (Int.ceil ((2 * (((ell : ℝ) + 1) * tau) * (n : ℝ) + |query|) * (2 : ℝ) ^ index +
        ((n : ℝ) * (2 * (((ell : ℝ) + 1) * tau) * (2 : ℝ) ^ index) +
          (Real.sqrt (d : ℝ) + |(lo - 1) * tau| * (2 : ℝ) ^ index)) + ((d : ℝ) + 1))).toNat + 1) ^ d : ℕ)) :
        ℝ≥0∞) ≤
      ENNReal.ofReal ((5 * (10 * T + Real.sqrt (d : ℝ) + (d : ℝ) + 1) * ((n : ℝ) + 1)) ^ d) *
        ENNReal.ofReal (((2 : ℝ) ^ index) ^ d) := by
  set P : ℝ := (2 : ℝ) ^ index with hP
  set a : ℝ := ((ell : ℝ) + 1) * tau with ha
  set W : ℝ := 10 * T + Real.sqrt (d : ℝ) + (d : ℝ) + 1 with hW
  have POne : 1 ≤ P := one_le_pow₀ (by norm_num)
  have aNonneg : 0 ≤ a := mul_nonneg (by positivity) tauNonneg
  have nNonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have TNonneg : 0 ≤ T := by linarith
  have sqrtNonneg : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
  have dNonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have WOne : 1 ≤ W := by rw [hW]; linarith
  set Y : ℝ := (2 * a * (n : ℝ) + |query|) * P + ((n : ℝ) * (2 * a * P) +
    (Real.sqrt (d : ℝ) + |(lo - 1) * tau| * P)) + ((d : ℝ) + 1) with hY
  have YNonneg : 0 ≤ Y := by
    rw [hY]
    have : 0 ≤ |query| := abs_nonneg _
    have : 0 ≤ |(lo - 1) * tau| := abs_nonneg _
    positivity
  have h1 : a * ((n : ℝ) * P) ≤ (2 * T) * ((n : ℝ) * P) :=
    mul_le_mul_of_nonneg_right first (mul_nonneg nNonneg (zero_le_one.trans POne))
  have h2 : |query| * P ≤ T * P := mul_le_mul_of_nonneg_right second (zero_le_one.trans POne)
  have h3 : |(lo - 1) * tau| * P ≤ T * P := mul_le_mul_of_nonneg_right third (zero_le_one.trans POne)
  have h4 : Real.sqrt (d : ℝ) + (d : ℝ) + 1 ≤ (Real.sqrt (d : ℝ) + (d : ℝ) + 1) * P := by
    nlinarith
  have h5 : 0 ≤ T * ((n : ℝ) * P) := mul_nonneg TNonneg (mul_nonneg nNonneg (zero_le_one.trans POne))
  have h6 : 0 ≤ T * P := mul_nonneg TNonneg (zero_le_one.trans POne)
  have h7 : 0 ≤ (Real.sqrt (d : ℝ) + (d : ℝ) + 1) * ((n : ℝ) * P) := by positivity
  have YLe : Y ≤ W * ((n : ℝ) + 1) * P := by
    rw [hY, hW]
    nlinarith
  have count := ceil_count_le d YNonneg YLe
  have WnP : 1 ≤ W * ((n : ℝ) + 1) * P := by
    have : 1 ≤ W * ((n : ℝ) + 1) := by nlinarith
    nlinarith
  calc
    _ ≤ ENNReal.ofReal ((2 * (W * ((n : ℝ) + 1) * P) + 3) ^ d) := count
    _ ≤ ENNReal.ofReal ((5 * W * ((n : ℝ) + 1) * P) ^ d) := by
      apply ENNReal.ofReal_le_ofReal
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) d
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]

/-! ## Sizes -/

/-- The cardinalities of a pairwise disjoint list of finite sets add up to at
most the size of the carrier. -/
theorem sum_card_le_of_pairwise_disjoint {α β : Type*} [Fintype α] [DecidableEq α]
    (l : List (β × Finset α)) (disjoint : l.Pairwise fun s t => Disjoint s.2 t.2) :
    (l.map fun e => e.2.card).sum ≤ Fintype.card α := by
  let union : List (β × Finset α) → Finset α :=
    fun l => l.foldr (fun (e : β × Finset α) (acc : Finset α) => e.2 ∪ acc) ∅
  have key : ∀ l : List (β × Finset α), l.Pairwise (fun s t => Disjoint s.2 t.2) →
      (l.map fun e => e.2.card).sum = (union l).card ∧ ∀ x ∈ union l, ∃ e ∈ l, x ∈ e.2 := by
    intro l
    induction l with
    | nil =>
      intro _
      have empty : union [] = ∅ := rfl
      simp [empty]
    | cons e rest ih =>
      intro pairwise
      rw [List.pairwise_cons] at pairwise
      obtain ⟨sumEq, member⟩ := ih pairwise.2
      have apart : Disjoint e.2 (union rest) := by
        rw [Finset.disjoint_right]
        intro x inRest inHead
        obtain ⟨t, inList, inT⟩ := member x inRest
        exact Finset.disjoint_left.mp (pairwise.1 t inList) inHead inT
      refine ⟨?_, ?_⟩
      · have unionCons : union (e :: rest) = e.2 ∪ union rest := rfl
        simp only [List.map_cons, List.sum_cons]
        rw [unionCons, Finset.card_union_of_disjoint apart, sumEq]
      · intro x inUnion
        have unionCons : union (e :: rest) = e.2 ∪ union rest := rfl
        rw [unionCons, Finset.mem_union] at inUnion
        rcases inUnion with inHead | inRest
        · exact ⟨e, List.mem_cons_self, inHead⟩
        · obtain ⟨t, inList, inT⟩ := member x inRest
          exact ⟨t, List.mem_cons_of_mem _ inList, inT⟩
  rw [(key l disjoint).1]
  exact Finset.card_le_univ _

/-- The atoms of the non-`{3}` pieces of a package's tally are at most the atoms. -/
theorem nonThreeAtoms_le_atomCount {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition94Variables d data.incidence)} {I : Type} [Fintype I]
    (pkg : Section14GainPackage data epsilon support I) :
    nonThreeAtoms pkg ≤ data.incidence.atomCount := by
  have disjoint := q1217_run_pairwise_disjoint pkg.tally.toproposition1217Run
  have filtered := disjoint.filter (fun entry => !decide (data.incidence.PieceIsThree entry.1 entry.2))
  have bound := sum_card_le_of_pairwise_disjoint _ filtered
  have atomCard : Fintype.card data.incidence.Atom = data.incidence.atomCount := Identity.card
  unfold nonThreeAtoms
  omega

/-- **The atoms are a `|log eps|` power** ((1.32)): an exact `T` atom bound
gives `n + 1 ≤ |log eps|^{(1+20d)(100d^2)^L + 1}` once `|log eps| ≥ Gamma + 4`. -/
theorem atomCount_succ_le_log_pow (p : Proposition325Parameters) {d : ℕ} (hd : 1 ≤ d)
    (compatible : p.DimensionCompatible d) {ell : ℕ} (positive : 1 ≤ ell) (bounded : ell ≤ p.L)
    {n : ℕ} (atoms : n ≤ (p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩).exactTAtomBound + 1)
    (large : (p.Gamma : ℝ) + 4 ≤ |Real.log p.epsilon|) :
    (n : ℝ) + 1 ≤ |Real.log p.epsilon| ^ ((1 + 20 * d) * (100 * d ^ 2) ^ p.L + 1) := by
  have APositive : 1 ≤ p.A ell := p.A_positive ell bounded
  have lambda : p.Lambda ell = p.A ell ^ (10 * d) := by
    rw [p.Lambda_eq ell bounded, show p.scaleDimension = d from compatible]
  have atomsNat : n + 1 ≤ p.A ell ^ (1 + 20 * d) * (p.Gamma + 4) := by
    have expand : (p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩).exactTAtomBound =
        p.A ell * p.Lambda ell ^ 2 * (1 + p.Gamma) + p.A ell * p.Lambda ell := rfl
    rw [expand, lambda] at atoms
    have first : p.A ell * (p.A ell ^ (10 * d)) ^ 2 = p.A ell ^ (1 + 20 * d) := by ring
    have second : p.A ell * p.A ell ^ (10 * d) ≤ p.A ell ^ (1 + 20 * d) := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right APositive (by omega)
    have third : 1 ≤ p.A ell ^ (1 + 20 * d) := Nat.one_le_pow _ _ APositive
    rw [first] at atoms
    nlinarith
  have logOne : 1 ≤ |Real.log p.epsilon| := by
    have : (0 : ℝ) ≤ (p.Gamma : ℝ) := Nat.cast_nonneg _
    linarith
  have capBound : (p.A ell : ℝ) ≤ |Real.log p.epsilon| ^ ((100 * d ^ 2) ^ p.L) := by
    have cap := cap_le_log_pow p d compatible (p.L - ell) ell (by omega)
    have basePositive : 0 < 100 * d ^ 2 := Nat.mul_pos (by norm_num) (pow_pos hd 2)
    calc
      (p.A ell : ℝ) ≤ |Real.log p.epsilon| ^ ((100 * d ^ 2) ^ (p.L - ell)) := cap
      _ ≤ _ := pow_le_pow_right₀ logOne (Nat.pow_le_pow_right basePositive (by omega))
  calc
    (n : ℝ) + 1 ≤ ((p.A ell ^ (1 + 20 * d) * (p.Gamma + 4) : ℕ) : ℝ) := by exact_mod_cast atomsNat
    _ = (p.A ell : ℝ) ^ (1 + 20 * d) * ((p.Gamma : ℝ) + 4) := by push_cast; ring
    _ ≤ (|Real.log p.epsilon| ^ ((100 * d ^ 2) ^ p.L)) ^ (1 + 20 * d) * |Real.log p.epsilon| :=
      mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) capBound _) large (by positivity) (by positivity)
    _ = _ := by
      rw [← pow_mul, ← pow_succ]
      congr 1
      ring

/-! ## The numerical absorption -/

/-- **The degree factorial and the lattice count are `|log eps|` powers.** With
`N = d + c(1+b') + 1`, `1 + b' ≤ 5(n+1)` and `n + 1 ≤ Λ^s`, the prefactor
`2 max(1,R) (5W(n+1))^d 2 N! (8/gamma)^N` is at most
`Λ^{(1 + (s+1)D + D + (s+1)d)(1+b')}`, `D = d + c + 1`. -/
theorem rest_le_log_pow {Λ R W gamma : ℝ} {n b' d c s : ℕ} (logOne : 1 ≤ Λ)
    (budgetBound : 1 + b' ≤ 5 * (n + 1)) (atoms : (n : ℝ) + 1 ≤ Λ ^ s)
    (largeR : 4 * max 1 R ≤ Λ) (gammaPositive : 0 < gamma) (largeGamma : 8 / gamma ≤ Λ)
    (WNonneg : 0 ≤ W) (largeW : 5 * W ≤ Λ) (largeD : 5 * ((d + c + 1 : ℕ) : ℝ) ≤ Λ) :
    2 * max 1 R * ((5 * W * ((n : ℝ) + 1)) ^ d *
        (2 * ((d + c * (1 + b') + 1).factorial : ℝ) * (8 / gamma) ^ (d + c * (1 + b') + 1))) ≤
      Λ ^ ((1 + (s + 1) * (d + c + 1) + (d + c + 1) + (s + 1) * d) * (1 + b')) := by
  set N : ℕ := d + c * (1 + b') + 1 with hN
  set D : ℕ := d + c + 1 with hD
  have NLe : N ≤ D * (1 + b') := by
    rw [hN, hD]
    nlinarith
  have ΛNonneg : 0 ≤ Λ := zero_le_one.trans logOne
  have powOne (k : ℕ) : 1 ≤ Λ ^ k := one_le_pow₀ logOne
  -- the factorial
  have NReal : (N : ℝ) ≤ Λ ^ (s + 1) := by
    have step1 : (N : ℝ) ≤ (D : ℝ) * (5 * ((n : ℝ) + 1)) := by
      have : (N : ℕ) ≤ D * (5 * (n + 1)) := NLe.trans (Nat.mul_le_mul_left _ budgetBound)
      exact_mod_cast this
    calc
      (N : ℝ) ≤ (D : ℝ) * (5 * ((n : ℝ) + 1)) := step1
      _ = (5 * (D : ℝ)) * ((n : ℝ) + 1) := by ring
      _ ≤ Λ * Λ ^ s := mul_le_mul largeD atoms (by positivity) ΛNonneg
      _ = Λ ^ (s + 1) := by rw [pow_succ']
  have factorial : ((N.factorial : ℕ) : ℝ) ≤ Λ ^ ((s + 1) * (D * (1 + b'))) := by
    calc
      ((N.factorial : ℕ) : ℝ) ≤ ((N ^ N : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_le_pow N
      _ = (N : ℝ) ^ N := by push_cast; ring
      _ ≤ (Λ ^ (s + 1)) ^ N := pow_le_pow_left₀ (Nat.cast_nonneg _) NReal _
      _ ≤ (Λ ^ (s + 1)) ^ (D * (1 + b')) := pow_le_pow_right₀ (powOne _) NLe
      _ = Λ ^ ((s + 1) * (D * (1 + b'))) := by rw [← pow_mul]
  have gammaPower : (8 / gamma) ^ N ≤ Λ ^ (D * (1 + b')) := by
    calc
      (8 / gamma) ^ N ≤ Λ ^ N := pow_le_pow_left₀ (by positivity) largeGamma _
      _ ≤ Λ ^ (D * (1 + b')) := pow_le_pow_right₀ logOne NLe
  have lattice : (5 * W * ((n : ℝ) + 1)) ^ d ≤ Λ ^ ((s + 1) * d * (1 + b')) := by
    calc
      (5 * W * ((n : ℝ) + 1)) ^ d ≤ (Λ * Λ ^ s) ^ d :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul largeW atoms (by positivity) ΛNonneg) _
      _ = Λ ^ ((s + 1) * d) := by rw [← pow_succ', ← pow_mul]
      _ ≤ Λ ^ ((s + 1) * d * (1 + b')) := pow_le_pow_right₀ logOne (Nat.le_mul_of_pos_right _ (by omega))
  have radius : 4 * max 1 R ≤ Λ ^ (1 + b') := largeR.trans (by
    calc Λ = Λ ^ 1 := (pow_one Λ).symm
      _ ≤ Λ ^ (1 + b') := pow_le_pow_right₀ logOne (by omega))
  calc
    2 * max 1 R * ((5 * W * ((n : ℝ) + 1)) ^ d * (2 * ((N.factorial : ℕ) : ℝ) * (8 / gamma) ^ N)) =
        (4 * max 1 R) * ((N.factorial : ℕ) : ℝ) * (8 / gamma) ^ N * (5 * W * ((n : ℝ) + 1)) ^ d := by ring
    _ ≤ Λ ^ (1 + b') * Λ ^ ((s + 1) * (D * (1 + b'))) * Λ ^ (D * (1 + b')) *
        Λ ^ ((s + 1) * d * (1 + b')) := by
      gcongr
    _ = Λ ^ ((1 + (s + 1) * D + D + (s + 1) * d) * (1 + b')) := by
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1
      ring

/-- **The final absorption.** The sum over the input subsets, the lattice count
and the dyadic sum, at the replaced budget `b' ≤ budget`, fit the frozen rate
with `C = 2 max(1,R) C0` and `K = K0 + K1`. -/
theorem final_le {Λ R C₀ K₀ w eps υ Rest : ℝ} {lines n b' budget K₁ : ℕ}
    (logOne : 1 ≤ Λ) (C₀Positive : 0 < C₀) (K₀Nonneg : 0 ≤ K₀) (wNonneg : 0 ≤ w) (epsNonneg : 0 ≤ eps)
    (linesLe : lines ≤ n + 1) (budgetLe : b' ≤ budget) (restNonneg : 0 ≤ Rest)
    (rest : 2 * max 1 R * Rest ≤ Λ ^ (K₁ * (1 + b'))) :
    (2 : ℝ) ^ lines * (max 1 R ^ lines * Rest *
        (Λ ^ (K₀ * (1 + (b' : ℝ))) * (C₀ * w) ^ n * eps ^ υ)) ≤
      Λ ^ ((K₀ + (K₁ : ℝ)) * (1 + (budget : ℝ))) * (2 * max 1 R * C₀ * w) ^ n * eps ^ υ := by
  have ΛPositive : 0 < Λ := zero_lt_one.trans_le logOne
  have maxOne : 1 ≤ max 1 R := le_max_left _ _
  have twoMax : 1 ≤ 2 * max 1 R := by linarith
  have epsPow : 0 ≤ eps ^ υ := Real.rpow_nonneg epsNonneg _
  have logPow : 0 ≤ Λ ^ (K₀ * (1 + (b' : ℝ))) := Real.rpow_nonneg ΛPositive.le _
  have linesPow : (2 * max 1 R) ^ lines ≤ (2 * max 1 R) ^ n * (2 * max 1 R) := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ twoMax linesLe
  have restCast : Λ ^ (K₁ * (1 + b')) = Λ ^ ((K₁ : ℝ) * (1 + (b' : ℝ))) := by
    rw [← Real.rpow_natCast]
    push_cast
    ring_nf
  have exponent : (K₀ * (1 + (b' : ℝ))) + (K₁ : ℝ) * (1 + (b' : ℝ)) ≤
      (K₀ + (K₁ : ℝ)) * (1 + (budget : ℝ)) := by
    have : (b' : ℝ) ≤ (budget : ℝ) := by exact_mod_cast budgetLe
    have : (0 : ℝ) ≤ (K₁ : ℝ) := Nat.cast_nonneg _
    nlinarith
  calc
    (2 : ℝ) ^ lines * (max 1 R ^ lines * Rest * (Λ ^ (K₀ * (1 + (b' : ℝ))) * (C₀ * w) ^ n * eps ^ υ)) =
        (2 * max 1 R) ^ lines * Rest * (Λ ^ (K₀ * (1 + (b' : ℝ))) * (C₀ * w) ^ n * eps ^ υ) := by
      rw [mul_pow]; ring
    _ ≤ ((2 * max 1 R) ^ n * (2 * max 1 R)) * Rest *
        (Λ ^ (K₀ * (1 + (b' : ℝ))) * (C₀ * w) ^ n * eps ^ υ) := by
      gcongr
    _ = (2 * max 1 R * Rest) * Λ ^ (K₀ * (1 + (b' : ℝ))) * ((2 * max 1 R * C₀ * w) ^ n * eps ^ υ) := by
      rw [show 2 * max 1 R * C₀ * w = (2 * max 1 R) * (C₀ * w) by ring, mul_pow]; ring
    _ ≤ Λ ^ ((K₁ : ℝ) * (1 + (b' : ℝ))) * Λ ^ (K₀ * (1 + (b' : ℝ))) *
        ((2 * max 1 R * C₀ * w) ^ n * eps ^ υ) := by
      rw [← restCast]
      gcongr
    _ = Λ ^ ((K₀ * (1 + (b' : ℝ))) + (K₁ : ℝ) * (1 + (b' : ℝ))) *
        ((2 * max 1 R * C₀ * w) ^ n * eps ^ υ) := by
      rw [Real.rpow_add ΛPositive]; ring
    _ ≤ Λ ^ ((K₀ + (K₁ : ℝ)) * (1 + (budget : ℝ))) * ((2 * max 1 R * C₀ * w) ^ n * eps ^ υ) := by
      gcongr
    _ = _ := by ring

/-- The rearrangement of one dyadic term. -/
theorem reorganize_term {e coef Wc Plog P : ℝ} (he : 0 ≤ e) (hcoef : 0 ≤ coef) (hWc : 0 ≤ Wc)
    (hPlog : 0 ≤ Plog) (hP : 0 ≤ P) (a b : ℕ) :
    ENNReal.ofReal e * (ENNReal.ofReal coef *
        (ENNReal.ofReal Wc * ENNReal.ofReal (P ^ a) * ENNReal.ofReal (Plog * P ^ b))) =
      ENNReal.ofReal (coef * Wc * Plog) * (ENNReal.ofReal e * ENNReal.ofReal (P ^ (a + b))) := by
  have lhs : ENNReal.ofReal e * (ENNReal.ofReal coef *
      (ENNReal.ofReal Wc * ENNReal.ofReal (P ^ a) * ENNReal.ofReal (Plog * P ^ b))) =
      ENNReal.ofReal (e * (coef * (Wc * P ^ a * (Plog * P ^ b)))) := by
    rw [ENNReal.ofReal_mul he, ENNReal.ofReal_mul hcoef,
      ENNReal.ofReal_mul (mul_nonneg hWc (pow_nonneg hP a)), ENNReal.ofReal_mul hWc]
  have rhs : ENNReal.ofReal (coef * Wc * Plog * (e * P ^ (a + b))) =
      ENNReal.ofReal (coef * Wc * Plog) * (ENNReal.ofReal e * ENNReal.ofReal (P ^ (a + b))) := by
    rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ coef * Wc * Plog by positivity), ENNReal.ofReal_mul he]
  rw [lhs, ← rhs]
  congr 1
  rw [pow_add]
  ring

/-! ## One input subset -/

section PerSubset

variable (M : LabeledMolecule) (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)

local notation "Bd" => M.section14RootBoundary uniqueRoot connected hasAtom

/-- **One input subset `V`.** If every localized piece of `|Q_V|` with speed
cap `S` has output-weighted density at most `Plog S^degree` at every root
phase, the `Bol` norm of the regularized density of `|Q_V|` is at most
`max(1,R)^{lines} (5W(n+1))^d 2 (d+degree+1)! (8/gamma)^{d+degree+1} Plog`. -/
theorem subset_density_bolNorm_le {d L : ℕ}
    (schedule : (Bd).data.incidence.Definition73AtomLinearization)
    (original : (Bd).data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon beta R gamma T Plog : ℝ} (positive : 0 < epsilon)
    (epsilonLe : epsilon ≤ 1) (gammaPositive : 0 < gamma) (gammaSmall : gamma ≤ 1) (nonnegativeR : 0 ≤ R)
    (previous : ℕ) (previousLe : previous ≤ L) (f remainder : Boltzmann.PhasePoint d → ℝ)
    (measurableF : Measurable f) (measurableR : Measurable remainder)
    (solutionBound : bolNormReal beta f ≤ ENNReal.ofReal R)
    (remainderBound : bolNormReal (Boltzmann.layerBeta L beta previous) remainder ≤
      ENNReal.ofReal (epsilon ^ Boltzmann.layerTheta L d previous))
    (V : Finset (Bd).data.incidence.Edge) (subset : V ⊆ (Bd).data.incidence.bottomEndEdges)
    (outputBeta : ℝ) (ell : ℕ)
    (singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).1 = ell)
    (first : ((ell : ℝ) + 1) * (tau.1 : ℝ) ≤ 2 * T)
    (second : |(M.data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)| ≤ T)
    (third : |(((Bd).data.layers.bounds.ellLo : ℝ) - 1) * (tau.val : ℝ)| ≤ T)
    (PlogNonneg : 0 ≤ Plog) (degree : ℕ)
    (pieceHyp : ∀ (S : ℝ), 1 ≤ S →
      ∀ q : Definition73AllEdgeRealAssociatedVariables d (Bd).data.incidence → ℝ≥0∞, Measurable q →
      (∀ state, q state ≤ ∏ edge : (Bd).data.incidence.BottomEnd, ENNReal.ofReal (Real.exp
        (-(if edge.1 ∈ V then Boltzmann.layerBeta L beta previous - gamma / 2 else beta - gamma / 2) *
          ‖(state.1 edge.1).2‖ ^ 2))) →
      (∀ state, q state ≠ 0 → state.2 ∈ definition73RealAssociatedTimeDomain (Bd).data.layers tau ∧
        ∀ edge, ‖(state.1 edge).2‖ ≤ S) →
      ∀ (centers : (Bd).data.incidence.Edge → Boltzmann.Position d) (radius : ℝ),
        (∀ state, q state ≠ 0 → ∀ edge, ‖(state.1 edge).1 - centers edge‖ ≤ radius) →
      ∀ phase : Boltzmann.PhasePoint d, maxwellianWeight outputBeta phase *
        M.section14RegularizedRetainedDensity uniqueRoot connected hasAtom schedule original epsilon
          ((M.data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)) q phase ≤ ENNReal.ofReal (Plog * S ^ degree))
    {lines : ℕ} (bottomCard : (Bd).data.incidence.bottomEndEdges.card = lines) :
    bolNorm outputBeta (M.section14RegularizedRetainedDensity uniqueRoot connected hasAtom schedule original
        epsilon ((M.data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ))
        (fun state => ENNReal.ofReal |(Bd).data.section14SubleadingInputQ tau f remainder V state|)) ≤
      ENNReal.ofReal (max 1 R ^ lines *
        ((5 * (10 * T + Real.sqrt (d : ℝ) + (d : ℝ) + 1) * ((M.data.incidence.atomCount : ℝ) + 1)) ^ d *
          (2 * (((d + degree + 1).factorial : ℕ) : ℝ) * (8 / gamma) ^ (d + degree + 1))) * Plog) := by
  have localized := subleading_density_bolNorm_le_localized M uniqueRoot connected hasAtom (L := L)
    schedule original tau positive gammaPositive gammaSmall nonnegativeR previous f remainder
    measurableF measurableR solutionBound remainderBound V subset
    ((M.data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)) outputBeta ell singleLayer
  dsimp only at localized
  obtain ⟨A, q, coefficient, pieces, bound⟩ := localized
  refine bound.trans ?_
  set n : ℕ := M.data.incidence.atomCount with hn
  set Wc : ℝ := (5 * (10 * T + Real.sqrt (d : ℝ) + (d : ℝ) + 1) * ((n : ℝ) + 1)) ^ d with hWc
  set Q : ℝ := 2 * (((d + degree + 1).factorial : ℕ) : ℝ) * (8 / gamma) ^ (d + degree + 1) with hQ
  set coef : ℝ := epsilon ^ (Boltzmann.layerTheta L d previous * (V.card : ℝ)) *
    R ^ ((Bd).data.incidence.bottomEndEdges \ V).card with hcoef
  have TNonneg : 0 ≤ T := by
    have : 0 ≤ ((ell : ℝ) + 1) * (tau.1 : ℝ) := by positivity
    linarith
  have WcNonneg : 0 ≤ Wc := by positivity
  have QNonneg : 0 ≤ Q := by positivity
  have coefNonneg : 0 ≤ coef := by
    have : 0 ≤ epsilon ^ (Boltzmann.layerTheta L d previous * (V.card : ℝ)) :=
      Real.rpow_nonneg positive.le _
    positivity
  have coefLe : coef ≤ max 1 R ^ lines := by
    have epsPart : epsilon ^ (Boltzmann.layerTheta L d previous * (V.card : ℝ)) ≤ 1 :=
      Real.rpow_le_one positive.le epsilonLe
        (mul_nonneg (Boltzmann.layerTheta_pos previousLe d).le (Nat.cast_nonneg _))
    have RPart : R ^ ((Bd).data.incidence.bottomEndEdges \ V).card ≤ max 1 R ^ lines := by
      calc
        R ^ ((Bd).data.incidence.bottomEndEdges \ V).card ≤
            max 1 R ^ ((Bd).data.incidence.bottomEndEdges \ V).card :=
          pow_le_pow_left₀ nonnegativeR (le_max_right _ _) _
        _ ≤ max 1 R ^ lines := by
          apply pow_le_pow_right₀ (le_max_left _ _)
          rw [← bottomCard]
          exact Finset.card_le_card Finset.sdiff_subset
    calc
      coef ≤ 1 * max 1 R ^ lines := mul_le_mul epsPart RPart (by positivity) zero_le_one
      _ = _ := one_mul _
  have pieceSup : ∀ index cells, (⨆ phase : Boltzmann.PhasePoint d,
      maxwellianWeight outputBeta phase *
        M.section14RegularizedRetainedDensity uniqueRoot connected hasAtom schedule original epsilon
          ((M.data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)) (q index cells) phase) ≤
      ENNReal.ofReal (Plog * ((2 : ℝ) ^ index) ^ degree) := by
    intro index cells
    apply iSup_le
    intro phase
    exact pieceHyp ((2 : ℝ) ^ index) (one_le_pow₀ (by norm_num)) (q index cells) (pieces index cells).2.1
      (pieces index cells).2.2.1
      (fun state nonzero => ⟨((pieces index cells).2.2.2 state nonzero).1,
        ((pieces index cells).2.2.2 state nonzero).2.1⟩)
      (fun edge => latticePosition (cells ((Bd).wellFormed.lineEndWellFormed.bottomEndOf
        ((Bd).data.incidence.lineOfEdge edge))))
      _ (fun state nonzero => ((pieces index cells).2.2.2 state nonzero).2.2) phase
  have countBound := fun index : ℕ =>
    outer_count_le d n ell index (le_of_lt tau.2) first second third
  calc
    _ ≤ ∑' index : ℕ, ENNReal.ofReal (Real.exp (-(gamma / 8) * ((2 : ℝ) ^ index) ^ 2)) *
        (ENNReal.ofReal coef * (ENNReal.ofReal Wc * ENNReal.ofReal (((2 : ℝ) ^ index) ^ d) *
          ENNReal.ofReal (Plog * ((2 : ℝ) ^ index) ^ degree))) := by
      apply ENNReal.tsum_le_tsum
      intro index
      gcongr
      calc
        _ ≤ ∑' cells, A index cells * (ENNReal.ofReal Wc * ENNReal.ofReal (((2 : ℝ) ^ index) ^ d) *
            ENNReal.ofReal (Plog * ((2 : ℝ) ^ index) ^ degree)) := by
          apply ENNReal.tsum_le_tsum
          intro cells
          gcongr
          · exact countBound index
          · exact pieceSup index cells
        _ = (∑' cells, A index cells) * (ENNReal.ofReal Wc * ENNReal.ofReal (((2 : ℝ) ^ index) ^ d) *
            ENNReal.ofReal (Plog * ((2 : ℝ) ^ index) ^ degree)) := ENNReal.tsum_mul_right
        _ ≤ _ := by
          gcongr
          exact coefficient index
    _ = ∑' index : ℕ, ENNReal.ofReal (coef * Wc * Plog) *
        (ENNReal.ofReal (Real.exp (-(gamma / 8) * ((2 : ℝ) ^ index) ^ 2)) *
          ENNReal.ofReal (((2 : ℝ) ^ index) ^ (d + degree))) := by
      congr 1
      funext index
      exact reorganize_term (Real.exp_pos _).le coefNonneg WcNonneg PlogNonneg (by positivity) _ _
    _ = ENNReal.ofReal (coef * Wc * Plog) * ∑' index : ℕ,
        ENNReal.ofReal (Real.exp (-(gamma / 8) * ((2 : ℝ) ^ index) ^ 2)) *
          ENNReal.ofReal (((2 : ℝ) ^ index) ^ (d + degree)) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (coef * Wc * Plog) * ENNReal.ofReal Q := by
      gcongr
      exact dyadic_gaussian_sum_le gammaPositive (d + degree)
    _ = ENNReal.ofReal (coef * Wc * Plog * Q) := (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      calc
        coef * Wc * Plog * Q = coef * (Wc * Q * Plog) := by ring
        _ ≤ max 1 R ^ lines * (Wc * Q * Plog) := by gcongr
        _ = max 1 R ^ lines * (Wc * Q) * Plog := by ring

end PerSubset

/-- The sum over the input subsets. -/
theorem powerset_sum_le {α : Type*} (s : Finset α) {lines : ℕ} (card : s.card = lines)
    (F : Finset α → ℝ≥0∞) {Z : ℝ} (bound : ∀ V ∈ s.powerset, F V ≤ ENNReal.ofReal Z) :
    ∑ V ∈ s.powerset, F V ≤ ENNReal.ofReal ((2 : ℝ) ^ lines * Z) := by
  calc
    ∑ V ∈ s.powerset, F V ≤ ∑ _V ∈ s.powerset, ENNReal.ofReal Z := Finset.sum_le_sum bound
    _ = ENNReal.ofReal ((2 : ℝ) ^ lines * Z) := by
      rw [Finset.sum_const, Finset.card_powerset, card, nsmul_eq_mul,
        ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show (2 : ℝ) ^ lines = ((2 ^ lines : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]

/-- The scale facts read off the threshold `eps ≤ exp(-X)`. -/
theorem log_ge_of_le_exp {epsilon X : ℝ} (positive : 0 < epsilon) (lt : epsilon < 1)
    (small : epsilon ≤ Real.exp (-X)) : X ≤ |Real.log epsilon| := by
  have logNegative : Real.log epsilon < 0 := Real.log_neg positive lt
  have logSmall : Real.log epsilon ≤ -X := (Real.log_le_iff_le_exp positive).mpr small
  rw [abs_of_neg logNegative]
  linarith

/-- The per-piece rate splits off the speed-cap power. -/
theorem pieceRate_eq (d : ℕ) (C K epsilon width : ℝ) (c budget n good : ℕ) (S : ℝ) :
    pieceRate d C K epsilon width c budget n good S =
      (|Real.log epsilon| ^ (K * (1 + (budget : ℝ))) * (C * width ^ ((1 : ℝ) / 9)) ^ n *
        epsilon ^ (initialLinkUpsilon d * (good : ℝ))) * S ^ (c * (1 + budget)) := by
  unfold pieceRate
  ring

/-- The layer-width facts used by the lattice counts. -/
theorem width_facts {L ell : ℕ} {tau T : ℝ} (tauPositive : 0 < tau) (LOne : (1 : ℝ) ≤ (L : ℝ))
    (ellLe : (ell : ℝ) ≤ (L : ℝ)) (horizon : (L : ℝ) * tau ≤ T) :
    0 < T ∧ ((ell : ℝ) + 1) * tau ≤ 2 * T ∧ (ell : ℝ) * tau ≤ T ∧ ((ell : ℝ) - 1) * tau ≤ T := by
  have tauLe : tau ≤ (L : ℝ) * tau := le_mul_of_one_le_left tauPositive.le LOne
  have ellTau : (ell : ℝ) * tau ≤ (L : ℝ) * tau := mul_le_mul_of_nonneg_right ellLe tauPositive.le
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ## The core from the per-piece bound -/

/-- **The frozen package-level (14.28) core from the per-piece bound.** -/
theorem section14GainCore_of_pieceBound {d Gamma : ℕ} (hd : 1 ≤ d) {T beta R : ℝ}
    (positiveBeta : 0 < beta) (nonnegativeR : 0 ≤ R)
    (piece : Section14PieceBoundStatement d Gamma T beta) :
    Section14GainCoreStatement d Gamma T beta R := by
  obtain ⟨C₀, C₀Positive, c, L1₀, L1₀One, K₀, K₀Nonneg, eps₀, eps₀Positive, pieceBound⟩ := piece
  let W : ℝ := 10 * T + Real.sqrt (d : ℝ) + (d : ℝ) + 1
  let s : ℕ → ℕ := fun L => (1 + 20 * d) * (100 * d ^ 2) ^ L + 1
  let K₁ : ℕ → ℕ := fun L => 1 + (s L + 1) * (d + c + 1) + (d + c + 1) + (s L + 1) * d
  let X : ℕ → ℝ := fun L => max (max (4 * max 1 R) (8 / (beta / (100000 * (L : ℝ)))))
    (max (5 * W) (max (5 * ((d + c + 1 : ℕ) : ℝ)) ((Gamma : ℝ) + 4)))
  let L1 : ℕ := max L1₀ (Nat.ceil (beta / 100000))
  have L1₀Le : ∀ L : {L : ℕ // L1 ≤ L}, L1₀ ≤ L.1 := fun L => (le_max_left _ _).trans L.2
  let K : {L : ℕ // L1 ≤ L} → ℝ := fun L => K₀ ⟨L.1, L1₀Le L⟩ + (K₁ L.1 : ℝ)
  let eps1 : {L : ℕ // L1 ≤ L} → ℝ := fun L => min (eps₀ ⟨L.1, L1₀Le L⟩) (Real.exp (-(X L.1)))
  refine ⟨2 * max 1 R * C₀, by positivity, L1, le_max_of_le_left L1₀One, K,
    fun L => add_nonneg (K₀Nonneg _) (Nat.cast_nonneg _), eps1,
    fun L => lt_min (eps₀Positive _) (Real.exp_pos _), ?_⟩
  intro L p compatible layers sameGamma small horizon ell positive bounded f remainder measurableF
    measurableR solutionBound remainderBound M uniqueRoot connected hasAtom noLinks boundsEq atoms noTwo
    presentations width widthEq prefactor I _ pkg budget rhoBudget cardBudget nonThreeBudget
  -- the scales
  have epsPositive : 0 < p.epsilon := p.epsilon_positive
  have epsLtOne : p.epsilon < 1 := p.epsilon_lt_one
  set Λ : ℝ := |Real.log p.epsilon| with hΛ
  have largeX : X L.1 ≤ Λ := log_ge_of_le_exp epsPositive epsLtOne (small.trans (min_le_right _ _))
  have largeR : 4 * max 1 R ≤ Λ := (le_max_left _ _).trans ((le_max_left _ _).trans largeX)
  have largeGammaL : 8 / (beta / (100000 * (L.1 : ℝ))) ≤ Λ :=
    (le_max_right _ _).trans ((le_max_left _ _).trans largeX)
  have largeW : 5 * W ≤ Λ := (le_max_left _ _).trans ((le_max_right _ _).trans largeX)
  have largeD : 5 * ((d + c + 1 : ℕ) : ℝ) ≤ Λ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans largeX))
  have largeGamma4 : (p.Gamma : ℝ) + 4 ≤ Λ := by
    rw [sameGamma]
    exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans largeX))
  have logOne : 1 ≤ Λ := by
    have : (1 : ℝ) ≤ 4 * max 1 R := by have := le_max_left (1 : ℝ) R; linarith
    linarith
  -- the layer and the width
  have LOne : 1 ≤ L.1 := L1₀One.trans (L1₀Le L)
  have LCast : (p.L : ℝ) = (L.1 : ℝ) := by rw [layers]
  have tauPositive : (0 : ℝ) < (p.tau.1 : ℝ) := p.tau.2
  have LReal : (1 : ℝ) ≤ (L.1 : ℝ) := by exact_mod_cast LOne
  have ellReal : (ell : ℝ) ≤ (L.1 : ℝ) := by rw [← layers]; exact_mod_cast bounded
  have ellOne : (1 : ℝ) ≤ (ell : ℝ) := by exact_mod_cast positive
  have gammaPositive : 0 < beta / (100000 * (p.L : ℝ)) := by
    rw [LCast]; positivity
  have gammaSmall : beta / (100000 * (p.L : ℝ)) ≤ 1 := by
    rw [LCast, div_le_one (by positivity)]
    have ceil : beta / 100000 ≤ (L.1 : ℝ) := by
      have first := Nat.le_ceil (beta / 100000)
      have second : ((Nat.ceil (beta / 100000) : ℕ) : ℝ) ≤ (L.1 : ℝ) := by
        exact_mod_cast (le_max_right _ _).trans L.2
      linarith
    have : beta = 100000 * (beta / 100000) := by ring
    linarith
  have largeGamma : 8 / (beta / (100000 * (p.L : ℝ))) ≤ Λ := by rw [LCast]; exact largeGammaL
  -- the molecule
  have hi : M.data.layers.bounds.ellHi = ell := by rw [boundsEq]; rfl
  have lo : M.data.layers.bounds.ellLo = ell := by rw [boundsEq]; rfl
  have singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).1 = ell := by
    intro atom
    have member := Finset.mem_Icc.mp (M.data.layers.atomLayer atom).2
    omega
  have singleBounds : M.data.layers.bounds.ellLo = M.data.layers.bounds.ellHi := by rw [hi, lo]
  set n : ℕ := M.data.incidence.atomCount with hn
  set lines : ℕ := M.data.incidence.lineCount with hlines
  have linesLe : lines ≤ n + 1 := lineCount_le_atomCount_add_one M uniqueRoot connected
  have rhoLe : M.definition71Rho ≤ 5 * n + 3 := by
    have := definition71Rho_le_of_single_layer M singleBounds
    omega
  have cardLe : Fintype.card I ≤ n := by
    have card := card_le_atomCount pkg
    exact card
  have nonThreeLe : nonThreeAtoms pkg ≤ n := by
    have nonThree := nonThreeAtoms_le_atomCount pkg
    exact nonThree
  set b' : ℕ := min budget (5 * n + 3) with hb'
  have rhoB' : M.definition71Rho ≤ b' := le_min rhoBudget rhoLe
  have cardB' : Fintype.card I ≤ b' := le_min cardBudget (by omega)
  have nonThreeB' : nonThreeAtoms pkg ≤ b' := le_min nonThreeBudget (by omega)
  have budgetLe : b' ≤ budget := min_le_left _ _
  have budgetBound : 1 + b' ≤ 5 * (n + 1) := by have := min_le_right budget (5 * n + 3); omega
  have nAtoms : (n : ℝ) + 1 ≤ Λ ^ s L.1 := by
    have bound := atomCount_succ_le_log_pow p hd compatible positive bounded atoms largeGamma4
    rw [layers] at bound
    exact bound
  -- the numerical pieces
  set Plog : ℝ := Λ ^ (K₀ ⟨L.1, L1₀Le L⟩ * (1 + (b' : ℝ))) * (C₀ * (T / (L.1 : ℝ)) ^ ((1 : ℝ) / 9)) ^ n *
    p.epsilon ^ (initialLinkUpsilon d * (Fintype.card I : ℝ)) with hPlog
  obtain ⟨TPositive, first, ellTau, ellPrevTau⟩ := width_facts (L := L.1) tauPositive LReal ellReal horizon
  have WNonneg : 0 ≤ W := by positivity
  have PlogNonneg : 0 ≤ Plog := by
    have : 0 ≤ Λ ^ (K₀ ⟨L.1, L1₀Le L⟩ * (1 + (b' : ℝ))) := Real.rpow_nonneg (by positivity) _
    have : 0 ≤ p.epsilon ^ (initialLinkUpsilon d * (Fintype.card I : ℝ)) :=
      Real.rpow_nonneg epsPositive.le _
    have : 0 ≤ (T / (L.1 : ℝ)) ^ ((1 : ℝ) / 9) := Real.rpow_nonneg (by positivity) _
    positivity
  have restBound := rest_le_log_pow (R := R) (W := W) (c := c) (s := s L.1) logOne budgetBound nAtoms
    largeR gammaPositive largeGamma WNonneg largeW largeD
  -- the count conditions
  have second : |(M.data.layers.bounds.ellHi : ℝ) * (p.tau.1 : ℝ)| ≤ T := by
    rw [hi, abs_of_nonneg (by positivity)]
    exact ellTau
  have BdLo : (M.section14RootBoundary uniqueRoot connected hasAtom).data.layers.bounds.ellLo = ell := lo
  have third : |(((M.section14RootBoundary uniqueRoot connected hasAtom).data.layers.bounds.ellLo : ℝ) - 1) *
      (p.tau.val : ℝ)| ≤ T := by
    rw [BdLo, abs_of_nonneg (mul_nonneg (by linarith) tauPositive.le)]
    exact ellPrevTau
  have bottomCard : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.bottomEndEdges.card =
      lines :=
    ((M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.card_bottomEndEdges
      (M.section14RootBoundary uniqueRoot connected hasAtom).wellFormed.lineEndWellFormed).trans Identity.card
  -- every input subset, then the sum
  refine (singleRootClassMass_bolNorm_le_sum M uniqueRoot connected hasAtom
    (ActualNativeFreeSpine.canonicalSchedule (M.section14RootBoundary uniqueRoot connected hasAtom).wellFormed)
    (fun atom => M.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom atom (presentations atom))
    epsPositive p.tau measurableF measurableR (Boltzmann.layerBeta p.L beta ell)).trans ?_
  refine (powerset_sum_le _ bottomCard _ (fun V member =>
    subset_density_bolNorm_le M uniqueRoot connected hasAtom _ _ p.tau epsPositive epsLtOne.le gammaPositive
      gammaSmall nonnegativeR (ell - 1) (by omega) f remainder measurableF measurableR solutionBound
      remainderBound V (Finset.mem_powerset.mp member) _ ell singleLayer first second third PlogNonneg
      (c * (1 + b'))
      (fun S one q measurable gaussian support centers radius localized phase =>
        (pieceBound ⟨L.1, L1₀Le L⟩ p compatible layers sameGamma (small.trans (min_le_left _ _))
          horizon ell positive bounded M uniqueRoot connected hasAtom noLinks boundsEq atoms noTwo
          presentations width widthEq prefactor I pkg b' rhoB' cardB' nonThreeB' V
          (Finset.mem_powerset.mp member) S one q measurable gaussian support centers radius localized
          phase).trans
        (le_of_eq (congrArg ENNReal.ofReal (pieceRate_eq _ _ _ _ _ _ _ _ _ _)))) bottomCard)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have final := final_le (Λ := Λ) (R := R) (K₀ := K₀ ⟨L.1, L1₀Le L⟩) (w := (T / (L.1 : ℝ)) ^ ((1 : ℝ) / 9))
    (lines := lines) (n := n) (b' := b') (budget := budget) (K₁ := K₁ L.1)
    (υ := initialLinkUpsilon d * (Fintype.card I : ℝ)) logOne C₀Positive (K₀Nonneg _)
    (Real.rpow_nonneg (div_nonneg TPositive.le (by positivity)) _) epsPositive.le linesLe budgetLe
    (by positivity) restBound
  exact final

end

end Boltzmann.Estimates.Section14ChoiceTwoClassBolRate
