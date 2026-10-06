module

public import Boltzmann.Molecule.InitialLinkFactor
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-!
# The packing cardinality behind equation (5.80)

Fix a finite retained-label type `P` and a finite tail-label type `Q`.  For
positions `retained p` and `tail q`, this module defines the source's set

```text
K = {q in Q | there exists p in P with dist(retained p, tail q) <= epsilon}.
```

The multiplicity `3^d` is geometric, not a lattice-cube neighbor count.  If
the retained centers are pairwise at distance at least `epsilon`, the open
balls of radius `epsilon / 2` about them are disjoint.  When all centers in a
fiber are within `epsilon` of one fixed tail center, these small balls lie in
the ball of radius `3 * epsilon / 2`; comparing Euclidean volumes gives the
exact bound `3^d`.

Finite double counting then proves

```text
3 * upsilon * |P| <= |K|,    upsilon = 3^(-d-1).
```

The two geometric/combinatorial hypotheses are intentionally explicit.  In
the source, pairwise separation is available only on the nonzero support of
the external retained-particle nonoverlap indicator, while coverage follows
from the nonzero left product in (5.80).  This module does not yet bridge those
indicator products to the hypotheses below, prove the unconditional pointwise
indicator inequality (5.80), or prove Proposition 5.18.
-/

@[expose] public section

namespace Boltzmann.Estimates

open MeasureTheory Metric
open scoped ENNReal BigOperators Function

noncomputable section

set_option autoImplicit false

/-- The specialized tail-neighbor set `K` used in (5.80): all tail labels at
distance at most `epsilon` from at least one retained label. -/
noncomputable def retainedTailNeighborSet
    {d : ℕ} {P Q : Type*} [Fintype P] [Fintype Q]
    (retained : P → Boltzmann.Position d)
    (tail : Q → Boltzmann.Position d) (epsilon : ℝ) : Finset Q := by
  classical
  exact Finset.univ.filter fun q ↦
    ∃ p, dist (retained p) (tail q) ≤ epsilon

private noncomputable def retainedNeighborFiberSet
    {d : ℕ} {P Q : Type*} [Fintype P]
    (retained : P → Boltzmann.Position d)
    (tail : Q → Boltzmann.Position d) (epsilon : ℝ) (q : Q) :
    Finset P := by
  classical
  exact Finset.univ.filter fun p ↦
    dist (retained p) (tail q) ≤ epsilon

private theorem card_le_mul_retainedTailNeighborSet_card
    {d : ℕ} {P Q : Type*} [Fintype P] [Fintype Q]
    (retained : P → Boltzmann.Position d)
    (tail : Q → Boltzmann.Position d) (epsilon : ℝ)
    (multiplicity : ℕ)
    (hcovered : ∀ p, ∃ q, dist (retained p) (tail q) ≤ epsilon)
    (hfiber : ∀ q,
      (retainedNeighborFiberSet retained tail epsilon q).card ≤ multiplicity) :
    Fintype.card P ≤
      multiplicity * (retainedTailNeighborSet retained tail epsilon).card := by
  classical
  let chosen : P → Q := fun p ↦ Classical.choose (hcovered p)
  have hchosen : ∀ p, dist (retained p) (tail (chosen p)) ≤ epsilon :=
    fun p ↦ Classical.choose_spec (hcovered p)
  have hmaps :
      ((Finset.univ : Finset P) : Set P).MapsTo chosen
        (retainedTailNeighborSet retained tail epsilon : Set Q) := by
    intro p _hp
    simp only [retainedTailNeighborSet, Finset.coe_filter,
      Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨p, hchosen p⟩
  calc
    Fintype.card P =
        ∑ q ∈ retainedTailNeighborSet retained tail epsilon,
          (Finset.univ.filter fun p ↦ chosen p = q).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _q ∈ retainedTailNeighborSet retained tail epsilon,
        multiplicity := by
      apply Finset.sum_le_sum
      intro q _hq
      refine (Finset.card_le_card ?_).trans (hfiber q)
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        retainedNeighborFiberSet] at hp ⊢
      rw [← hp]
      exact hchosen p
    _ = (retainedTailNeighborSet retained tail epsilon).card *
        multiplicity := by simp
    _ = multiplicity *
        (retainedTailNeighborSet retained tail epsilon).card :=
      Nat.mul_comm _ _

/-- The exact `3^d` Euclidean packing bound used in the source's explanation
of (5.80).  This is a ball-volume comparison, not a lattice-cube count. -/
theorem fintype_card_le_three_pow_of_separated_and_near
    {d : ℕ} (_hd : 0 < d) {P : Type*} [Fintype P]
    (center : P → Boltzmann.Position d) {fixed : Boltzmann.Position d}
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hseparated : ∀ p q, p ≠ q → epsilon ≤ dist (center p) (center q))
    (hnear : ∀ p, dist (center p) fixed ≤ epsilon) :
    Fintype.card P ≤ 3 ^ d := by
  let delta : ℝ := epsilon / 2
  let outerRadius : ℝ := 3 * epsilon / 2
  have hdelta : 0 < delta := div_pos hepsilon (by norm_num)
  have houter : 0 < outerRadius := by
    dsimp [outerRadius]
    positivity
  set packedUnion :=
    ⋃ p ∈ (Finset.univ : Finset P), ball (center p) delta with hpackedUnion
  have hdisjoint :
      Set.Pairwise ((Finset.univ : Finset P) : Set P)
        (Disjoint on fun p ↦ ball (center p) delta) := by
    intro p _hp q _hq hpq
    apply ball_disjoint_ball
    change delta + delta ≤ dist (center p) (center q)
    calc
      delta + delta = epsilon := by simp [delta]
      _ ≤ dist (center p) (center q) := hseparated p q hpq
  have hunionSubset : packedUnion ⊆ ball fixed outerRadius := by
    rw [hpackedUnion]
    refine Set.iUnion₂_subset fun p _hp ↦ ?_
    apply ball_subset_ball'
    calc
      delta + dist (center p) fixed ≤ delta + epsilon :=
        add_le_add le_rfl (hnear p)
      _ = outerRadius := by simp [delta, outerRadius]; ring
  let mu : Measure (Boltzmann.Position d) := Measure.addHaar
  have hmeasure :
      (Fintype.card P : ℝ≥0∞) *
          ENNReal.ofReal (delta ^ d) * mu (ball 0 1) ≤
        ENNReal.ofReal (outerRadius ^ d) * mu (ball 0 1) := by
    calc
      (Fintype.card P : ℝ≥0∞) *
          ENNReal.ofReal (delta ^ d) * mu (ball 0 1) =
          mu packedUnion := by
        rw [hpackedUnion, measure_biUnion_finset hdisjoint
          (fun _p _hp ↦ measurableSet_ball)]
        simp only [mu.addHaar_ball_of_pos _ hdelta]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        rw [finrank_euclideanSpace_fin, Finset.card_univ]
      _ ≤ mu (ball fixed outerRadius) := measure_mono hunionSubset
      _ = ENNReal.ofReal (outerRadius ^ d) * mu (ball 0 1) := by
        simp only [mu.addHaar_ball_of_pos _ houter]
        rw [finrank_euclideanSpace_fin]
  have hcancel :
      (Fintype.card P : ℝ≥0∞) * ENNReal.ofReal (delta ^ d) ≤
        ENNReal.ofReal (outerRadius ^ d) :=
    (ENNReal.mul_le_mul_iff_left
      (measure_ball_pos mu (0 : Boltzmann.Position d) zero_lt_one).ne'
      measure_ball_lt_top.ne).1 hmeasure
  have hreal :
      (Fintype.card P : ℝ) * delta ^ d ≤ outerRadius ^ d := by
    have hnonneg : 0 ≤ delta ^ d := pow_nonneg hdelta.le _
    have htoReal :=
      ENNReal.toReal_le_of_le_ofReal (pow_nonneg houter.le _) hcancel
    simpa [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal hnonneg] using htoReal
  have hthree : (Fintype.card P : ℝ) ≤ (3 : ℝ) ^ d := by
    have hdeltaPow : 0 < delta ^ d := pow_pos hdelta _
    apply (mul_le_mul_iff_left₀ hdeltaPow).1
    calc
      (Fintype.card P : ℝ) * delta ^ d ≤ outerRadius ^ d := hreal
      _ = (3 : ℝ) ^ d * delta ^ d := by
        have hradius : outerRadius = delta * 3 := by
          simp [outerRadius, delta]
          ring
        rw [hradius, mul_pow]
        ring
  exact_mod_cast hthree

private theorem retainedNeighborFiberSet_card_le_three_pow
    {d : ℕ} (hd : 0 < d) {P Q : Type*} [Fintype P]
    (retained : P → Boltzmann.Position d)
    (tail : Q → Boltzmann.Position d) {epsilon : ℝ}
    (hepsilon : 0 < epsilon)
    (hseparated : ∀ p q, p ≠ q →
      epsilon ≤ dist (retained p) (retained q)) (q : Q) :
    (retainedNeighborFiberSet retained tail epsilon q).card ≤ 3 ^ d := by
  classical
  let fiber := {p : P // dist (retained p) (tail q) ≤ epsilon}
  have hfiber := fintype_card_le_three_pow_of_separated_and_near hd
    (P := fiber) (fun p ↦ retained p.1) hepsilon
    (fun p r hpr ↦ hseparated p.1 r.1 (fun h ↦ hpr (Subtype.ext h)))
    (fun p ↦ p.2)
  rw [retainedNeighborFiberSet, ← Fintype.card_subtype]
  exact hfiber

private theorem retained_card_le_three_pow_mul_neighborSet_card
    {d : ℕ} (hd : 0 < d) {P Q : Type*} [Fintype P] [Fintype Q]
    (retained : P → Boltzmann.Position d)
    (tail : Q → Boltzmann.Position d) {epsilon : ℝ}
    (hepsilon : 0 < epsilon)
    (hseparated : ∀ p q, p ≠ q →
      epsilon ≤ dist (retained p) (retained q))
    (hcovered : ∀ p, ∃ q, dist (retained p) (tail q) ≤ epsilon) :
    Fintype.card P ≤ 3 ^ d *
      (retainedTailNeighborSet retained tail epsilon).card := by
  apply card_le_mul_retainedTailNeighborSet_card retained tail epsilon
    (3 ^ d) hcovered
  exact retainedNeighborFiberSet_card_le_three_pow hd retained tail hepsilon
    hseparated

private theorem three_mul_initialLinkUpsilon_eq_inv_three_pow (d : ℕ) :
    3 * Boltzmann.Molecule.initialLinkUpsilon d =
      ((3 : ℝ) ^ d)⁻¹ := by
  rw [Boltzmann.Molecule.initialLinkUpsilon]
  calc
    (3 : ℝ) * (3 : ℝ) ^ (-(d : ℤ) - 1) =
        (3 : ℝ) ^ ((1 : ℤ) + (-(d : ℤ) - 1)) := by
      rw [zpow_add₀ (by norm_num), zpow_one]
    _ = (3 : ℝ) ^ (-(d : ℤ)) := by congr 1; omega
    _ = ((3 : ℝ) ^ d)⁻¹ := by rw [zpow_neg, zpow_natCast]

/-- The real-valued lower bound in the source's notation:
`|K| ≥ 3 * upsilon * |H1|`.

`hseparated` is the retained-particle nonoverlap support condition and
`hcovered` is the nonzero left-product condition.  They remain explicit until
the indicator-carrier bridge for (5.80) is formalized. -/
theorem three_mul_initialLinkUpsilon_mul_retained_card_le_neighborSet_card
    {d : ℕ} (hd : 0 < d) {P Q : Type*} [Fintype P] [Fintype Q]
    (retained : P → Boltzmann.Position d)
    (tail : Q → Boltzmann.Position d) {epsilon : ℝ}
    (hepsilon : 0 < epsilon)
    (hseparated : ∀ p q, p ≠ q →
      epsilon ≤ dist (retained p) (retained q))
    (hcovered : ∀ p, ∃ q, dist (retained p) (tail q) ≤ epsilon) :
    3 * Boltzmann.Molecule.initialLinkUpsilon d * Fintype.card P ≤
      (retainedTailNeighborSet retained tail epsilon).card := by
  let targetCount :=
    (retainedTailNeighborSet retained tail epsilon).card
  have hnat : Fintype.card P ≤ 3 ^ d * targetCount :=
    retained_card_le_three_pow_mul_neighborSet_card hd retained tail
      hepsilon hseparated hcovered
  have hcast : (Fintype.card P : ℝ) ≤ (3 : ℝ) ^ d * targetCount := by
    exact_mod_cast hnat
  rw [three_mul_initialLinkUpsilon_eq_inv_three_pow]
  exact (inv_mul_le_iff₀ (pow_pos (by norm_num) d)).2 hcast

end

end Boltzmann.Estimates
