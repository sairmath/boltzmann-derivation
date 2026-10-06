module

public import Boltzmann.Estimates.PairFactorization
public import Boltzmann.Estimates.Proposition518Equation580IntegratedCardinality

/-!
# Fixed-subset coordinate factorization toward equation (5.81)

Equation (5.80) on printed page 55 is regrouped into fixed subsets `K` of the
literal tail interval. The first-to-second-line estimate in (5.81) on printed
page 56 then factors each fixed-subset integral over the exact tail
nonoverlap domain. This module proves that coordinate step for the candidate
already defined in `Proposition518Equation580IntegratedCardinality`.

The literal paper set `K` is mapped to canonical `Fin n` coordinates by
`equation580TailLabelEquivFin`. Full nonoverlap implies nonoverlap on the
complement of those coordinates. For the upper bound, the selected-selected
and selected-complement nonoverlap constraints are deliberately discarded.
The product phase volume then splits into
one identical closed-neighbor-union mass for every selected coordinate and
the residual product-density integral on `D_(n - |K|)^epsilon`. The argument
is uniform at `K = empty` and `n = 0` and requires only measurability of the
supplied one-particle density.

This is a conditional factorization bound, not the local-mass estimate or the
printed third-line local estimate in (5.81). In particular, it neither proves
nor uses the displayed closed-union power bound and assumes no
`LatticeBallsCover`. It does not construct the cardinality majorant `B`, use
the `A0` or `B0` initial-data bounds, split the Boltzmann--Grad activity,
cancel the partition function, or connect to the factorial tail in (5.82).
It does not identify the complete equation-(5.79) integrand, construct a
Penrose or cumulant factor, prove Proposition 5.18, or give a zero-time rate.
The candidate's closed `<=` convention is retained; it does not resolve the
source's contact-branch or `z`-versus-spatial-position notation ambiguity.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Molecule Boltzmann.Statistical MeasureTheory Metric
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false

private def FiniteNonoverlap {d : ℕ} {ι : Type*}
    (epsilon : ℝ) (z : ι → Boltzmann.PhasePoint d) : Prop :=
  ∀ i j, i ≠ j →
    epsilon ≤ dist (Boltzmann.position (z i)) (Boltzmann.position (z j))

private def finiteNonoverlapSet (d : ℕ) (ι : Type*)
    (epsilon : ℝ) : Set (ι → Boltzmann.PhasePoint d) :=
  {z | FiniteNonoverlap epsilon z}

private theorem measurableSet_finiteNonoverlapSet
    (d : ℕ) (ι : Type*) [Fintype ι] (epsilon : ℝ) :
    MeasurableSet (finiteNonoverlapSet d ι epsilon) := by
  unfold finiteNonoverlapSet FiniteNonoverlap Boltzmann.position
  measurability

private theorem finiteNonoverlap_restrict
    {d n : ℕ} {epsilon : ℝ} {z : Boltzmann.Configuration d n}
    (hz : Boltzmann.Nonoverlap epsilon z) (S : Finset (Fin n)) :
    FiniteNonoverlap epsilon
      (fun i : {i : Fin n // i ∉ S} ↦ z i.1) := by
  intro i j hij
  apply hz i.1 j.1
  intro h
  apply hij
  exact Subtype.ext h

private theorem finiteNonoverlap_iff_nonoverlap_reindex
    {d : ℕ} {ι : Type*} [Fintype ι] {epsilon : ℝ}
    (z : ι → Boltzmann.PhasePoint d) :
    FiniteNonoverlap epsilon z ↔
      Boltzmann.Nonoverlap epsilon
        ((MeasurableEquiv.arrowCongr'
          (Fintype.equivFin ι)
          (MeasurableEquiv.refl (Boltzmann.PhasePoint d))) z) := by
  constructor
  · intro h i j hij
    exact h ((Fintype.equivFin ι).symm i)
      ((Fintype.equivFin ι).symm j)
      ((Fintype.equivFin ι).symm.injective.ne hij)
  · intro h i j hij
    simpa [MeasurableEquiv.arrowCongr'] using
      h (Fintype.equivFin ι i) (Fintype.equivFin ι j)
      ((Fintype.equivFin ι).injective.ne hij)

private theorem lintegral_finiteNonoverlap_prod_eq
    {d : ℕ} {ι : Type*} [Fintype ι] (epsilon : ℝ)
    {f₀ : Boltzmann.PhasePoint d → ℝ≥0∞} (hf₀ : Measurable f₀) :
    (∫⁻ z : ι → Boltzmann.PhasePoint d in
        finiteNonoverlapSet d ι epsilon,
      ∏ i, f₀ (z i) ∂volume) =
      ∫⁻ z : Boltzmann.Configuration d (Fintype.card ι) in
        Boltzmann.nonoverlapSet d (Fintype.card ι) epsilon,
        productDensity f₀ z ∂volume := by
  let reindex := MeasurableEquiv.arrowCongr'
    (Fintype.equivFin ι)
    (MeasurableEquiv.refl (Boltzmann.PhasePoint d))
  have hmp : MeasurePreserving reindex :=
    volume_preserving_arrowCongr'
      (Fintype.equivFin ι)
      (MeasurableEquiv.refl (Boltzmann.PhasePoint d))
      (MeasurePreserving.id _)
  have htarget : Measurable fun
      z : Boltzmann.Configuration d (Fintype.card ι) ↦
        (Boltzmann.nonoverlapSet d (Fintype.card ι) epsilon).indicator
          (productDensity f₀) z :=
    (measurable_productDensity hf₀).indicator
      (Boltzmann.measurableSet_nonoverlapSet
        d (Fintype.card ι) epsilon)
  rw [← lintegral_indicator (measurableSet_finiteNonoverlapSet d ι epsilon),
    ← lintegral_indicator
      (Boltzmann.measurableSet_nonoverlapSet
        d (Fintype.card ι) epsilon),
    ← hmp.lintegral_comp htarget]
  apply lintegral_congr
  intro z
  have hprod : productDensity f₀ (reindex z) = ∏ i, f₀ (z i) := by
    unfold productDensity reindex
    simpa [MeasurableEquiv.arrowCongr'] using
      (Equiv.prod_comp (Fintype.equivFin ι).symm fun i ↦ f₀ (z i))
  by_cases hz : FiniteNonoverlap epsilon z
  · rw [Set.indicator_of_mem hz]
    rw [Set.indicator_of_mem
      ((finiteNonoverlap_iff_nonoverlap_reindex z).mp hz)]
    exact hprod.symm
  · have hz' : reindex z ∉
        Boltzmann.nonoverlapSet d (Fintype.card ι) epsilon := by
      exact fun h ↦ hz ((finiteNonoverlap_iff_nonoverlap_reindex z).mpr h)
    have hzm : z ∉ finiteNonoverlapSet d ι epsilon := hz
    simp [hzm, hz']

private theorem lintegral_selected_close_nonoverlap_le
    {d n : ℕ} (epsilon : ℝ) (S : Finset (Fin n))
    {A : Set (Boltzmann.PhasePoint d)} (hA : MeasurableSet A)
    {f₀ : Boltzmann.PhasePoint d → ℝ≥0∞} (hf₀ : Measurable f₀) :
    (∫⁻ z : Boltzmann.Configuration d n in
        Boltzmann.nonoverlapSet d n epsilon,
      (∏ i ∈ S, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (z i)) *
        productDensity f₀ z ∂volume) ≤
      (∫⁻ w : Boltzmann.PhasePoint d in A, f₀ w ∂volume) ^ S.card *
        ∫⁻ y : Boltzmann.Configuration d (n - S.card) in
          Boltzmann.nonoverlapSet d (n - S.card) epsilon,
          productDensity f₀ y ∂volume := by
  classical
  let p : Fin n → Prop := fun i ↦ i ∉ S
  let g : Boltzmann.PhasePoint d → ℝ≥0∞ := A.indicator f₀
  let F : (Subtype p → Boltzmann.PhasePoint d) → ℝ≥0∞ :=
    (finiteNonoverlapSet d (Subtype p) epsilon).indicator
      (fun y ↦ ∏ i, f₀ (y i))
  have hg : Measurable g := hf₀.indicator hA
  have hF : Measurable F :=
    (measurable_pi_prod hf₀).indicator
      (measurableSet_finiteNonoverlapSet d (Subtype p) epsilon)
  have hpoint : ∀ z : Boltzmann.Configuration d n,
      (Boltzmann.nonoverlapSet d n epsilon).indicator
          (fun z ↦
            (∏ i ∈ S, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (z i)) *
              productDensity f₀ z) z ≤
        F (fun i : Subtype p ↦ z i.1) *
          ∏ i : {i : Fin n // ¬ p i}, g (z i.1) := by
    intro z
    by_cases hz : Boltzmann.Nonoverlap epsilon z
    · have hzmem : z ∈ Boltzmann.nonoverlapSet d n epsilon := hz
      have hzcomp : FiniteNonoverlap epsilon
          (fun i : Subtype p ↦ z i.1) := by
        simpa [p] using finiteNonoverlap_restrict hz S
      have hselected :
          (∏ i ∈ S, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (z i)) *
              ∏ i ∈ S, f₀ (z i) =
            ∏ i ∈ S, g (z i) := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i hi
        by_cases hiz : z i ∈ A
        · simp [g, hiz]
        · simp [g, hiz]
      have hfull :
          (∏ i ∈ S, f₀ (z i)) *
              ∏ i ∈ Sᶜ, f₀ (z i) = productDensity f₀ z := by
        simpa [productDensity] using
          (Finset.prod_mul_prod_compl S (fun i ↦ f₀ (z i)))
      have hselSubtype :
          (∏ i : {i : Fin n // ¬ p i}, g (z i.1)) =
            ∏ i ∈ S, g (z i) := by
        rw [Finset.prod_subtype S]
        intro i
        simp [p]
      have hcompSubtype :
          (∏ i : Subtype p, f₀ (z i.1)) =
            ∏ i ∈ Sᶜ, f₀ (z i) := by
        rw [Finset.prod_subtype Sᶜ]
        intro i
        simp
      rw [Set.indicator_of_mem hzmem]
      rw [show F (fun i : Subtype p ↦ z i.1) =
          ∏ i : Subtype p, f₀ (z i.1) by
        exact Set.indicator_of_mem hzcomp _]
      rw [hselSubtype, hcompSubtype]
      rw [← hfull]
      calc
        (∏ i ∈ S, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (z i)) *
              ((∏ i ∈ S, f₀ (z i)) * ∏ i ∈ Sᶜ, f₀ (z i)) =
            ((∏ i ∈ S,
                A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (z i)) *
              ∏ i ∈ S, f₀ (z i)) *
                ∏ i ∈ Sᶜ, f₀ (z i) := by ac_rfl
        _ = (∏ i ∈ S, g (z i)) * ∏ i ∈ Sᶜ, f₀ (z i) := by
          rw [hselected]
        _ ≤ (∏ i ∈ Sᶜ, f₀ (z i)) * ∏ i ∈ S, g (z i) := by
          rw [mul_comm]
    · have hzmem : z ∉ Boltzmann.nonoverlapSet d n epsilon := hz
      simp [hzmem]
  rw [← lintegral_indicator
    (Boltzmann.measurableSet_nonoverlapSet d n epsilon)]
  calc
    (∫⁻ z : Boltzmann.Configuration d n,
        (Boltzmann.nonoverlapSet d n epsilon).indicator
          (fun z ↦
            (∏ i ∈ S,
              A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (z i)) *
              productDensity f₀ z) z ∂volume) ≤
        ∫⁻ z : Boltzmann.Configuration d n,
          F (fun i : Subtype p ↦ z i.1) *
            ∏ i : {i : Fin n // ¬ p i}, g (z i.1) ∂volume :=
      lintegral_mono hpoint
    _ = (∫⁻ y : Subtype p → Boltzmann.PhasePoint d, F y ∂volume) *
        (∫⁻ w : Boltzmann.PhasePoint d, g w ∂volume) ^
          Fintype.card {i : Fin n // ¬ p i} :=
      lintegral_split_prod_mul p hF hg
    _ = (∫⁻ y : Subtype p → Boltzmann.PhasePoint d in
          finiteNonoverlapSet d (Subtype p) epsilon,
          ∏ i, f₀ (y i) ∂volume) *
        (∫⁻ w : Boltzmann.PhasePoint d in A, f₀ w ∂volume) ^
          Fintype.card {i : Fin n // ¬ p i} := by
      rw [← lintegral_indicator
        (measurableSet_finiteNonoverlapSet d (Subtype p) epsilon),
        ← lintegral_indicator hA]
    _ = (∫⁻ y : Boltzmann.Configuration d
          (Fintype.card (Subtype p)) in
          Boltzmann.nonoverlapSet d (Fintype.card (Subtype p)) epsilon,
          productDensity f₀ y ∂volume) *
        (∫⁻ w : Boltzmann.PhasePoint d in A, f₀ w ∂volume) ^
          Fintype.card {i : Fin n // ¬ p i} := by
      rw [lintegral_finiteNonoverlap_prod_eq epsilon hf₀]
    _ = (∫⁻ w : Boltzmann.PhasePoint d in A, f₀ w ∂volume) ^ S.card *
        ∫⁻ y : Boltzmann.Configuration d (n - S.card) in
          Boltzmann.nonoverlapSet d (n - S.card) epsilon,
          productDensity f₀ y ∂volume := by
      have hselectedCard :
          Fintype.card {i : Fin n // ¬ p i} = S.card := by
        rw [Fintype.card_subtype]
        simp [p]
      have hcomplementCard : Fintype.card (Subtype p) = n - S.card := by
        simpa only [p, Fintype.card_coe, Fintype.card_fin] using
          (Fintype.card_subtype_compl (fun i : Fin n ↦ i ∈ S))
      rw [hselectedCard, hcomplementCard, mul_comm]

/-- The fixed-subset equation-(5.80) integral is bounded by one
closed-neighbor-union mass for each selected tail coordinate, times the exact
residual nonoverlap-sector integral. -/
theorem equation580PaperCandidateSubsetIntegral_le_closeUnion_pow_mul_residual
    {d s n : ℕ} (H1 : PaperLabelSubset s) (z : PaperConfiguration d s)
    (epsilon : ℝ) (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞)
    (hf₀ : Measurable f₀) (K : Finset (Equation580TailLabel s n)) :
    equation580PaperCandidateSubsetIntegral H1 z epsilon f₀ K ≤
      (∫⁻ w : Boltzmann.PhasePoint d in
          ⋃ retainedLabel : Equation580RetainedLabel H1,
            {w : Boltzmann.PhasePoint d |
              dist (Boltzmann.position w)
                (Boltzmann.position
                  (restrictPaperConfiguration H1 z retainedLabel)) ≤ epsilon},
        f₀ w ∂volume) ^ K.card *
        ∫⁻ y : Boltzmann.Configuration d (n - K.card) in
          Boltzmann.nonoverlapSet d (n - K.card) epsilon,
          productDensity f₀ y ∂volume := by
  classical
  let A : Set (Boltzmann.PhasePoint d) :=
    ⋃ retainedLabel : Equation580RetainedLabel H1,
      {w : Boltzmann.PhasePoint d |
        dist (Boltzmann.position w)
          (Boltzmann.position
            (restrictPaperConfiguration H1 z retainedLabel)) ≤ epsilon}
  let S : Finset (Fin n) :=
    K.map (equation580TailLabelEquivFin s n).toEmbedding
  have hA : MeasurableSet A := by
    apply MeasurableSet.iUnion
    intro retainedLabel
    unfold Boltzmann.position
    measurability
  have hScard : S.card = K.card := by
    simp [S]
  have hproduct : ∀ zTail : Boltzmann.Configuration d n,
      (∏ tailLabel ∈ K,
        if ∃ retainedLabel : Equation580RetainedLabel H1,
            dist
                (Boltzmann.position
                  (zTail (equation580TailLabelEquivFin s n tailLabel)))
                (Boltzmann.position
                  (restrictPaperConfiguration H1 z retainedLabel)) ≤ epsilon
        then (1 : ℝ≥0∞) else 0) =
      ∏ i ∈ S, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (zTail i) := by
    intro zTail
    rw [show S = K.map
      (equation580TailLabelEquivFin s n).toEmbedding from rfl,
      Finset.prod_map]
    apply Finset.prod_congr rfl
    intro tailLabel htailLabel
    by_cases hclose :
        ∃ retainedLabel : Equation580RetainedLabel H1,
          dist
              (Boltzmann.position
                (zTail (equation580TailLabelEquivFin s n tailLabel)))
              (Boltzmann.position
                (restrictPaperConfiguration H1 z retainedLabel)) ≤ epsilon
    · simp [A, hclose]
    · simp [A, hclose]
  unfold equation580PaperCandidateSubsetIntegral
  calc
    (∫⁻ zTail : Boltzmann.Configuration d n in
        Boltzmann.nonoverlapSet d n epsilon,
      (∏ tailLabel ∈ K,
        if ∃ retainedLabel : Equation580RetainedLabel H1,
            dist
                (Boltzmann.position
                  (zTail (equation580TailLabelEquivFin s n tailLabel)))
                (Boltzmann.position
                  (restrictPaperConfiguration H1 z retainedLabel)) ≤ epsilon
        then (1 : ℝ≥0∞) else 0) * productDensity f₀ zTail ∂volume) =
        ∫⁻ zTail : Boltzmann.Configuration d n in
          Boltzmann.nonoverlapSet d n epsilon,
          (∏ i ∈ S,
            A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (zTail i)) *
              productDensity f₀ zTail ∂volume := by
      apply lintegral_congr
      intro zTail
      rw [hproduct]
    _ ≤ (∫⁻ w : Boltzmann.PhasePoint d in A, f₀ w ∂volume) ^ S.card *
        ∫⁻ y : Boltzmann.Configuration d (n - S.card) in
          Boltzmann.nonoverlapSet d (n - S.card) epsilon,
          productDensity f₀ y ∂volume :=
      lintegral_selected_close_nonoverlap_le epsilon S hA hf₀
    _ = (∫⁻ w : Boltzmann.PhasePoint d in
          ⋃ retainedLabel : Equation580RetainedLabel H1,
            {w : Boltzmann.PhasePoint d |
              dist (Boltzmann.position w)
                (Boltzmann.position
                  (restrictPaperConfiguration H1 z retainedLabel)) ≤ epsilon},
        f₀ w ∂volume) ^ K.card *
        ∫⁻ y : Boltzmann.Configuration d (n - K.card) in
          Boltzmann.nonoverlapSet d (n - K.card) epsilon,
          productDensity f₀ y ∂volume := by
      rw [hScard]

end

end Boltzmann.Estimates
