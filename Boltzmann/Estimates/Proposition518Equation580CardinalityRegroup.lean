module

public import Boltzmann.Estimates.Proposition518Equation580Pointwise

/-!
# Cardinality slices of the candidate sum in equation (5.80)

On printed page 55, equation (5.80) sums over subsets
`K subset [s+1:s+n]` satisfying the real-valued cutoff
`3 * upsilon * |H1| <= |K|`.  The candidate sum already frozen in
`Proposition518Equation580Pointwise` keeps that literal powerset, cutoff, and
non-strict interaction product.  This module partitions the same finite sum
exactly by `m = |K|` and exposes the resulting `powersetCard m` slices.

The second theorem is an abstract finite-sum consumer.  If a later caller
supplies a common bound `B m` for every admissible candidate product of
cardinality `m`, then the corresponding slice costs exactly
`n.choose m * B m`.  The bound `B` is not constructed here.

These are finite-combinatorial representation and majorization lemmas only.
They do not define or identify an equation-(5.79) integrand, exchange a sum
with an integral, prove measurability or a local-mass estimate, split the
Boltzmann--Grad activity, cancel the partition function, connect to the
factorial tail in (5.82), or prove Proposition 5.18.  The spatial-position
interpretation and the source's `z` notation ambiguity are unchanged.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Molecule Boltzmann.Statistical Metric
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false

private theorem sum_filter_powerset_eq_sum_powersetCard
    {Q M : Type*} [Fintype Q] [AddCommMonoid M]
    (p : ℕ → Prop) [DecidablePred p] (F : Finset Q → M) :
    ∑ K ∈ ((Finset.univ : Finset Q).powerset.filter fun K ↦ p K.card), F K =
      ∑ m ∈ (Finset.range (Fintype.card Q + 1)).filter p,
        ∑ K ∈ Finset.powersetCard m (Finset.univ : Finset Q), F K := by
  classical
  trans
    ∑ m ∈ (Finset.range (Fintype.card Q + 1)).filter p,
      ∑ K ∈ ((Finset.univ : Finset Q).powerset.filter fun K ↦ p K.card) with
          K.card = m, F K
  · refine (Finset.sum_fiberwise_of_maps_to ?_ F).symm
    intro K hK
    have hK' := Finset.mem_filter.mp hK
    have hsubset := Finset.mem_powerset.mp hK'.1
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.card_le_card hsubset)), hK'.2⟩
  · apply Finset.sum_congr rfl
    intro m hm
    have hp : p m := (Finset.mem_filter.mp hm).2
    apply Finset.sum_congr
    · ext K
      constructor
      · intro hK
        have hK' := Finset.mem_filter.mp hK
        have hK'' := Finset.mem_filter.mp hK'.1
        exact Finset.mem_powersetCard.mpr
          ⟨Finset.mem_powerset.mp hK''.1, hK'.2⟩
      · intro hK
        have hK' := Finset.mem_powersetCard.mp hK
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr hK'.1, hK'.2 ▸ hp⟩,
            hK'.2⟩
    · intro K _hK
      rfl

private theorem sum_filter_powerset_le_sum_choose
    {Q : Type*} [Fintype Q]
    (p : ℕ → Prop) [DecidablePred p]
    (F : Finset Q → ℝ≥0∞) (B : ℕ → ℝ≥0∞)
    (hF : ∀ K ∈ (Finset.univ : Finset Q).powerset,
      p K.card → F K ≤ B K.card) :
    ∑ K ∈ ((Finset.univ : Finset Q).powerset.filter fun K ↦ p K.card), F K ≤
      ∑ m ∈ (Finset.range (Fintype.card Q + 1)).filter p,
        (Fintype.card Q).choose m * B m := by
  classical
  rw [sum_filter_powerset_eq_sum_powersetCard p F]
  apply Finset.sum_le_sum
  intro m hm
  calc
    ∑ K ∈ Finset.powersetCard m (Finset.univ : Finset Q), F K ≤
        ∑ _K ∈ Finset.powersetCard m (Finset.univ : Finset Q), B m := by
      apply Finset.sum_le_sum
      intro K hK
      have hmem := Finset.mem_powersetCard.mp hK
      simpa [hmem.2] using
        (hF K (Finset.mem_powerset.mpr hmem.1) (by
          rw [hmem.2]
          exact (Finset.mem_filter.mp hm).2))
    _ = (Fintype.card Q).choose m * B m := by
      rw [Finset.sum_const, Finset.card_powersetCard]
      simp [nsmul_eq_mul]

/-- Exact partition of the literal candidate sum in equation (5.80) by the
natural cardinality `m = |K|`.  The real cutoff and every non-strict
interaction factor are unchanged. -/
theorem equation580PaperCandidateSubsetSum_eq_cardinalitySlices
    {d s n : ℕ} (H1 : PaperLabelSubset s) (z : PaperConfiguration d s)
    (zTail : Boltzmann.Configuration d n) (epsilon : ℝ) :
    equation580PaperCandidateSubsetSum H1 z zTail epsilon =
      ∑ m ∈ (Finset.range (n + 1)).filter (fun m : ℕ ↦
          3 * Boltzmann.Molecule.initialLinkUpsilon d *
              (H1.1.card : ℝ) ≤ (m : ℝ)),
        ∑ K ∈ Finset.powersetCard m
            (Finset.univ : Finset (Equation580TailLabel s n)),
          ∏ tailLabel ∈ K,
            if ∃ retainedLabel : Equation580RetainedLabel H1,
                dist
                    (Boltzmann.position
                      (zTail
                        (equation580TailLabelEquivFin s n tailLabel)))
                    (Boltzmann.position
                      (restrictPaperConfiguration H1 z retainedLabel)) ≤
                  epsilon
            then (1 : ℝ≥0∞) else 0 := by
  classical
  rw [equation580PaperCandidateSubsetSum_eq]
  have hcard : Fintype.card (Equation580TailLabel s n) = n :=
    (Fintype.card_congr (equation580TailLabelEquivFin s n)).trans
      (Fintype.card_fin n)
  simpa only [hcard] using
    (sum_filter_powerset_eq_sum_powersetCard
      (Q := Equation580TailLabel s n)
      (p := fun m ↦
        3 * Boltzmann.Molecule.initialLinkUpsilon d *
            (H1.1.card : ℝ) ≤ (m : ℝ))
      (F := fun K ↦
        ∏ tailLabel ∈ K,
          if ∃ retainedLabel : Equation580RetainedLabel H1,
              dist
                  (Boltzmann.position
                    (zTail
                      (equation580TailLabelEquivFin s n tailLabel)))
                  (Boltzmann.position
                    (restrictPaperConfiguration H1 z retainedLabel)) ≤
                epsilon
          then (1 : ℝ≥0∞) else 0))

/-- A cardinality-dependent majorant for every admissible candidate product
bounds the complete equation-(5.80) candidate by the exact binomially
weighted sum of those majorants. -/
theorem equation580PaperCandidateSubsetSum_le_cardinalityMajorant
    {d s n : ℕ} (H1 : PaperLabelSubset s) (z : PaperConfiguration d s)
    (zTail : Boltzmann.Configuration d n) (epsilon : ℝ)
    (B : ℕ → ℝ≥0∞)
    (hmajorant :
      ∀ K ∈
          (Finset.univ : Finset (Equation580TailLabel s n)).powerset,
        3 * Boltzmann.Molecule.initialLinkUpsilon d *
              (H1.1.card : ℝ) ≤ (K.card : ℝ) →
          (∏ tailLabel ∈ K,
            if ∃ retainedLabel : Equation580RetainedLabel H1,
                dist
                    (Boltzmann.position
                      (zTail
                        (equation580TailLabelEquivFin s n tailLabel)))
                    (Boltzmann.position
                      (restrictPaperConfiguration H1 z retainedLabel)) ≤
                  epsilon
            then (1 : ℝ≥0∞) else 0) ≤ B K.card) :
    equation580PaperCandidateSubsetSum H1 z zTail epsilon ≤
      ∑ m ∈ (Finset.range (n + 1)).filter (fun m : ℕ ↦
          3 * Boltzmann.Molecule.initialLinkUpsilon d *
              (H1.1.card : ℝ) ≤ (m : ℝ)),
        (n.choose m : ℝ≥0∞) * B m := by
  classical
  rw [equation580PaperCandidateSubsetSum_eq]
  have hcard : Fintype.card (Equation580TailLabel s n) = n :=
    (Fintype.card_congr (equation580TailLabelEquivFin s n)).trans
      (Fintype.card_fin n)
  simpa only [hcard] using
    (sum_filter_powerset_le_sum_choose
      (Q := Equation580TailLabel s n)
      (p := fun m ↦
        3 * Boltzmann.Molecule.initialLinkUpsilon d *
            (H1.1.card : ℝ) ≤ (m : ℝ))
      (F := fun K ↦
        ∏ tailLabel ∈ K,
          if ∃ retainedLabel : Equation580RetainedLabel H1,
              dist
                  (Boltzmann.position
                    (zTail
                      (equation580TailLabelEquivFin s n tailLabel)))
                  (Boltzmann.position
                    (restrictPaperConfiguration H1 z retainedLabel)) ≤
                epsilon
          then (1 : ℝ≥0∞) else 0)
      B hmajorant)

end

end Boltzmann.Estimates
