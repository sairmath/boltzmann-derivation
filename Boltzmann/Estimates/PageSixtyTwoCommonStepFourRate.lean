module

public import Boltzmann.Molecule.CumulantFormula

/-!
# Representation-independent page-62 Step-4 binomial majorant

## Source map and exact carriers

Proposition 6.2, equation (6.3), on printed page 61 supplies the nonempty
cumulant exponent with its cardinality gain.  Step 4 on printed page 62 sums
those nonempty-subset terms.  The theorem below is the exact finite binomial
majorant used for that sum; it does not assert the analytic estimate or a
small-epsilon threshold.

The left side retains the literal PaperLabelSubset carrier, its nonempty
filter, the PaperParticleLabel complement subtype, the complement Fintype
cardinality, ENNReal.ofReal, and the real-rpow exponent
base + gain * H.card.  The proof enlarges the nonempty sum to the full
powerset and applies the finite binomial identity.  It derives no termwise
fact from an aggregate inequality.

The public theorem keeps its existing fully qualified name, signature, and
proof body.  Its two private helpers move here.  The complement-card helper
uses an explicit local equivalence on the same paper-label carrier instead of
importing the legacy page-62 module.  The sole lexical import is the direct
owner of the paper-label carriers and equivalences.

## Nonclaims

This module is independent of both main-estimate context representations.  It
constructs no context, parameter hierarchy, epsilon threshold, rate
allocation, Formulae package, high-dimensional estimate, uniform-time
statement, or Theorem 1 conclusion.  It supplies no reverse representation
map and imports no legacy page-62 rate module.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Molecule
open scoped BigOperators ENNReal NNReal

noncomputable section

private theorem paperComplementSubtype_card {s : ℕ}
    (H : PaperLabelSubset s) :
    Fintype.card {label : PaperParticleLabel s // label.1 ∉ H.1} =
      s - H.1.card := by
  classical
  let e : {label : PaperParticleLabel s // label.1 ∈ H.1} ≃
      {n : ℕ // n ∈ H.1} :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun n ↦
        ⟨⟨n.1, (Finset.mem_powerset.mp H.2) n.2⟩, n.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_subtype_compl
    (fun label : PaperParticleLabel s ↦ label.1 ∈ H.1)]
  rw [Fintype.card_congr (paperParticleLabelEquivFin s),
    Fintype.card_fin,
    Fintype.card_congr e]
  rw [Fintype.card_coe]

private theorem ofReal_epsilon_rpow_card_factorization
    {epsilon base gain : ℝ} (hepsilon : 0 < epsilon) (k : ℕ) :
    ENNReal.ofReal (epsilon ^ (base + gain * (k : ℝ))) =
      ENNReal.ofReal (epsilon ^ base) *
        ENNReal.ofReal (epsilon ^ gain) ^ k := by
  rw [Real.rpow_add hepsilon,
    ENNReal.ofReal_mul (Real.rpow_nonneg hepsilon.le base),
    Real.rpow_mul hepsilon.le,
    Real.rpow_natCast]
  rw [ENNReal.ofReal_pow (Real.rpow_nonneg hepsilon.le gain) k]

/-- The binomial majorant for the nonempty-subset sum in printed page 62,
Step 4.  The left side preserves the paper's cardinality gain and exact
complementary-label mass power. -/
theorem stepFourNonemptySubsetSum_le_binomial
    {s : ℕ} {epsilon base gain : ℝ} (hepsilon : 0 < epsilon)
    (massBound : ℝ≥0∞) :
    (∑ H ∈ Finset.univ.filter
        (fun H : PaperLabelSubset s ↦ H.1.Nonempty),
      ENNReal.ofReal
          (epsilon ^ (base + gain * (H.1.card : ℝ))) *
        massBound ^ Fintype.card
          {label : PaperParticleLabel s // label.1 ∉ H.1}) ≤
      ENNReal.ofReal (epsilon ^ base) *
        (massBound + ENNReal.ofReal (epsilon ^ gain)) ^ s := by
  classical
  let labels : Finset ℕ := paperParticleLabelSet s
  let x : ℝ≥0∞ := ENNReal.ofReal (epsilon ^ gain)
  have hlabelsCard : labels.card = s := by
    simp [labels, paperParticleLabelSet]
  have hsubset :
      Finset.univ.filter
          (fun H : PaperLabelSubset s ↦ H.1.Nonempty) ⊆
        Finset.univ := Finset.filter_subset _ _
  calc
    (∑ H ∈ Finset.univ.filter
        (fun H : PaperLabelSubset s ↦ H.1.Nonempty),
      ENNReal.ofReal
          (epsilon ^ (base + gain * (H.1.card : ℝ))) *
        massBound ^ Fintype.card
          {label : PaperParticleLabel s // label.1 ∉ H.1}) ≤
        ∑ H : PaperLabelSubset s,
          ENNReal.ofReal
              (epsilon ^ (base + gain * (H.1.card : ℝ))) *
            massBound ^ Fintype.card
              {label : PaperParticleLabel s // label.1 ∉ H.1} := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hsubset
        (fun _ _ _ ↦ bot_le)
    _ = ∑ H : PaperLabelSubset s,
          ENNReal.ofReal (epsilon ^ base) *
            (x ^ H.1.card * massBound ^ (s - H.1.card)) := by
      refine Finset.sum_congr rfl fun H _ ↦ ?_
      rw [ofReal_epsilon_rpow_card_factorization hepsilon,
        paperComplementSubtype_card H]
      simp only [x, mul_assoc]
    _ = ∑ H ∈ labels.powerset,
          ENNReal.ofReal (epsilon ^ base) *
            (x ^ H.card * massBound ^ (labels \ H).card) := by
      calc
        _ = ∑ H ∈ labels.powerset,
              ENNReal.ofReal (epsilon ^ base) *
                (x ^ H.card * massBound ^ (s - H.card)) :=
          (Finset.sum_subtype
            (p := fun H : Finset ℕ ↦
              H ∈ (paperParticleLabelSet s).powerset)
            labels.powerset (by simp [labels])
            (fun H ↦ ENNReal.ofReal (epsilon ^ base) *
              (x ^ H.card * massBound ^ (s - H.card)))).symm
        _ = _ := by
          refine Finset.sum_congr rfl fun H hH ↦ ?_
          have hHsubset : H ⊆ labels := Finset.mem_powerset.mp hH
          rw [Finset.card_sdiff_of_subset hHsubset, hlabelsCard]
    _ = ENNReal.ofReal (epsilon ^ base) *
          ∑ H ∈ labels.powerset,
            (x ^ H.card * massBound ^ (labels \ H).card) := by
      rw [Finset.mul_sum]
    _ = ENNReal.ofReal (epsilon ^ base) *
          (x + massBound) ^ labels.card := by
      congr 1
      rw [← Finset.prod_const, Finset.prod_add]
      simp only [Finset.prod_const]
    _ = ENNReal.ofReal (epsilon ^ base) *
          (massBound + ENNReal.ofReal (epsilon ^ gain)) ^ s := by
      rw [hlabelsCard]
      simp only [x, add_comm]

end

end Boltzmann.Estimates

#print axioms Boltzmann.Estimates.stepFourNonemptySubsetSum_le_binomial
