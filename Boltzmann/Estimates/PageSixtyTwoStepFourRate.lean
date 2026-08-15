import Boltzmann.Estimates.PageSixtyTwo

/-!
# The page-62 Step-4 finite subset sum

Printed page 62 uses equation (6.3) and `s <= |log epsilon|` to declare the
sum of the nonempty-`H` terms in (6.6) negligible in `L^1`.  This file proves
the exact finite combinatorial bound underlying that declaration.  It keeps
the gain in `|H|` and the complementary-label mass power before identifying
the full powerset sum with a binomial power.

The paper's convention that `epsilon` is sufficiently small depending on the
constants of Definition 1.6(2) has no printed threshold.  Accordingly, the
paper-rate endpoint below exposes one terminal-cap scalar absorption premise;
it does not manufacture that missing threshold.  This closes only the Step-4
combinatorial reduction.  Quantitative absorption of the Step-2 layer sum, the
fixed constants and tensor/mass factor in Step 3, and the `s^2` constant in
Step 5 remain separate open inputs to the final paper-rate assembly.
-/

namespace Boltzmann.Estimates

open Boltzmann.Molecule
open scoped BigOperators ENNReal NNReal

noncomputable section

private theorem paperComplementSubtype_card {s : ℕ}
    (H : PaperLabelSubset s) :
    Fintype.card {label : PaperParticleLabel s // label.1 ∉ H.1} =
      s - H.1.card := by
  classical
  rw [Fintype.card_subtype_compl
    (fun label : PaperParticleLabel s ↦ label.1 ∈ H.1)]
  rw [Fintype.card_congr (paperParticleLabelEquivFin s),
    Fintype.card_fin,
    Fintype.card_congr (paperLabelSubtypeEquiv H)]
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

/-- The strongest fixed-context paper-rate consequence once the missing
`epsilon`-smallness comparison is supplied as one scalar gate at the terminal
particle cap.  The hypothesis `hslog` is the literal range on printed page 62;
`A_terminal_spec` is its exact integer-cap bridge. -/
theorem stepFourNonemptySubsetSum_le_paperTheta_of_terminalAbsorption
    {d s : ℕ} {ctx : MainEstimateContext d}
    (hslog : (s : ℝ) ≤ |Real.log ctx.parameters.epsilon|)
    {massBound : ℝ≥0∞} (hmassBound : 1 ≤ massBound)
    (hterminalAbsorption :
      ENNReal.ofReal
          (ctx.parameters.epsilon ^ mainEstimateBaseExponent d) *
        (massBound +
            ENNReal.ofReal
              (ctx.parameters.epsilon ^ (ctx.Cstar 14)⁻¹)) ^
          ctx.parameters.A ctx.layerCount ≤
        ENNReal.ofReal
          (ctx.parameters.epsilon ^ (paperThetaZero d / 2))) :
    (∑ H ∈ Finset.univ.filter
        (fun H : PaperLabelSubset s ↦ H.1.Nonempty),
      ENNReal.ofReal
          (ctx.parameters.epsilon ^
            (mainEstimateBaseExponent d +
              (ctx.Cstar 14)⁻¹ * (H.1.card : ℝ))) *
        massBound ^ Fintype.card
          {label : PaperParticleLabel s // label.1 ∉ H.1}) ≤
      ENNReal.ofReal
        (ctx.parameters.epsilon ^ (paperThetaZero d / 2)) := by
  have hsA : s ≤ ctx.parameters.A ctx.layerCount :=
    (ctx.parameters.A_terminal_spec s).2 hslog
  have hbase :
      1 ≤ massBound +
        ENNReal.ofReal
          (ctx.parameters.epsilon ^ (ctx.Cstar 14)⁻¹) :=
    hmassBound.trans (le_add_right le_rfl)
  calc
    (∑ H ∈ Finset.univ.filter
        (fun H : PaperLabelSubset s ↦ H.1.Nonempty),
      ENNReal.ofReal
          (ctx.parameters.epsilon ^
            (mainEstimateBaseExponent d +
              (ctx.Cstar 14)⁻¹ * (H.1.card : ℝ))) *
        massBound ^ Fintype.card
          {label : PaperParticleLabel s // label.1 ∉ H.1}) ≤
        ENNReal.ofReal
            (ctx.parameters.epsilon ^ mainEstimateBaseExponent d) *
          (massBound +
              ENNReal.ofReal
                (ctx.parameters.epsilon ^ (ctx.Cstar 14)⁻¹)) ^ s :=
      stepFourNonemptySubsetSum_le_binomial
        ctx.parameters.epsilon_positive massBound
    _ ≤ ENNReal.ofReal
            (ctx.parameters.epsilon ^ mainEstimateBaseExponent d) *
          (massBound +
              ENNReal.ofReal
                (ctx.parameters.epsilon ^ (ctx.Cstar 14)⁻¹)) ^
            ctx.parameters.A ctx.layerCount := by
      exact mul_le_mul' le_rfl
        (pow_le_pow_right' hbase hsA)
    _ ≤ ENNReal.ofReal
          (ctx.parameters.epsilon ^ (paperThetaZero d / 2)) :=
      hterminalAbsorption

end

end Boltzmann.Estimates
