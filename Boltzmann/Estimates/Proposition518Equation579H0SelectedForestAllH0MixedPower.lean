module

public import Boltzmann.Estimates.Proposition518Equation579H0SelectedForestMixedPowerRate

/-!
# Direct all-`H0` selected-forest mixed-power compression

## Source map and scope

On printed page 55, equation (5.78) regroups the finite expansion by the outer
`H0`, while equation (5.79) retains the exact relation
`H1 ∪ p(L2) = H0` after the selected-forest expansion in equation (5.77).
The surrounding equations (5.77)--(5.80) motivate the exact `H1`, certified
output, selected-edge, and target carriers retained here.

In the explicit Lean unordered implementation, every certified output has one
canonical `h0Candidate`.  Summing its literal equality with `H0` over the
finite carrier of nonempty targets first therefore gives exactly the predicate
`h0Candidate.Nonempty`.  This finite-sum equality avoids an artificial outer
`2 ^ s` target-cardinality factor.  Here "certified output", "selected
forest", and "canonical target" refer only to that explicit Lean
implementation; they do not resolve the paper's ordered/unordered convention
or identify the Lean range with all paper forests.

The first three public theorems are the corrected finite-carrier compression
toward equations (5.81)--(5.82), printed on page 56.  The terminal threshold
uses the imported page-62 logarithmic-power and finite-sum scalar absorbers.
The page-55--56 equations supply the carrier organization and downstream
placement, not an independent proof of that scalar endpoint.

The implementation bridges between real epsilon powers and their `ENNReal`
finite-product representations remain explicit.  No aggregate equality is
used to infer a termwise assertion.

## Nonclaims

This module sums only nonempty `H0`; it omits the empty target and therefore
does not prove full printed equation (5.78).  It proves no signed or full
equation (5.79), printed equation (5.81), complete equation (5.82), paper-level
all-forest or carrier-convention identification, coverage or spatial-density
construction, actual branch-integral or integral-sum control, sum--integral
interchange, or cumulant representation.  The threshold depends on the fixed
`rho`, so it is not uniform in `rho`; `targetRate` is not assumed positive, so
no decay claim is made.  Proposition 5.18 and Theorem 1 remain downstream.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Combinatorics Boltzmann.Molecule
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false
set_option warningAsError true

private theorem powerset_weight_eq_one_add_pow_for_allH0
    {α : Type*} [DecidableEq α] (E : Finset α) (q : ℝ≥0∞) :
    (∑ G ∈ E.powerset, q ^ G.card) = (1 + q) ^ E.card := by
  have hproduct := Finset.prod_add
    (fun _ : α ↦ q) (fun _ : α ↦ 1) E
  simpa [Finset.prod_const, add_comm] using hproduct.symm

private theorem sum_nonempty_powerset_pow_card_le_for_allH0
    {α : Type*} [DecidableEq α] (E : Finset α) (q : ℝ≥0∞) :
    (∑ G ∈ E.powerset, if G.Nonempty then q ^ G.card else 0) ≤
      (E.card : ℝ≥0∞) * q * (1 + q) ^ E.card := by
  induction E using Finset.induction_on with
  | empty => simp
  | @insert edge E hedge ih =>
      have hdisjoint : Disjoint E.powerset
          (E.powerset.image (insert edge)) := by
        rw [Finset.disjoint_left]
        intro G hGE hGimage
        rcases Finset.mem_image.mp hGimage with ⟨K, _, rfl⟩
        exact (Finset.notMem_of_mem_powerset_of_notMem hGE hedge)
          (Finset.mem_insert_self edge K)
      have hinjective : Set.InjOn (insert edge)
          (E.powerset : Set (Finset α)) := by
        intro first hfirst second hsecond hequal
        have herase := congrArg (fun G : Finset α ↦ G.erase edge) hequal
        simpa [Finset.erase_insert,
          Finset.notMem_of_mem_powerset_of_notMem hfirst hedge,
          Finset.notMem_of_mem_powerset_of_notMem hsecond hedge] using herase
      rw [Finset.powerset_insert, Finset.sum_union hdisjoint,
        Finset.sum_image hinjective]
      have hsecond :
          (∑ K ∈ E.powerset,
              if (insert edge K).Nonempty then
                q ^ (insert edge K).card else 0) =
            q * (1 + q) ^ E.card := by
        calc
          (∑ K ∈ E.powerset,
              if (insert edge K).Nonempty then
                q ^ (insert edge K).card else 0) =
              q * ∑ K ∈ E.powerset, q ^ K.card := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro K hK
            have hedgeK : edge ∉ K :=
              Finset.notMem_of_mem_powerset_of_notMem hK hedge
            simp [hedgeK, pow_succ']
          _ = q * (1 + q) ^ E.card := by
            rw [powerset_weight_eq_one_add_pow_for_allH0]
      rw [hsecond]
      calc
        (∑ G ∈ E.powerset,
            if G.Nonempty then q ^ G.card else 0) +
              q * (1 + q) ^ E.card ≤
            (E.card : ℝ≥0∞) * q * (1 + q) ^ E.card +
              q * (1 + q) ^ E.card := add_le_add ih le_rfl
        _ = ((insert edge E).card : ℝ≥0∞) * q *
            (1 + q) ^ E.card := by
          rw [Finset.card_insert_of_notMem hedge, Nat.cast_add, Nat.cast_one]
          ring
        _ ≤ ((insert edge E).card : ℝ≥0∞) * q *
            (1 + q) ^ (insert edge E).card := by
          rw [Finset.card_insert_of_notMem hedge]
          exact mul_le_mul_right
            (pow_le_pow_right₀ (by simp) (Nat.le_succ E.card)) _

private theorem sum_powerset_nonempty_pow_card_or_le_for_allH0
    {α : Type*} [DecidableEq α]
    (E : Finset α) (q constant : ℝ≥0∞) :
    (∑ G ∈ E.powerset, if G.Nonempty then q ^ G.card else constant) ≤
      (E.card : ℝ≥0∞) * q * (1 + q) ^ E.card + constant := by
  rw [Finset.sum_ite]
  have hemptyFilter : E.powerset.filter (fun G ↦ ¬G.Nonempty) = {∅} := by
    ext G
    simp only [Finset.mem_filter, Finset.mem_powerset,
      Finset.mem_singleton]
    constructor
    · rintro ⟨_, hG⟩
      exact Finset.not_nonempty_iff_eq_empty.mp hG
    · rintro rfl
      exact ⟨Finset.empty_subset E, Finset.not_nonempty_empty⟩
  rw [hemptyFilter]
  simp only [Finset.sum_singleton]
  rw [Finset.sum_filter]
  exact add_le_add
    (sum_nonempty_powerset_pow_card_le_for_allH0 E q) le_rfl

private theorem sum_paperLabelSubset_nonempty_pow_card_or_le_for_allH0
    (s : ℕ) (q constant : ℝ≥0∞) :
    (∑ H : PaperLabelSubset s,
        if H.1.Nonempty then q ^ H.1.card else constant) ≤
      (s : ℝ≥0∞) * q * (1 + q) ^ s + constant := by
  let labels := paperParticleLabelSet s
  have hcard : labels.card = s := by simp [labels, paperParticleLabelSet]
  calc
    (∑ H : PaperLabelSubset s,
        if H.1.Nonempty then q ^ H.1.card else constant) =
        ∑ H ∈ labels.powerset,
          if H.Nonempty then q ^ H.card else constant :=
      (Finset.sum_subtype
        (p := fun H : Finset ℕ ↦
          H ∈ (paperParticleLabelSet s).powerset)
        labels.powerset (by simp [labels])
        (fun H ↦ if H.Nonempty then q ^ H.card else constant)).symm
    _ ≤ (labels.card : ℝ≥0∞) * q *
          (1 + q) ^ labels.card + constant :=
      sum_powerset_nonempty_pow_card_or_le_for_allH0
        labels q constant
    _ = (s : ℝ≥0∞) * q * (1 + q) ^ s + constant := by
      rw [hcard]

private theorem equation579_certifiedOutput_selected_injective_for_allH0
    {s : ℕ} (H1 : PaperLabelSubset s) :
    Function.Injective
      (fun F : {output : Equation579UnorderedPenroseForest H1 //
          output ∈ (equation579UnorderedPenroseSpecification H1).range
            (equation579UnorderedPenrosePossibleEdges H1)} ↦
        (equation579UnorderedPenroseSpecification H1).selected F.1) := by
  intro first second hselected
  apply Subtype.ext
  apply Subtype.ext
  exact hselected

private theorem equation579_h0Candidate_nonempty_of_H1_nonempty
    {s : ℕ} (H1 : PaperLabelSubset s) (hH1 : H1.1.Nonempty)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)}) :
    ((equation579UnorderedPenroseEdgeRealization H1).h0Candidate
      (equation579UnorderedPenroseSpecification H1) F).1.Nonempty := by
  rw [Equation579UnorderedEdgeRealization.h0Candidate_val]
  exact hH1.mono (Finset.subset_union_left)

private theorem equation579_sum_nonemptyCandidate_empty_H1_rpow_le
    {s : ℕ} (H1 : PaperLabelSubset s) (hH1 : H1.1 = ∅)
    (q : ℝ≥0∞) :
    (∑ F : {output : Equation579UnorderedPenroseForest H1 //
          output ∈ (equation579UnorderedPenroseSpecification H1).range
            (equation579UnorderedPenrosePossibleEdges H1)},
        if ((equation579UnorderedPenroseEdgeRealization H1).h0Candidate
              (equation579UnorderedPenroseSpecification H1) F).1.Nonempty then
          q ^ ((equation579UnorderedPenroseSpecification H1).selected F.1).card
        else 0) ≤
      ((equation579UnorderedPenrosePossibleEdges H1).card : ℝ≥0∞) * q *
        (1 + q) ^ (equation579UnorderedPenrosePossibleEdges H1).card := by
  classical
  let selected :=
    fun F : {output : Equation579UnorderedPenroseForest H1 //
        output ∈ (equation579UnorderedPenroseSpecification H1).range
          (equation579UnorderedPenrosePossibleEdges H1)} ↦
      (equation579UnorderedPenroseSpecification H1).selected F.1
  let retained : Finset
      {output : Equation579UnorderedPenroseForest H1 //
        output ∈ (equation579UnorderedPenroseSpecification H1).range
          (equation579UnorderedPenrosePossibleEdges H1)} :=
    Finset.univ.filter (fun F ↦
      ((equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F).1.Nonempty)
  have hinjective : Function.Injective selected :=
    equation579_certifiedOutput_selected_injective_for_allH0 H1
  have hsubset : Finset.image selected retained ⊆
      (equation579UnorderedPenrosePossibleEdges H1).powerset.filter
        Finset.Nonempty := by
    intro G hG
    rcases Finset.mem_image.mp hG with ⟨F, hF, rfl⟩
    have hcandidate := (Finset.mem_filter.mp hF).2
    have hselected :
        ((equation579UnorderedPenroseSpecification H1).selected F.1).Nonempty :=
      equation579_selected_nonempty_of_retained_of_H1_empty
        ((equation579UnorderedPenroseEdgeRealization H1).h0Candidate
          (equation579UnorderedPenroseSpecification H1) F)
        H1 hcandidate F rfl hH1
    exact Finset.mem_filter.mpr ⟨
      Finset.mem_powerset.mpr
        ((equation579UnorderedPenroseSpecification H1).selected_subset
          F.1 F.2),
      hselected⟩
  calc
    (∑ F : {output : Equation579UnorderedPenroseForest H1 //
          output ∈ (equation579UnorderedPenroseSpecification H1).range
            (equation579UnorderedPenrosePossibleEdges H1)},
        if ((equation579UnorderedPenroseEdgeRealization H1).h0Candidate
              (equation579UnorderedPenroseSpecification H1) F).1.Nonempty then
          q ^ ((equation579UnorderedPenroseSpecification H1).selected F.1).card
        else 0) =
        ∑ F ∈ retained, q ^ (selected F).card := by
      simpa [retained, selected] using
        (Finset.sum_filter
          (s := (Finset.univ : Finset
            {output : Equation579UnorderedPenroseForest H1 //
              output ∈ (equation579UnorderedPenroseSpecification H1).range
                (equation579UnorderedPenrosePossibleEdges H1)}))
          (fun F ↦
            ((equation579UnorderedPenroseEdgeRealization H1).h0Candidate
              (equation579UnorderedPenroseSpecification H1) F).1.Nonempty)
          (fun F ↦ q ^
            ((equation579UnorderedPenroseSpecification H1).selected
              F.1).card)).symm
    _ = ∑ G ∈ Finset.image selected retained, q ^ G.card := by
      symm
      exact Finset.sum_image hinjective.injOn
    _ ≤ ∑ G ∈
          (equation579UnorderedPenrosePossibleEdges H1).powerset.filter
            Finset.Nonempty,
        q ^ G.card :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset
        (fun _ _ _ ↦ bot_le)
    _ = ∑ G ∈ (equation579UnorderedPenrosePossibleEdges H1).powerset,
          if G.Nonempty then q ^ G.card else 0 := by
      exact Finset.sum_filter Finset.Nonempty (fun G ↦ q ^ G.card)
    _ ≤ ((equation579UnorderedPenrosePossibleEdges H1).card : ℝ≥0∞) *
          q * (1 + q) ^
            (equation579UnorderedPenrosePossibleEdges H1).card :=
      sum_nonempty_powerset_pow_card_le_for_allH0
        (equation579UnorderedPenrosePossibleEdges H1) q

/-- Summing over the canonical nonempty target before discarding the exact
filter preserves the unique target of every certified output.  The resulting
mixed sum has the same weighted-outer bound as one retained target, with no
cardinality multiplier. -/
theorem equation579_sum_H1_nonemptyCandidate_mixed_rpow_le
    {s : ℕ} (a q : ℝ≥0∞) :
    (∑ H1 : PaperLabelSubset s,
      a ^ H1.1.card *
        ∑ F : {output : Equation579UnorderedPenroseForest H1 //
            output ∈ (equation579UnorderedPenroseSpecification H1).range
              (equation579UnorderedPenrosePossibleEdges H1)},
          if ((equation579UnorderedPenroseEdgeRealization H1).h0Candidate
                (equation579UnorderedPenroseSpecification H1) F).1.Nonempty then
            q ^ ((equation579UnorderedPenroseSpecification H1).selected
              F.1).card
          else 0) ≤
      (1 + q) ^ (s ^ 2) *
        ((s : ℝ≥0∞) * a * (1 + a) ^ s +
          ((s ^ 2 : ℕ) : ℝ≥0∞) * q) := by
  classical
  let edgeCap : ℕ := s ^ 2
  let common : ℝ≥0∞ := (1 + q) ^ edgeCap
  have hterm : ∀ H1 : PaperLabelSubset s,
      a ^ H1.1.card *
          (∑ F : {output : Equation579UnorderedPenroseForest H1 //
              output ∈ (equation579UnorderedPenroseSpecification H1).range
                (equation579UnorderedPenrosePossibleEdges H1)},
            if ((equation579UnorderedPenroseEdgeRealization H1).h0Candidate
                  (equation579UnorderedPenroseSpecification H1) F).1.Nonempty then
              q ^ ((equation579UnorderedPenroseSpecification H1).selected
                F.1).card
            else 0) ≤
        common *
          (if H1.1.Nonempty then a ^ H1.1.card
            else (edgeCap : ℝ≥0∞) * q) := by
    intro H1
    have hedgeCap :
        (equation579UnorderedPenrosePossibleEdges H1).card ≤ edgeCap :=
      equation579_possibleEdges_card_le_sq H1
    have hpow :
        (1 + q) ^ (equation579UnorderedPenrosePossibleEdges H1).card ≤
          common :=
      pow_le_pow_right₀ (by simp) hedgeCap
    by_cases hH1 : H1.1.Nonempty
    · simp only [hH1, ↓reduceIte]
      have hall :
          (∑ F : {output : Equation579UnorderedPenroseForest H1 //
              output ∈ (equation579UnorderedPenroseSpecification H1).range
                (equation579UnorderedPenrosePossibleEdges H1)},
            if ((equation579UnorderedPenroseEdgeRealization H1).h0Candidate
                  (equation579UnorderedPenroseSpecification H1) F).1.Nonempty then
              q ^ ((equation579UnorderedPenroseSpecification H1).selected
                F.1).card
            else 0) ≤ common := by
        calc
          (∑ F : {output : Equation579UnorderedPenroseForest H1 //
              output ∈ (equation579UnorderedPenroseSpecification H1).range
                (equation579UnorderedPenrosePossibleEdges H1)},
            if ((equation579UnorderedPenroseEdgeRealization H1).h0Candidate
                  (equation579UnorderedPenroseSpecification H1) F).1.Nonempty then
              q ^ ((equation579UnorderedPenroseSpecification H1).selected
                F.1).card
            else 0) =
              ∑ F : {output : Equation579UnorderedPenroseForest H1 //
                output ∈ (equation579UnorderedPenroseSpecification H1).range
                  (equation579UnorderedPenrosePossibleEdges H1)},
                q ^ ((equation579UnorderedPenroseSpecification H1).selected
                  F.1).card := by
            apply Finset.sum_congr rfl
            intro F _
            simp [equation579_h0Candidate_nonempty_of_H1_nonempty H1 hH1 F]
          _ ≤ (1 + q) ^
                (equation579UnorderedPenrosePossibleEdges H1).card :=
            equation579_sum_certifiedOutput_rpow_selected_card_le H1 q
          _ ≤ common := hpow
      calc
        a ^ H1.1.card *
            (∑ F : {output : Equation579UnorderedPenroseForest H1 //
                output ∈ (equation579UnorderedPenroseSpecification H1).range
                  (equation579UnorderedPenrosePossibleEdges H1)},
              if ((equation579UnorderedPenroseEdgeRealization H1).h0Candidate
                    (equation579UnorderedPenroseSpecification H1) F).1.Nonempty then
                q ^ ((equation579UnorderedPenroseSpecification H1).selected
                  F.1).card
              else 0) ≤ a ^ H1.1.card * common := by gcongr
        _ = common * a ^ H1.1.card := mul_comm _ _
    · have hH1empty : H1.1 = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hH1
      have hempty :=
        equation579_sum_nonemptyCandidate_empty_H1_rpow_le H1 hH1empty q
      have hpromote :
          ((equation579UnorderedPenrosePossibleEdges H1).card : ℝ≥0∞) *
              q * (1 + q) ^
                (equation579UnorderedPenrosePossibleEdges H1).card ≤
            (edgeCap : ℝ≥0∞) * q * common := by
        gcongr
      simp only [hH1, ↓reduceIte]
      have hH1card : H1.1.card = 0 := Finset.card_eq_zero.mpr hH1empty
      rw [hH1card, pow_zero, one_mul]
      exact hempty.trans hpromote |>.trans_eq (mul_comm _ _)
  calc
    (∑ H1 : PaperLabelSubset s,
      a ^ H1.1.card *
        ∑ F : {output : Equation579UnorderedPenroseForest H1 //
            output ∈ (equation579UnorderedPenroseSpecification H1).range
              (equation579UnorderedPenrosePossibleEdges H1)},
          if ((equation579UnorderedPenroseEdgeRealization H1).h0Candidate
                (equation579UnorderedPenroseSpecification H1) F).1.Nonempty then
            q ^ ((equation579UnorderedPenroseSpecification H1).selected
              F.1).card
          else 0) ≤
        ∑ H1 : PaperLabelSubset s,
          common *
            (if H1.1.Nonempty then a ^ H1.1.card
              else (edgeCap : ℝ≥0∞) * q) := by
      apply Finset.sum_le_sum
      intro H1 _
      exact hterm H1
    _ = common *
        ∑ H1 : PaperLabelSubset s,
          (if H1.1.Nonempty then a ^ H1.1.card
            else (edgeCap : ℝ≥0∞) * q) := by
      rw [Finset.mul_sum]
    _ ≤ common *
        ((s : ℝ≥0∞) * a * (1 + a) ^ s +
          (edgeCap : ℝ≥0∞) * q) :=
      mul_le_mul_right
        (sum_paperLabelSubset_nonempty_pow_card_or_le_for_allH0
          s a ((edgeCap : ℝ≥0∞) * q)) common
    _ = (1 + q) ^ (s ^ 2) *
        ((s : ℝ≥0∞) * a * (1 + a) ^ s +
          ((s ^ 2 : ℕ) : ℝ≥0∞) * q) := by rfl

/-- The outer sum over nonempty canonical targets collapses exactly to the
single nonempty-candidate test attached to each certified output. -/
theorem
    sum_nonemptyH0_equation579H0SelectedPreAbsorptionMixedPowerSum_eq_nonemptyCandidate
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters) (rho : ℝ≥0∞) :
    (∑ H0 ∈ (Finset.univ : Finset (PaperLabelSubset s)).filter
        (fun H0 ↦ H0.1.Nonempty),
      equation579H0SelectedPreAbsorptionMixedPowerSum data H0 rho) =
      ∑ H1 : PaperLabelSubset s,
        ∑ F : {output : Equation579UnorderedPenroseForest H1 //
          output ∈ (equation579UnorderedPenroseSpecification H1).range
            (equation579UnorderedPenrosePossibleEdges H1)},
          if ((equation579UnorderedPenroseEdgeRealization H1).h0Candidate
                (equation579UnorderedPenroseSpecification H1) F).1.Nonempty then
            ENNReal.ofReal
                (parameters.epsilon ^
                  (initialLinkUpsilon d * (H1.1.card : ℝ))) *
              (rho * ((ENNReal.ofReal parameters.epsilon) ^ d *
                euclideanBallVolumeConstant d)) ^
                ((equation579UnorderedPenroseSpecification H1).selected
                  F.1).card
          else 0 := by
  classical
  unfold equation579H0SelectedPreAbsorptionMixedPowerSum
  calc
    (∑ H0 ∈ (Finset.univ : Finset (PaperLabelSubset s)).filter
          (fun H0 ↦ H0.1.Nonempty),
        ∑ H1 : PaperLabelSubset s,
          ∑ F : {output : Equation579UnorderedPenroseForest H1 //
            output ∈ (equation579UnorderedPenroseSpecification H1).range
              (equation579UnorderedPenrosePossibleEdges H1)},
            if (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
                (equation579UnorderedPenroseSpecification H1) F = H0 then
              ENNReal.ofReal
                  (parameters.epsilon ^
                    (initialLinkUpsilon d * (H1.1.card : ℝ))) *
                (rho * ((ENNReal.ofReal parameters.epsilon) ^ d *
                  euclideanBallVolumeConstant d)) ^
                  ((equation579UnorderedPenroseSpecification H1).selected
                    F.1).card
            else 0) =
        ∑ H1 : PaperLabelSubset s,
          ∑ F : {output : Equation579UnorderedPenroseForest H1 //
            output ∈ (equation579UnorderedPenroseSpecification H1).range
              (equation579UnorderedPenrosePossibleEdges H1)},
            ∑ H0 ∈ (Finset.univ : Finset (PaperLabelSubset s)).filter
                (fun H0 ↦ H0.1.Nonempty),
              if (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
                  (equation579UnorderedPenroseSpecification H1) F = H0 then
                ENNReal.ofReal
                    (parameters.epsilon ^
                      (initialLinkUpsilon d * (H1.1.card : ℝ))) *
                  (rho * ((ENNReal.ofReal parameters.epsilon) ^ d *
                    euclideanBallVolumeConstant d)) ^
                    ((equation579UnorderedPenroseSpecification H1).selected
                      F.1).card
              else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro H1 _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro H1 _
      apply Finset.sum_congr rfl
      intro F _
      by_cases hcandidate :
          ((equation579UnorderedPenroseEdgeRealization H1).h0Candidate
            (equation579UnorderedPenroseSpecification H1) F).1.Nonempty
      · simp [hcandidate]
      · have hnotmem :
            (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
                (equation579UnorderedPenroseSpecification H1) F ∉
              (Finset.univ : Finset (PaperLabelSubset s)).filter
                (fun H0 ↦ H0.1.Nonempty) := by
          simp [hcandidate]
        rw [Finset.sum_eq_zero]
        · simp [hcandidate]
        · intro H0 hH0
          have hne :
              (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
                  (equation579UnorderedPenroseSpecification H1) F ≠ H0 := by
            intro heq
            apply hnotmem
            rw [heq]
            exact hH0
          simp [hne]

private theorem ofReal_initialLinkUpsilon_mul_card_for_allH0
    {d : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon) (k : ℕ) :
    ENNReal.ofReal
        (epsilon ^ (initialLinkUpsilon d * (k : ℝ))) =
      ENNReal.ofReal (epsilon ^ initialLinkUpsilon d) ^ k := by
  rw [Real.rpow_mul hepsilon.le, Real.rpow_natCast]
  rw [ENNReal.ofReal_pow
    (Real.rpow_nonneg hepsilon.le (initialLinkUpsilon d)) k]

private theorem ofReal_epsilon_rpow_nat_eq_ofReal_pow_for_allH0
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (d : ℕ) :
    ENNReal.ofReal (epsilon ^ (d : ℝ)) =
      ENNReal.ofReal epsilon ^ d := by
  rw [← ENNReal.ofReal_rpow_of_pos hepsilon]
  exact ENNReal.rpow_natCast _ d

/-- After the exact outer-target collapse, the complete nonempty-target
mixed-power sum obeys the same weighted-outer bound, with no target-cardinality
factor. -/
theorem
    sum_nonemptyH0_equation579H0SelectedPreAbsorptionMixedPowerSum_le_weightedOuter
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters) (rho : ℝ≥0∞) :
    (∑ H0 ∈ (Finset.univ : Finset (PaperLabelSubset s)).filter
        (fun H0 ↦ H0.1.Nonempty),
      equation579H0SelectedPreAbsorptionMixedPowerSum data H0 rho) ≤
      (1 + rho * ((ENNReal.ofReal parameters.epsilon) ^ d *
          euclideanBallVolumeConstant d)) ^ (s ^ 2) *
        ((s : ℝ≥0∞) *
            ENNReal.ofReal
              (parameters.epsilon ^ initialLinkUpsilon d) *
            (1 + ENNReal.ofReal
              (parameters.epsilon ^ initialLinkUpsilon d)) ^ s +
          ((s ^ 2 : ℕ) : ℝ≥0∞) *
            (rho * ((ENNReal.ofReal parameters.epsilon) ^ d *
              euclideanBallVolumeConstant d))) := by
  classical
  let a : ℝ≥0∞ :=
    ENNReal.ofReal (parameters.epsilon ^ initialLinkUpsilon d)
  let q : ℝ≥0∞ := rho * ((ENNReal.ofReal parameters.epsilon) ^ d *
    euclideanBallVolumeConstant d)
  rw [sum_nonemptyH0_equation579H0SelectedPreAbsorptionMixedPowerSum_eq_nonemptyCandidate]
  calc
    (∑ H1 : PaperLabelSubset s,
        ∑ F : {output : Equation579UnorderedPenroseForest H1 //
          output ∈ (equation579UnorderedPenroseSpecification H1).range
            (equation579UnorderedPenrosePossibleEdges H1)},
          if ((equation579UnorderedPenroseEdgeRealization H1).h0Candidate
                (equation579UnorderedPenroseSpecification H1) F).1.Nonempty then
            ENNReal.ofReal
                (parameters.epsilon ^
                  (initialLinkUpsilon d * (H1.1.card : ℝ))) *
              q ^ ((equation579UnorderedPenroseSpecification H1).selected
                F.1).card
          else 0) =
      ∑ H1 : PaperLabelSubset s,
        a ^ H1.1.card *
          ∑ F : {output : Equation579UnorderedPenroseForest H1 //
            output ∈ (equation579UnorderedPenroseSpecification H1).range
              (equation579UnorderedPenrosePossibleEdges H1)},
            if ((equation579UnorderedPenroseEdgeRealization H1).h0Candidate
                  (equation579UnorderedPenroseSpecification H1) F).1.Nonempty then
              q ^ ((equation579UnorderedPenroseSpecification H1).selected
                F.1).card
            else 0 := by
      apply Finset.sum_congr rfl
      intro H1 _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro F _
      by_cases hcandidate :
          ((equation579UnorderedPenroseEdgeRealization H1).h0Candidate
            (equation579UnorderedPenroseSpecification H1) F).1.Nonempty
      · simp only [hcandidate, ite_eq_left]
        exact congrArg
          (fun factor ↦ factor *
            q ^ ((equation579UnorderedPenroseSpecification H1).selected
              F.1).card)
          (ofReal_initialLinkUpsilon_mul_card_for_allH0
            parameters.epsilon_positive H1.1.card)
      · simp [hcandidate]
    _ ≤ (1 + q) ^ (s ^ 2) *
        ((s : ℝ≥0∞) * a * (1 + a) ^ s +
          ((s ^ 2 : ℕ) : ℝ≥0∞) * q) :=
      equation579_sum_H1_nonemptyCandidate_mixed_rpow_le a q
    _ = _ := by rfl

/-- One threshold compresses the complete nonempty-target mixed-power sum to
the requested epsilon power.  The threshold still precedes parameters,
dependencies, and the logarithmic sector. -/
theorem
    exists_pos_sum_nonemptyH0_equation579H0SelectedPreAbsorptionMixedPowerSum_le_epsilonPower
    (d : ℕ) (rho : ℝ≥0∞) (hd : 0 < d) (hrho : rho ≠ ⊤)
    (targetRate : ℝ)
    (htargetUpsilon : targetRate < initialLinkUpsilon d)
    (htargetDimension : targetRate < (d : ℝ)) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.epsilon ≤ epsilon0 →
        ∀ (data : Proposition325Dependencies d parameters) {s : ℕ},
          (s : ℝ) ≤ |Real.log parameters.epsilon| →
          (∑ H0 ∈ (Finset.univ : Finset (PaperLabelSubset s)).filter
              (fun H0 ↦ H0.1.Nonempty),
            equation579H0SelectedPreAbsorptionMixedPowerSum data H0 rho) ≤
              ENNReal.ofReal (parameters.epsilon ^ targetRate) := by
  let constant : ℝ≥0∞ := rho * euclideanBallVolumeConstant d
  have hconstant : constant ≠ ⊤ := by
    apply ENNReal.mul_ne_top hrho
    unfold euclideanBallVolumeConstant
    exact ENNReal.ofReal_ne_top
  obtain ⟨epsilon0, hepsilon0, hscalar⟩ :=
    exists_pos_logCap_mixedWeightedOuter_le_epsilonPower
      constant hconstant
      (initialLinkUpsilon_pos d) (by exact_mod_cast hd)
      htargetUpsilon htargetDimension
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro parameters hepsilon data s hs
  have hepsilonPower :=
    ofReal_epsilon_rpow_nat_eq_ofReal_pow_for_allH0
      parameters.epsilon_positive d
  have hweight :
      rho * ((ENNReal.ofReal parameters.epsilon) ^ d *
          euclideanBallVolumeConstant d) =
        constant * ENNReal.ofReal
          (parameters.epsilon ^ (d : ℝ)) := by
    rw [hepsilonPower]
    simp only [constant]
    ac_rfl
  calc
    (∑ H0 ∈ (Finset.univ : Finset (PaperLabelSubset s)).filter
        (fun H0 ↦ H0.1.Nonempty),
      equation579H0SelectedPreAbsorptionMixedPowerSum data H0 rho) ≤
        (1 + rho * ((ENNReal.ofReal parameters.epsilon) ^ d *
            euclideanBallVolumeConstant d)) ^ (s ^ 2) *
          ((s : ℝ≥0∞) *
              ENNReal.ofReal
                (parameters.epsilon ^ initialLinkUpsilon d) *
              (1 + ENNReal.ofReal
                (parameters.epsilon ^ initialLinkUpsilon d)) ^ s +
            ((s ^ 2 : ℕ) : ℝ≥0∞) *
              (rho * ((ENNReal.ofReal parameters.epsilon) ^ d *
                euclideanBallVolumeConstant d))) :=
      sum_nonemptyH0_equation579H0SelectedPreAbsorptionMixedPowerSum_le_weightedOuter
        data rho
    _ = (1 + constant * ENNReal.ofReal
            (parameters.epsilon ^ (d : ℝ))) ^ (s ^ 2) *
          ((s : ℝ≥0∞) *
              ENNReal.ofReal
                (parameters.epsilon ^ initialLinkUpsilon d) *
              (1 + ENNReal.ofReal
                (parameters.epsilon ^ initialLinkUpsilon d)) ^ s +
            ((s ^ 2 : ℕ) : ℝ≥0∞) *
              (constant * ENNReal.ofReal
                (parameters.epsilon ^ (d : ℝ)))) := by rw [hweight]
    _ ≤ ENNReal.ofReal (parameters.epsilon ^ targetRate) :=
      hscalar parameters.epsilon parameters.epsilon_positive
        hepsilon s hs

end

end Boltzmann.Estimates
