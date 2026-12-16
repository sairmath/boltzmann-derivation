module

public import Boltzmann.Estimates.Proposition518Equation579SelectedForestLocalMass

/-!
# Weighted selected-forest compression around equation (5.79)

## Source map and scope

Equations (5.77)--(5.80), printed on page 55, sum over the retained
`H1`/forest branches and retain both the `|H1|` power and the selected-edge
power.  This module proves the finite combinatorial compression needed after
the selected-forest local-mass bound.  It keeps the literal `H0`, `H1`,
certified output, selected forest, possible-edge carrier, and exact
`h0Candidate = H0` filter.

The concrete certified outputs inject into their literal selected finsets.
Their selected-cardinality weighted sum is therefore bounded by the exact
powerset generating function `(1 + q)^|E|`; this is not an enumeration or
identification of the selection range with all forests.  The complete
possible-edge carrier is bounded by `s^2`.  Exact support accounting shows
that a retained branch with nonempty `H0` and empty `H1` has a nonempty
selected forest, so this exceptional branch keeps one factor `q`.

The terminal theorem combines these facts through the exact retained filter:
nonempty `H1` supplies the weight `a`, while empty `H1` supplies `q`.  Its
weighted binomial conclusion is a corrected finite-sum step toward equations
(5.81)--(5.82), printed on page 56.

## Representation boundary and nonclaims

No aggregate identity is used to infer a termwise fact.  The powerset bound
is applied only after proving injectivity of the concrete selected-output
representation.  No crude certified-output cardinal factor is introduced.

This module does not provide epsilon-dependent values for `a` or `q`, scalar
small-epsilon absorption, an epsilon rate, the coverage or local-mass source
premises, full equation (5.82), Proposition 5.18, or Theorem 1.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Combinatorics Boltzmann.Molecule
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false
set_option warningAsError true

private theorem equation579_certifiedOutput_selected_injective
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

/-- The concrete certified outputs inject into the possible-edge powerset by
their literal selected forest, giving its weighted generating function. -/
theorem equation579_sum_certifiedOutput_rpow_selected_card_le
    {s : ℕ} (H1 : PaperLabelSubset s) (q : ℝ≥0∞) :
    (∑ F : {output : Equation579UnorderedPenroseForest H1 //
          output ∈ (equation579UnorderedPenroseSpecification H1).range
            (equation579UnorderedPenrosePossibleEdges H1)},
        q ^ ((equation579UnorderedPenroseSpecification H1).selected F.1).card) ≤
      (1 + q) ^ (equation579UnorderedPenrosePossibleEdges H1).card := by
  classical
  let selected :=
    fun F : {output : Equation579UnorderedPenroseForest H1 //
        output ∈ (equation579UnorderedPenroseSpecification H1).range
          (equation579UnorderedPenrosePossibleEdges H1)} ↦
      (equation579UnorderedPenroseSpecification H1).selected F.1
  have hinjective : Function.Injective selected := by
    exact equation579_certifiedOutput_selected_injective H1
  have hsubset : Finset.image selected Finset.univ ⊆
      (equation579UnorderedPenrosePossibleEdges H1).powerset := by
    intro G hG
    rcases Finset.mem_image.mp hG with ⟨F, _, rfl⟩
    exact Finset.mem_powerset.mpr
      ((equation579UnorderedPenroseSpecification H1).selected_subset
        F.1 F.2)
  calc
    (∑ F : {output : Equation579UnorderedPenroseForest H1 //
          output ∈ (equation579UnorderedPenroseSpecification H1).range
            (equation579UnorderedPenrosePossibleEdges H1)},
        q ^ ((equation579UnorderedPenroseSpecification H1).selected F.1).card) =
        ∑ G ∈ Finset.image selected Finset.univ, q ^ G.card := by
      symm
      simpa [selected] using Finset.sum_image
        (s := (Finset.univ : Finset
          {output : Equation579UnorderedPenroseForest H1 //
            output ∈ (equation579UnorderedPenroseSpecification H1).range
              (equation579UnorderedPenrosePossibleEdges H1)}))
        (f := fun G ↦ q ^ G.card) hinjective.injOn
    _ ≤ ∑ G ∈ (equation579UnorderedPenrosePossibleEdges H1).powerset,
        q ^ G.card :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset
        (fun _ _ _ ↦ bot_le)
    _ = (1 + q) ^ (equation579UnorderedPenrosePossibleEdges H1).card := by
      have hproduct := Finset.prod_add
        (fun _ : Equation579UnorderedPenroseEdge H1 ↦ q)
        (fun _ : Equation579UnorderedPenroseEdge H1 ↦ 1)
        (equation579UnorderedPenrosePossibleEdges H1)
      simpa [Finset.prod_const, add_comm] using hproduct.symm

private theorem powerset_weight_eq_one_add_pow
    {α : Type*} [DecidableEq α] (E : Finset α) (q : ℝ≥0∞) :
    (∑ G ∈ E.powerset, q ^ G.card) = (1 + q) ^ E.card := by
  have hproduct := Finset.prod_add
    (fun _ : α ↦ q) (fun _ : α ↦ 1) E
  simpa [Finset.prod_const, add_comm] using hproduct.symm

private theorem sum_nonempty_powerset_pow_card_le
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
      have hinjective : Set.InjOn (insert edge) (E.powerset : Set (Finset α)) := by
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
            rw [powerset_weight_eq_one_add_pow]
      rw [hsecond]
      calc
        (∑ G ∈ E.powerset, if G.Nonempty then q ^ G.card else 0) +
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

private theorem sym2_card_le_sq (n : ℕ) : (n + 1).choose 2 ≤ n ^ 2 := by
  cases n with
  | zero => simp
  | succ n =>
      rw [Nat.choose_two_right]
      have hbase : n + 1 + 1 ≤ 2 * (n + 1) := by omega
      have hmul := Nat.mul_le_mul_right (n + 1) hbase
      exact Nat.div_le_of_le_mul (by simpa [pow_two, mul_assoc] using hmul)

/-- The complete possible-edge carrier has at most the square of the ambient
paper-label count. -/
theorem equation579_possibleEdges_card_le_sq
    {s : ℕ} (H1 : PaperLabelSubset s) :
    (equation579UnorderedPenrosePossibleEdges H1).card ≤ s ^ 2 := by
  classical
  have hvertex :
      Fintype.card (Equation579UnorderedPenroseVertex H1) ≤ s := by
    let embedding : Equation579UnorderedPenroseVertex H1 ↪ PaperParticleLabel s :=
      ⟨fun label ↦ ⟨label.1, label.2.1⟩,
        fun first second heq ↦ by
          apply Subtype.ext
          exact congrArg (fun label : PaperParticleLabel s ↦ label.1) heq⟩
    calc
      Fintype.card (Equation579UnorderedPenroseVertex H1) ≤
          Fintype.card (PaperParticleLabel s) :=
        Fintype.card_le_of_injective embedding embedding.injective
      _ = Fintype.card (Fin s) :=
        Fintype.card_congr (paperParticleLabelEquivFin s)
      _ = s := Fintype.card_fin s
  unfold equation579UnorderedPenrosePossibleEdges
  rw [Finset.card_univ]
  calc
    Fintype.card (Equation579UnorderedPenroseEdge H1) ≤
        Fintype.card (Sym2 (Equation579UnorderedPenroseVertex H1)) :=
      Fintype.card_subtype_le _
    _ = (Fintype.card (Equation579UnorderedPenroseVertex H1) + 1).choose 2 :=
      @Sym2.card (Equation579UnorderedPenroseVertex H1) _
    _ ≤ Fintype.card (Equation579UnorderedPenroseVertex H1) ^ 2 :=
      sym2_card_le_sq _
    _ ≤ s ^ 2 := by
      simpa [pow_two] using Nat.mul_le_mul hvertex hvertex

private theorem sum_powerset_nonempty_pow_card_or_le
    {α : Type*} [DecidableEq α] (E : Finset α) (q constant : ℝ≥0∞) :
    (∑ G ∈ E.powerset, if G.Nonempty then q ^ G.card else constant) ≤
      (E.card : ℝ≥0∞) * q * (1 + q) ^ E.card + constant := by
  rw [Finset.sum_ite]
  have hemptyFilter : E.powerset.filter (fun G ↦ ¬G.Nonempty) = {∅} := by
    ext G
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hG⟩
      exact Finset.not_nonempty_iff_eq_empty.mp hG
    · rintro rfl
      exact ⟨Finset.empty_subset E, Finset.not_nonempty_empty⟩
  rw [hemptyFilter]
  simp only [Finset.sum_singleton]
  rw [Finset.sum_filter]
  exact add_le_add (sum_nonempty_powerset_pow_card_le E q) le_rfl

private theorem sum_paperLabelSubset_nonempty_pow_card_or_le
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
    _ ≤ (labels.card : ℝ≥0∞) * q * (1 + q) ^ labels.card + constant :=
      sum_powerset_nonempty_pow_card_or_le labels q constant
    _ = (s : ℝ≥0∞) * q * (1 + q) ^ s + constant := by rw [hcard]

private theorem card_biUnion_le_mul
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (edges : Finset α) (endpoint : α → Finset β) (m : ℕ)
    (hendpoint : ∀ edge ∈ edges, (endpoint edge).card ≤ m) :
    (edges.biUnion endpoint).card ≤ m * edges.card := by
  induction edges using Finset.induction_on with
  | empty => simp
  | @insert edge edges hedge ih =>
      rw [Finset.biUnion_insert]
      calc
        ((endpoint edge) ∪ edges.biUnion endpoint).card ≤
            (endpoint edge).card + (edges.biUnion endpoint).card :=
          Finset.card_union_le _ _
        _ ≤ m + m * edges.card :=
          Nat.add_le_add (hendpoint edge (by simp))
            (ih (fun candidate hcandidate ↦
              hendpoint candidate (by simp [hcandidate])))
        _ = m * (insert edge edges).card := by
          rw [Finset.card_insert_of_notMem hedge]
          rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]

/-- Each selected edge contributes at most its two endpoints to the literal
particle support. -/
theorem equation579_particleSupport_card_le_two_mul_selected_card
    {s : ℕ} (H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)}) :
    ((equation579UnorderedPenroseEdgeRealization H1).particleSupport
        (equation579UnorderedPenroseSpecification H1) F).card ≤
      2 * ((equation579UnorderedPenroseSpecification H1).selected F.1).card := by
  classical
  unfold Equation579UnorderedEdgeRealization.particleSupport
  refine (card_biUnion_le_mul Finset.univ _ 2 ?_).trans_eq ?_
  · intro edge _
    exact Finset.card_image_le.trans (by
      rw [Sym2.card_toFinset]
      split <;> omega)
  · simp

/-- Under the exact retained equality, `H0` is the disjoint union of `H1`
and the selected-edge particle support. -/
theorem equation579_H0_card_eq_H1_card_add_particleSupport_card
    {s : ℕ} (H0 H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (hretained :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0) :
    H0.1.card = H1.1.card +
      ((equation579UnorderedPenroseEdgeRealization H1).particleSupport
        (equation579UnorderedPenroseSpecification H1) F).card := by
  have hcarrier : H0.1 = H1.1 ∪
      (equation579UnorderedPenroseEdgeRealization H1).particleSupport
        (equation579UnorderedPenroseSpecification H1) F := by
    rw [← hretained]
    exact (equation579UnorderedPenroseEdgeRealization H1).h0Candidate_val
      (equation579UnorderedPenroseSpecification H1) F
  rw [hcarrier, Finset.card_union_of_disjoint]
  exact (equation579UnorderedPenroseEdgeRealization H1)
    |>.disjoint_H1_particleSupport
      (equation579UnorderedPenroseSpecification H1) F

/-- Exact retained-carrier accounting followed by the two-endpoints-per-edge
bound. -/
theorem equation579_H0_card_le_H1_card_add_two_mul_selected_card
    {s : ℕ} (H0 H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (hretained :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0) :
    H0.1.card ≤ H1.1.card +
      2 * ((equation579UnorderedPenroseSpecification H1).selected F.1).card := by
  rw [equation579_H0_card_eq_H1_card_add_particleSupport_card
    H0 H1 F hretained]
  exact Nat.add_le_add_left
    (equation579_particleSupport_card_le_two_mul_selected_card H1 F) _

/-- A retained branch with nonempty `H0` and empty `H1` has a nonempty
selected forest. -/
theorem equation579_selected_nonempty_of_retained_of_H1_empty
    {s : ℕ} (H0 H1 : PaperLabelSubset s) (hH0 : H0.1.Nonempty)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (hretained :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0)
    (hH1 : H1.1 = ∅) :
    ((equation579UnorderedPenroseSpecification H1).selected F.1).Nonempty := by
  classical
  by_contra hselected
  have hselectedEmpty :
      (equation579UnorderedPenroseSpecification H1).selected F.1 = ∅ :=
    Finset.not_nonempty_iff_eq_empty.mp hselected
  have hsupportEmpty :
      (equation579UnorderedPenroseEdgeRealization H1).particleSupport
          (equation579UnorderedPenroseSpecification H1) F = ∅ := by
    apply Finset.card_eq_zero.mp
    have hcard :=
      equation579_particleSupport_card_le_two_mul_selected_card H1 F
    rw [hselectedEmpty] at hcard
    simpa using hcard
  have hcarrier : H0.1 = H1.1 ∪
      (equation579UnorderedPenroseEdgeRealization H1).particleSupport
        (equation579UnorderedPenroseSpecification H1) F := by
    rw [← hretained]
    exact (equation579UnorderedPenroseEdgeRealization H1).h0Candidate_val
      (equation579UnorderedPenroseSpecification H1) F
  have hunion : H1.1 ∪
      (equation579UnorderedPenroseEdgeRealization H1).particleSupport
        (equation579UnorderedPenroseSpecification H1) F = ∅ := by
    calc
      H1.1 ∪
          (equation579UnorderedPenroseEdgeRealization H1).particleSupport
            (equation579UnorderedPenroseSpecification H1) F =
          ∅ ∪ ∅ := congrArg₂ (· ∪ ·) hH1 hsupportEmpty
      _ = ∅ := by simp
  exact hH0.ne_empty (hcarrier.trans hunion)

/-- In the empty-`H1`, nonempty-target sector, the exact retained filter
removes the empty selected forest and leaves one literal factor `q`. -/
theorem equation579_sum_retained_empty_H1_rpow_selected_card_le
    {s : ℕ} (H0 H1 : PaperLabelSubset s) (hH0 : H0.1.Nonempty)
    (hH1 : H1.1 = ∅) (q : ℝ≥0∞) :
    (∑ F : {output : Equation579UnorderedPenroseForest H1 //
          output ∈ (equation579UnorderedPenroseSpecification H1).range
            (equation579UnorderedPenrosePossibleEdges H1)},
        if (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
              (equation579UnorderedPenroseSpecification H1) F = H0 then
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
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0)
  have hinjective : Function.Injective selected := by
    exact equation579_certifiedOutput_selected_injective H1
  have hsubset : Finset.image selected retained ⊆
      (equation579UnorderedPenrosePossibleEdges H1).powerset.filter
        Finset.Nonempty := by
    intro G hG
    rcases Finset.mem_image.mp hG with ⟨F, hF, rfl⟩
    have hretained := (Finset.mem_filter.mp hF).2
    exact Finset.mem_filter.mpr ⟨
      Finset.mem_powerset.mpr
        ((equation579UnorderedPenroseSpecification H1).selected_subset
          F.1 F.2),
      equation579_selected_nonempty_of_retained_of_H1_empty
        H0 H1 hH0 F hretained hH1⟩
  calc
    (∑ F : {output : Equation579UnorderedPenroseForest H1 //
          output ∈ (equation579UnorderedPenroseSpecification H1).range
            (equation579UnorderedPenrosePossibleEdges H1)},
        if (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
              (equation579UnorderedPenroseSpecification H1) F = H0 then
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
            (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
              (equation579UnorderedPenroseSpecification H1) F = H0)
          (fun F ↦ q ^
            ((equation579UnorderedPenroseSpecification H1).selected F.1).card)).symm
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
    _ ≤ ((equation579UnorderedPenrosePossibleEdges H1).card : ℝ≥0∞) * q *
          (1 + q) ^ (equation579UnorderedPenrosePossibleEdges H1).card :=
      sum_nonempty_powerset_pow_card_le
        (equation579UnorderedPenrosePossibleEdges H1) q

/-- The exact outer retained sum keeps a positive power from one of two
sources: nonempty `H1` contributes `a`, while empty `H1` and nonempty `H0`
force a selected edge and contribute `q`. -/
theorem equation579_sum_H1_retained_mixed_rpow_le
    {s : ℕ} (H0 : PaperLabelSubset s) (hH0 : H0.1.Nonempty)
    (a q : ℝ≥0∞) :
    (∑ H1 : PaperLabelSubset s,
      a ^ H1.1.card *
        ∑ F : {output : Equation579UnorderedPenroseForest H1 //
            output ∈ (equation579UnorderedPenroseSpecification H1).range
              (equation579UnorderedPenrosePossibleEdges H1)},
          if (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
                (equation579UnorderedPenroseSpecification H1) F = H0 then
            q ^ ((equation579UnorderedPenroseSpecification H1).selected F.1).card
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
            if (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
                  (equation579UnorderedPenroseSpecification H1) F = H0 then
              q ^ ((equation579UnorderedPenroseSpecification H1).selected F.1).card
            else 0) ≤
        common *
          (if H1.1.Nonempty then a ^ H1.1.card
            else (edgeCap : ℝ≥0∞) * q) := by
    intro H1
    have hedgeCap :
        (equation579UnorderedPenrosePossibleEdges H1).card ≤ edgeCap := by
      exact equation579_possibleEdges_card_le_sq H1
    have hpow :
        (1 + q) ^ (equation579UnorderedPenrosePossibleEdges H1).card ≤
          common := by
      exact pow_le_pow_right₀ (by simp) hedgeCap
    have hall :
        (∑ F : {output : Equation579UnorderedPenroseForest H1 //
              output ∈ (equation579UnorderedPenroseSpecification H1).range
                (equation579UnorderedPenrosePossibleEdges H1)},
            if (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
                  (equation579UnorderedPenroseSpecification H1) F = H0 then
              q ^ ((equation579UnorderedPenroseSpecification H1).selected F.1).card
            else 0) ≤ common := by
      calc
        (∑ F : {output : Equation579UnorderedPenroseForest H1 //
              output ∈ (equation579UnorderedPenroseSpecification H1).range
                (equation579UnorderedPenrosePossibleEdges H1)},
            if (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
                  (equation579UnorderedPenroseSpecification H1) F = H0 then
              q ^ ((equation579UnorderedPenroseSpecification H1).selected F.1).card
            else 0) ≤
            ∑ F : {output : Equation579UnorderedPenroseForest H1 //
                output ∈ (equation579UnorderedPenroseSpecification H1).range
                  (equation579UnorderedPenrosePossibleEdges H1)},
              q ^ ((equation579UnorderedPenroseSpecification H1).selected F.1).card := by
          apply Finset.sum_le_sum
          intro F _
          split <;> simp
        _ ≤ (1 + q) ^
              (equation579UnorderedPenrosePossibleEdges H1).card :=
          equation579_sum_certifiedOutput_rpow_selected_card_le H1 q
        _ ≤ common := hpow
    by_cases hH1 : H1.1.Nonempty
    · simp only [hH1, ↓reduceIte]
      calc
        a ^ H1.1.card *
            (∑ F : {output : Equation579UnorderedPenroseForest H1 //
                output ∈ (equation579UnorderedPenroseSpecification H1).range
                  (equation579UnorderedPenrosePossibleEdges H1)},
              if (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
                    (equation579UnorderedPenroseSpecification H1) F = H0 then
                q ^ ((equation579UnorderedPenroseSpecification H1).selected F.1).card
              else 0) ≤ a ^ H1.1.card * common := by gcongr
        _ = common * a ^ H1.1.card := mul_comm _ _
    · have hH1empty : H1.1 = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hH1
      have hempty := equation579_sum_retained_empty_H1_rpow_selected_card_le
        H0 H1 hH0 hH1empty q
      have hpromote :
          ((equation579UnorderedPenrosePossibleEdges H1).card : ℝ≥0∞) * q *
              (1 + q) ^ (equation579UnorderedPenrosePossibleEdges H1).card ≤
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
          if (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
                (equation579UnorderedPenroseSpecification H1) F = H0 then
            q ^ ((equation579UnorderedPenroseSpecification H1).selected F.1).card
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
        ((s : ℝ≥0∞) * a * (1 + a) ^ s + (edgeCap : ℝ≥0∞) * q) :=
      mul_le_mul_right
        (sum_paperLabelSubset_nonempty_pow_card_or_le
          s a ((edgeCap : ℝ≥0∞) * q)) common
    _ = (1 + q) ^ (s ^ 2) *
        ((s : ℝ≥0∞) * a * (1 + a) ^ s +
          ((s ^ 2 : ℕ) : ℝ≥0∞) * q) := by rfl

#print axioms equation579_sum_certifiedOutput_rpow_selected_card_le
#print axioms equation579_possibleEdges_card_le_sq
#print axioms equation579_particleSupport_card_le_two_mul_selected_card
#print axioms equation579_H0_card_eq_H1_card_add_particleSupport_card
#print axioms equation579_H0_card_le_H1_card_add_two_mul_selected_card
#print axioms equation579_selected_nonempty_of_retained_of_H1_empty
#print axioms equation579_sum_retained_empty_H1_rpow_selected_card_le
#print axioms equation579_sum_H1_retained_mixed_rpow_le

end

end Boltzmann.Estimates
