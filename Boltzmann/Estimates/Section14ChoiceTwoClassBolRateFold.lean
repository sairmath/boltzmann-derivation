module

public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The reverse integration of a Section 14.3 word with far pairs (node B5)

Locked arXiv:2408.07818v3, Section 9.2, Part 3 ((9.66): the dependent
composition `I_{M_1} ∘ ... ∘ I_{M_k}` with the normal `{3}` clocks integrated
last, against the projected time domain) and Section 14.3 Points 3 and 5: the
per-sub-case bound (14.28) of a word whose elementary pieces are `{2}`, normal
`{3}` and good pieces, where a far `{33A}` good piece is integrated as two
consecutive one-atom steps (its `{2}` atom, then its `{3}` atom) whose gain is
only visible on the two steps together.

This module is pure measure theory: an abstract word of steps, each step
integrating its own variables `y : Y i` against a measure depending on the
current state, with a state update `replace`. The word is a list of BLOCKS:
a single step, or a far pair `(i, j)` of consecutive steps. The integrand is
dominated by `C * (∏ E_i) * H(clock)`, where each factor `E_i` is unchanged by
later steps (causality) and `H` reads only the clocks of the normal `{3}`
steps. Then (`block_clock_fold_le`) the word is at most
`C * (∏ B) * mass^{#three} * (the marginal of H over the three clocks)`:

* a single non-normal step `i` pays `B i` (e.g. `1` for `{2}`, the near gain
  for a near `{3}`);
* a normal `{3}` step integrates its clock against `H` and pays `mass`;
* a far pair `(i, j)` pays `B i * B j` from a two-step bound (e.g. the tube
  estimate after the `{2}` contact support).

This generalizes the private `clock_fold_le` of
`Section14NormalNearClockWord` (single steps only) by the far pairs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section14ChoiceTwoClassBolRate

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- One normalized integration step of the word. -/
def foldStep {I X : Type*} {Y : I → Type*} [∀ i, MeasurableSpace (Y i)]
    (mu : (i : I) → X → Measure (Y i)) (replace : (i : I) → X → Y i → X)
    (a : I → ℝ≥0∞) (i : I) (F : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  a i * ∫⁻ y, F (replace i x y) ∂mu i x

/-- A block of the word: one step, or a far pair of two consecutive steps. -/
inductive WordBlock (I : Type*)
  | single (i : I)
  | pair (i j : I)

namespace WordBlock

variable {I : Type*}

/-- The steps of a block, in execution order. -/
def steps : WordBlock I → List I
  | single i => [i]
  | pair i j => [i, j]

end WordBlock

/-- The steps of a list of blocks, in execution order. -/
def wordSteps {I : Type*} (blocks : List (WordBlock I)) : List I :=
  blocks.flatMap WordBlock.steps

theorem wordSteps_append_single {I : Type*} (blocks : List (WordBlock I)) (i : I) :
    wordSteps (blocks ++ [WordBlock.single i]) = wordSteps blocks ++ [i] := by
  simp [wordSteps, WordBlock.steps]

theorem wordSteps_append_pair {I : Type*} (blocks : List (WordBlock I)) (i j : I) :
    wordSteps (blocks ++ [WordBlock.pair i j]) = wordSteps blocks ++ [i, j] := by
  simp [wordSteps, WordBlock.steps]

private theorem product_finite {I X : Type*} (E : I → X → ℝ≥0∞)
    (finite : ∀ i x, E i x ≠ ⊤) (order : List I) (x : X) :
    (order.map (fun i => E i x)).prod ≠ ⊤ := by
  induction order with
  | nil => exact ENNReal.one_ne_top
  | cons i rest ih => exact ENNReal.mul_ne_top (finite i x) ih

private theorem depends_marginal {I : Type*} [DecidableEq I]
    (S A : Finset I) (G : (I → ℝ) → ℝ≥0∞) (depends : DependsOn G A) :
    DependsOn (lmarginal (fun _ : I => (volume : Measure ℝ)) S G) A := by
  intro first second same
  unfold lmarginal
  apply lintegral_congr
  intro value
  apply depends
  intro i member
  by_cases inside : i ∈ S
  · simp only [Function.updateFinset, inside, dite_true]
  · simp only [Function.updateFinset, inside, dite_false]
    exact same i member

private theorem depends_update {I : Type*} [DecidableEq I]
    (A : Finset I) (G : (I → ℝ) → ℝ≥0∞) (depends : DependsOn G A)
    {i : I} (outside : i ∉ A) (clock : I → ℝ) (time : ℝ) :
    G (Function.update clock i time) = G clock := by
  apply depends
  intro j member
  have different : j ≠ i := by
    intro same
    subst j
    exact outside member
  exact Function.update_of_ne different _ _

/-- **Reverse integration of a word of single steps and far pairs.** The
integrand is dominated by `C * (∏ E) * H(clock)` with causal step factors and
a clock test `H` reading only the normal `{3}` clocks. Single non-normal steps
pay `B i`, normal `{3}` steps integrate their clock against `H` at cost
`mass`, and far pairs pay `B i * B j` by their two-step bound. -/
theorem block_clock_fold_le {I X : Type*} [DecidableEq I]
    {Y : I → Type*} [∀ i, MeasurableSpace (Y i)]
    (rank : I → ℕ) (mu : (i : I) → X → Measure (Y i))
    (replace : (i : I) → X → Y i → X) (a : I → ℝ≥0∞)
    (E : I → X → ℝ≥0∞) (finite : ∀ i x, E i x ≠ ⊤)
    (measurableE : ∀ i x, Measurable (fun y => E i (replace i x y)))
    (causal : ∀ i j, rank i < rank j → ∀ x y, E i (replace j x y) = E i x)
    (clock : X → I → ℝ) (time : (i : I) → Y i → ℝ)
    (clockReplace : ∀ i x y, clock (replace i x y) = Function.update (clock x) i (time i y))
    (three : Finset I) (mass : ℝ≥0∞) (finiteMass : mass ≠ ⊤)
    (B : I → ℝ≥0∞) (finiteB : ∀ i, B i ≠ ⊤)
    (unitThree : ∀ i, i ∈ three → B i = 1)
    (blocks : List (WordBlock I))
    (singleBound : ∀ i, WordBlock.single i ∈ blocks → i ∉ three → ∀ x,
      a i * (∫⁻ y, E i (replace i x y) ∂mu i x) ≤ B i)
    (threeBound : ∀ i, i ∈ three → ∀ x (G : ℝ → ℝ≥0∞), Measurable G →
      a i * (∫⁻ y, G (time i y) * E i (replace i x y) ∂mu i x) ≤
        (∫⁻ t : ℝ, G t ∂volume) * mass)
    (pairOutside : ∀ i j, WordBlock.pair i j ∈ blocks → i ∉ three ∧ j ∉ three)
    (pairMeasurable : ∀ i j, WordBlock.pair i j ∈ blocks → ∀ x,
      Measurable (fun y => E i (replace i x y) *
        (a j * ∫⁻ y', E j (replace j (replace i x y) y') ∂mu j (replace i x y))))
    (pairBound : ∀ i j, WordBlock.pair i j ∈ blocks → ∀ x,
      a i * (∫⁻ y, E i (replace i x y) *
        (a j * ∫⁻ y', E j (replace j (replace i x y) y') ∂mu j (replace i x y)) ∂mu i x) ≤
        B i * B j) :
    (wordSteps blocks).Nodup → (wordSteps blocks).Pairwise (fun i j => rank i < rank j) →
      ∀ (H : (I → ℝ) → ℝ≥0∞), Measurable H → DependsOn H three →
      ∀ (F : X → ℝ≥0∞) (C : ℝ≥0∞), C ≠ ⊤ →
        (∀ x, F x ≤ C * (((wordSteps blocks).map (fun i => E i x)).prod * H (clock x))) →
        ∀ x, (wordSteps blocks).foldr (foldStep mu replace a) F x ≤
          C * (((wordSteps blocks).map B).prod * (mass ^ ((wordSteps blocks).toFinset ∩ three).card *
            lmarginal (fun _ : I => (volume : Measure ℝ)) ((wordSteps blocks).toFinset ∩ three) H
              (clock x))) := by
  induction blocks using List.reverseRecOn with
  | nil =>
      intro _ _ H _ _ F C _ dominates x
      simpa [wordSteps] using dominates x
  | append_singleton rest block ih =>
      cases block with
      | single i =>
          rw [wordSteps_append_single]
          intro nodup ordered H measurableH dependsH F C finiteC dominates x
          have restSingle : ∀ k, WordBlock.single k ∈ rest → k ∉ three → ∀ x,
              a k * (∫⁻ y, E k (replace k x y) ∂mu k x) ≤ B k :=
            fun k member => singleBound k (List.mem_append_left _ member)
          have restOutside : ∀ k l, WordBlock.pair k l ∈ rest → k ∉ three ∧ l ∉ three :=
            fun k l member => pairOutside k l (List.mem_append_left _ member)
          have restMeasurable : ∀ k l, WordBlock.pair k l ∈ rest → ∀ x,
              Measurable (fun y => E k (replace k x y) *
                (a l * ∫⁻ y', E l (replace l (replace k x y) y') ∂mu l (replace k x y))) :=
            fun k l member => pairMeasurable k l (List.mem_append_left _ member)
          have restPair : ∀ k l, WordBlock.pair k l ∈ rest → ∀ x,
              a k * (∫⁻ y, E k (replace k x y) *
                (a l * ∫⁻ y', E l (replace l (replace k x y) y') ∂mu l (replace k x y)) ∂mu k x) ≤
                B k * B l :=
            fun k l member => pairBound k l (List.mem_append_left _ member)
          have nodupRest := nodup.of_append_left
          have outside : i ∉ (wordSteps rest).toFinset := by
            intro member
            exact List.disjoint_left.mp nodup.disjoint (List.mem_toFinset.mp member)
              (List.mem_singleton_self i)
          have previous := (List.pairwise_append.mp ordered).1
          have before : ∀ j ∈ wordSteps rest, rank j < rank i := by
            intro j member
            exact (List.pairwise_append.mp ordered).2.2 j member i (List.mem_singleton_self i)
          have unchanged (value : X) (y : Y i) :
              ((wordSteps rest).map (fun j => E j (replace i value y))).prod =
                ((wordSteps rest).map (fun j => E j value)).prod := by
            apply congrArg List.prod
            apply List.map_congr_left
            intro j member
            exact causal j i (before j member) value y
          let A := (wordSteps rest).toFinset ∩ three
          have iOutside : i ∉ A := fun member => outside (Finset.mem_inter.mp member).1
          by_cases inThree : i ∈ three
          · let H' := lmarginal (fun _ : I => (volume : Measure ℝ)) {i} H
            have measurableH' : Measurable H' :=
              measurableH.lmarginal (μ := fun _ : I => (volume : Measure ℝ)) (s := {i})
            have inner (value : X) :
                foldStep mu replace a i F value ≤
                  (C * mass) * (((wordSteps rest).map (fun j => E j value)).prod * H' (clock value)) := by
              let earlier := ((wordSteps rest).map (fun j => E j value)).prod
              let G := fun t : ℝ => H (Function.update (clock value) i t)
              have measurableG : Measurable G := measurableH.comp (measurable_update (clock value))
              have dominated : ∀ y : Y i,
                  F (replace i value y) ≤ (C * earlier) *
                    (G (time i y) * E i (replace i value y)) := by
                intro y
                have bounded := dominates (replace i value y)
                simpa only [List.map_append, List.prod_append, List.map_cons, List.map_nil,
                  List.prod_cons, List.prod_nil, mul_one, unchanged, clockReplace, G, earlier,
                  mul_assoc, mul_comm, mul_left_comm] using bounded
              calc
                _ ≤ a i * (∫⁻ y, (C * earlier) *
                    (G (time i y) * E i (replace i value y)) ∂mu i value) :=
                  mul_le_mul_right (lintegral_mono dominated) _
                _ = (C * earlier) * (a i * ∫⁻ y,
                    G (time i y) * E i (replace i value y) ∂mu i value) := by
                  rw [lintegral_const_mul' _ _
                    (ENNReal.mul_ne_top finiteC (product_finite E finite (wordSteps rest) value))]
                  dsimp only [earlier]
                  ac_rfl
                _ ≤ (C * earlier) * ((∫⁻ t : ℝ, G t ∂volume) * mass) :=
                  mul_le_mul_right (threeBound i inThree value G measurableG) _
                _ = _ := by
                  simp only [H', lmarginal_singleton, G, earlier]
                  ac_rfl
            have result := ih restSingle restOutside restMeasurable restPair nodupRest previous H'
              measurableH' (depends_marginal {i} three H dependsH) (foldStep mu replace a i F)
              (C * mass) (ENNReal.mul_ne_top finiteC finiteMass) inner x
            have setEq : (wordSteps rest ++ [i]).toFinset ∩ three = insert i A := by
              simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
                Finset.union_insert, Finset.union_empty]
              exact Finset.insert_inter_of_mem inThree
            have marginal : lmarginal (fun _ : I => (volume : Measure ℝ)) (insert i A) H (clock x) =
                lmarginal (fun _ : I => (volume : Measure ℝ)) A H' (clock x) := by
              rw [Finset.insert_eq, lmarginal_union' (fun _ : I => (volume : Measure ℝ)) H measurableH
                (Finset.disjoint_singleton_left.mpr iOutside)]
            calc
              _ = (wordSteps rest).foldr (foldStep mu replace a) (foldStep mu replace a i F) x := by
                simp only [List.foldr_append, List.foldr_cons, List.foldr_nil]
              _ ≤ (C * mass) * (((wordSteps rest).map B).prod * (mass ^ A.card *
                  lmarginal (fun _ : I => (volume : Measure ℝ)) A H' (clock x))) := result
              _ = _ := by
                rw [setEq, Finset.card_insert_of_notMem iOutside, pow_succ, marginal]
                simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil,
                  List.prod_cons, List.prod_nil, unitThree i inThree, mul_one]
                ac_rfl
          · have inner (value : X) : foldStep mu replace a i F value ≤
                (C * B i) * (((wordSteps rest).map (fun j => E j value)).prod * H (clock value)) := by
              let earlier := ((wordSteps rest).map (fun j => E j value)).prod
              have dominated : ∀ y : Y i,
                  F (replace i value y) ≤ (C * earlier) *
                    (E i (replace i value y) * H (clock value)) := by
                intro y
                have bounded := dominates (replace i value y)
                rw [clockReplace, depends_update three H dependsH inThree] at bounded
                simpa only [List.map_append, List.prod_append, List.map_cons, List.map_nil,
                  List.prod_cons, List.prod_nil, mul_one, unchanged, earlier, mul_assoc] using bounded
              calc
                _ ≤ a i * (∫⁻ y, (C * earlier) *
                    (E i (replace i value y) * H (clock value)) ∂mu i value) :=
                  mul_le_mul_right (lintegral_mono dominated) _
                _ = (C * earlier) * ((a i * ∫⁻ y, E i (replace i value y) ∂mu i value) *
                    H (clock value)) := by
                  rw [lintegral_const_mul' _ _
                      (ENNReal.mul_ne_top finiteC (product_finite E finite (wordSteps rest) value)),
                    lintegral_mul_const _ (measurableE i value)]
                  dsimp only [earlier]
                  ac_rfl
                _ ≤ (C * earlier) * (B i * H (clock value)) := by
                  exact mul_le_mul_right (mul_le_mul_left
                    (singleBound i (List.mem_append_right _ (List.mem_singleton_self _)) inThree value) _) _
                _ = _ := by dsimp only [earlier]; ac_rfl
            have result := ih restSingle restOutside restMeasurable restPair nodupRest previous H
              measurableH dependsH (foldStep mu replace a i F) (C * B i)
              (ENNReal.mul_ne_top finiteC (finiteB i)) inner x
            have setEq : (wordSteps rest ++ [i]).toFinset ∩ three = A := by
              simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
                Finset.union_insert, Finset.union_empty]
              exact Finset.insert_inter_of_notMem inThree
            calc
              _ = (wordSteps rest).foldr (foldStep mu replace a) (foldStep mu replace a i F) x := by
                simp only [List.foldr_append, List.foldr_cons, List.foldr_nil]
              _ ≤ (C * B i) * (((wordSteps rest).map B).prod * (mass ^ A.card *
                  lmarginal (fun _ : I => (volume : Measure ℝ)) A H (clock x))) := result
              _ = _ := by
                rw [setEq]
                simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil,
                  List.prod_cons, List.prod_nil, mul_one]
                ac_rfl
      | pair i j =>
          rw [wordSteps_append_pair]
          intro nodup ordered H measurableH dependsH F C finiteC dominates x
          have member : WordBlock.pair i j ∈ rest ++ [WordBlock.pair i j] :=
            List.mem_append_right _ (List.mem_singleton_self _)
          have restSingle : ∀ k, WordBlock.single k ∈ rest → k ∉ three → ∀ x,
              a k * (∫⁻ y, E k (replace k x y) ∂mu k x) ≤ B k :=
            fun k member => singleBound k (List.mem_append_left _ member)
          have restOutside : ∀ k l, WordBlock.pair k l ∈ rest → k ∉ three ∧ l ∉ three :=
            fun k l member => pairOutside k l (List.mem_append_left _ member)
          have restMeasurable : ∀ k l, WordBlock.pair k l ∈ rest → ∀ x,
              Measurable (fun y => E k (replace k x y) *
                (a l * ∫⁻ y', E l (replace l (replace k x y) y') ∂mu l (replace k x y))) :=
            fun k l member => pairMeasurable k l (List.mem_append_left _ member)
          have restPair : ∀ k l, WordBlock.pair k l ∈ rest → ∀ x,
              a k * (∫⁻ y, E k (replace k x y) *
                (a l * ∫⁻ y', E l (replace l (replace k x y) y') ∂mu l (replace k x y)) ∂mu k x) ≤
                B k * B l :=
            fun k l member => pairBound k l (List.mem_append_left _ member)
          obtain ⟨iOut, jOut⟩ := pairOutside i j member
          have nodupRest := nodup.of_append_left
          have previous := (List.pairwise_append.mp ordered).1
          have beforeBoth : ∀ k ∈ wordSteps rest, ∀ l ∈ [i, j], rank k < rank l :=
            (List.pairwise_append.mp ordered).2.2
          have beforeI : ∀ k ∈ wordSteps rest, rank k < rank i :=
            fun k member => beforeBoth k member i (List.mem_cons_self)
          have beforeJ : ∀ k ∈ wordSteps rest, rank k < rank j :=
            fun k member => beforeBoth k member j (List.mem_cons_of_mem _ (List.mem_singleton_self j))
          have iBeforeJ : rank i < rank j := by
            have pairOrdered := (List.pairwise_append.mp ordered).2.1
            exact List.rel_of_pairwise_cons pairOrdered (List.mem_singleton_self j)
          have unchangedI (value : X) (y : Y i) :
              ((wordSteps rest).map (fun k => E k (replace i value y))).prod =
                ((wordSteps rest).map (fun k => E k value)).prod := by
            apply congrArg List.prod
            apply List.map_congr_left
            intro k member
            exact causal k i (beforeI k member) value y
          have unchangedJ (value : X) (y : Y j) :
              ((wordSteps rest).map (fun k => E k (replace j value y))).prod =
                ((wordSteps rest).map (fun k => E k value)).prod := by
            apply congrArg List.prod
            apply List.map_congr_left
            intro k member
            exact causal k j (beforeJ k member) value y
          let D := fun value : X => a j * ∫⁻ y', E j (replace j value y') ∂mu j value
          have innerJ (value : X) :
              foldStep mu replace a j F value ≤
                C * (((wordSteps rest).map (fun k => E k value)).prod * E i value *
                  D value * H (clock value)) := by
            let earlier := ((wordSteps rest).map (fun k => E k value)).prod * E i value
            have earlierFinite : earlier ≠ ⊤ :=
              ENNReal.mul_ne_top (product_finite E finite (wordSteps rest) value) (finite i value)
            have dominated : ∀ y : Y j,
                F (replace j value y) ≤ (C * earlier) *
                  (E j (replace j value y) * H (clock value)) := by
              intro y
              have bounded := dominates (replace j value y)
              rw [clockReplace, depends_update three H dependsH jOut] at bounded
              simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil,
                List.prod_cons, List.prod_nil, mul_one, unchangedJ] at bounded
              rw [causal i j iBeforeJ value y] at bounded
              calc
                _ ≤ _ := bounded
                _ = _ := by dsimp only [earlier]; ac_rfl
            calc
              _ ≤ a j * (∫⁻ y, (C * earlier) *
                  (E j (replace j value y) * H (clock value)) ∂mu j value) :=
                mul_le_mul_right (lintegral_mono dominated) _
              _ = (C * earlier) * ((a j * ∫⁻ y, E j (replace j value y) ∂mu j value) *
                  H (clock value)) := by
                rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top finiteC earlierFinite),
                  lintegral_mul_const _ (measurableE j value)]
                ac_rfl
              _ = _ := by dsimp only [D, earlier]; ac_rfl
          have inner (value : X) :
              foldStep mu replace a i (foldStep mu replace a j F) value ≤
                (C * (B i * B j)) * (((wordSteps rest).map (fun k => E k value)).prod *
                  H (clock value)) := by
            let earlier := ((wordSteps rest).map (fun k => E k value)).prod
            let g := fun y : Y i => E i (replace i value y) *
              (a j * ∫⁻ y', E j (replace j (replace i value y) y') ∂mu j (replace i value y))
            have dominated : ∀ y : Y i,
                foldStep mu replace a j F (replace i value y) ≤ (C * earlier) * (g y * H (clock value)) := by
              intro y
              have bounded := innerJ (replace i value y)
              rw [clockReplace, depends_update three H dependsH iOut, unchangedI] at bounded
              calc
                _ ≤ _ := bounded
                _ = _ := by dsimp only [earlier, g, D]; ac_rfl
            calc
              _ ≤ a i * (∫⁻ y, (C * earlier) * (g y * H (clock value)) ∂mu i value) :=
                mul_le_mul_right (lintegral_mono dominated) _
              _ = (C * earlier) * ((a i * ∫⁻ y, g y ∂mu i value) * H (clock value)) := by
                rw [lintegral_const_mul' _ _
                    (ENNReal.mul_ne_top finiteC (product_finite E finite (wordSteps rest) value)),
                  lintegral_mul_const _ (pairMeasurable i j member value)]
                dsimp only [g, earlier]
                ac_rfl
              _ ≤ (C * earlier) * ((B i * B j) * H (clock value)) :=
                mul_le_mul_right (mul_le_mul_left (pairBound i j member value) _) _
              _ = _ := by dsimp only [earlier]; ac_rfl
          have result := ih restSingle restOutside restMeasurable restPair nodupRest previous H
            measurableH dependsH (foldStep mu replace a i (foldStep mu replace a j F)) (C * (B i * B j))
            (ENNReal.mul_ne_top finiteC (ENNReal.mul_ne_top (finiteB i) (finiteB j))) inner x
          have setEq : (wordSteps rest ++ [i, j]).toFinset ∩ three =
              (wordSteps rest).toFinset ∩ three := by
            ext k
            simp only [List.toFinset_append, Finset.mem_inter, Finset.mem_union, List.mem_toFinset,
              List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · rintro ⟨inside | rfl | rfl, three⟩
              · exact ⟨inside, three⟩
              · exact (iOut three).elim
              · exact (jOut three).elim
            · rintro ⟨inside, three⟩
              exact ⟨Or.inl inside, three⟩
          calc
            _ = (wordSteps rest).foldr (foldStep mu replace a)
                (foldStep mu replace a i (foldStep mu replace a j F)) x := by
              simp only [List.foldr_append, List.foldr_cons, List.foldr_nil]
            _ ≤ (C * (B i * B j)) * (((wordSteps rest).map B).prod *
                (mass ^ ((wordSteps rest).toFinset ∩ three).card *
                  lmarginal (fun _ : I => (volume : Measure ℝ)) ((wordSteps rest).toFinset ∩ three) H
                    (clock x))) := result
            _ = _ := by
              rw [setEq]
              simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil,
                List.prod_cons, List.prod_nil, mul_one]
              ac_rfl

end

end Boltzmann.Estimates.Section14ChoiceTwoClassBolRate
