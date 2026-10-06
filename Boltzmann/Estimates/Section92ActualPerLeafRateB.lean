module

public import Boltzmann.Estimates.Section92ActualTerminalTransferB
public import Boltzmann.Estimates.Section92ActualWordComponentFactorB
public import Boltzmann.Estimates.Section92ActualCoveredWord975AssemblyB

/-!
# The per-leaf (9.81) rate on the capped sector, from node and terminal costs

Locked arXiv:2408.07818v3, (9.74)–(9.81) (printed pp. 88–90), Proposition 9.8
with (9.84)–(9.85) (p. 90), Definition 9.4 (pp. 76, 83) and the count (9.54)
(pp. 84–85).

## What is proved

* Step 1, `prod_cost_le_of_unit_or_loss` and `prod_cost_le_logPower`: if every
  unit node costs at most its factor and every other node at most
  `c₁ · |log ε| ^ K₁` times its factor, with at most `k` other nodes, the
  node product is at most `c₁ ^ k · |log ε| ^ (K₁ k)` times the product of the
  factors.
* The block of each node: the node at index `n` of the actual extended prefix
  peels the `n`-th block of the reversed plan (`prefixBlockFactorB`), and the
  terminal remainder carries the block at `N = length - 1`, the first block of
  the plan; `prefixBlockFactorB_prod`: the node factors times the terminal
  factor are the whole block product. `card_prefixNodeNonUnitB_le` and
  `nonUnitCountB_le_notNormalThreeCountCore`: at most `#¬N{3}` nodes are not
  unit (`{2}` blocks and selected `{3}` blocks are unit).
* The once-gain ledger, `gain_factor_le_blockGainWeights`: by `GainPaidOnce`
  the initial gain factor of the restored source is at most the empty-end
  weight times the product of the block gain weights (`blockGainWeightB`: a
  component's weight sits on its one non-`{2}` block).
* Step 3, `sector_constant_le_nineEightyOneB`: with the Definition 9.4
  selection, node costs and a terminal cost of the (9.78) form (weighted by
  the gain weights), the (9.54) counts (`Eq954LeafCountBoundCore`), `1 ≤ ρ`,
  `lineCount ≤ 2 · atomCount + #ee` and `Bq + 1 ≤ |log ε|`, the sector constant
  `ofReal (gain · (Bq + 1) ^ lineCount) · ∏ cost · t` is at most
  `((Bq + 1) ^ 2) ^ m · |log ε| ^ (((K₁ + 1)(2 C954 + 1) + C954)(g + ρ)) ·
  ε ^ (υ g - (d - 1) b)` (by `nineSeventyEight_epsilon_factorB`; the `#ee`
  atom-free lines are paid by the (9.54) empty-end count);
  `sector_constant_le_nineEightyOneB_of_unweighted` is the same from the
  unweighted bounds.
* Step 4, `exists_actual_word_981_capped_per_leafB`: the sector constants
  feed `exists_actual_word_975_capped_assembly_of_sectorB`; with its
  Proposition 9.8 clock payment, the collision sphere masses and the two
  extended counts `UnselectedSourceAtomsCountB`, `UnselectedTerminalsCountB`,
  every leaf term is at most `|log ε| ^ (K (ρ + g)) · ε ^ (υ g - (d - 1) b) ·
  (C Δ) ^ m · ∏ X_e ^ d`, with `C = nineEightyOneConstant` (before the layer
  count) and `K = nineEightyOneLogExponent` (after it).

## The terminal

The terminal cost is a HYPOTHESIS of the (9.78) form on the first block of the
plan and the empty ends of the leaf target (one logarithmic loss for the block
and one per empty end), not the literal box cost of `eventSectorCostB`: the
literal cost is `ε ^ (-(d-1) · #lines(R_N))` times box Gaussian masses, which
exceeds that form by at least `ε ^ (-(d-1))` (see
`Section92ActualTerminalTransferB`). The terminal enters the word sector
through `actual_word_sector_le_terminal_costB`.

## Nonclaims

No node or terminal event transfer is produced here. The (9.54) counts are
hypotheses (`Eq954LeafCountBoundCore`, the per-leaf-core shape of the frozen
R4 head), and so are the extended (`{33B}`) versions of the two proved
`wordSpine` counts `card_sourceUnselectedAtoms_le` and
`card_unselectedTerminals_le`, `1 ≤ ρ` and the leaf line count
`lineCount ≤ 2 · atomCount + #ee` (all proved in `Section92ActualLeafCountsB`, which
imports this module).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualPerLeafRateB

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Statistical Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open RawIncidence
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (ChoicesB OrientationsB AnglesB)
open Section92ActualWordComponentFactorB Section92ActualCoveredWord975AssemblyB
open scoped ENNReal BigOperators

noncomputable section

/-! ## Step 1: the product of node costs -/

section ProductBound

/-- **The product of node costs.** Let `f` be nonnegative factors and `P` mark
the nodes that carry a loss, at most `k` of them below `N`. If every unmarked
node costs at most `ofReal (f j)` and every marked node at most
`ofReal a * ofReal (f j)` with `1 ≤ a`, the node product is at most
`ofReal (a ^ k) * ofReal (∏ j < N, f j)`. -/
theorem prod_cost_le_of_unit_or_loss (N k : ℕ) (cost : ℕ → ℝ≥0∞) (f : ℕ → ℝ)
    (fNonnegative : ∀ j, 0 ≤ f j) (P : ℕ → Prop) [DecidablePred P] (a : ℝ) (one_le_a : 1 ≤ a)
    (count : ((Finset.range N).filter P).card ≤ k)
    (unit : ∀ j < N, ¬ P j → cost j ≤ ENNReal.ofReal (f j))
    (loss : ∀ j < N, P j → cost j ≤ ENNReal.ofReal a * ENNReal.ofReal (f j)) :
    ∏ j ∈ Finset.range N, cost j ≤
      ENNReal.ofReal (a ^ k) * ENNReal.ofReal (∏ j ∈ Finset.range N, f j) := by
  have termwise : ∀ j ∈ Finset.range N,
      cost j ≤ (if P j then ENNReal.ofReal a else 1) * ENNReal.ofReal (f j) := by
    intro j member
    have small := Finset.mem_range.mp member
    by_cases flagged : P j
    · rw [ite_eq_left flagged]
      exact loss j small flagged
    · rw [ite_eq_right flagged, one_mul]
      exact unit j small flagged
  have aOne : 1 ≤ ENNReal.ofReal a := ENNReal.one_le_ofReal.mpr one_le_a
  calc
    ∏ j ∈ Finset.range N, cost j ≤
        ∏ j ∈ Finset.range N, (if P j then ENNReal.ofReal a else 1) * ENNReal.ofReal (f j) :=
      Finset.prod_le_prod termwise
    _ = ENNReal.ofReal a ^ ((Finset.range N).filter P).card *
          ENNReal.ofReal (∏ j ∈ Finset.range N, f j) := by
      rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
        Finset.prod_const, ENNReal.ofReal_prod_of_nonneg (fun j _ => fNonnegative j)]
    _ ≤ ENNReal.ofReal a ^ k * ENNReal.ofReal (∏ j ∈ Finset.range N, f j) :=
      mul_le_mul' (pow_le_pow_right₀ aOne count) le_rfl
    _ = ENNReal.ofReal (a ^ k) * ENNReal.ofReal (∏ j ∈ Finset.range N, f j) := by
      rw [ENNReal.ofReal_pow (zero_le_one.trans one_le_a)]

/-- **Step 1 with the logarithmic loss of (9.78).** Every marked node costs at
most `c₁ · |log ε| ^ K₁` times its factor (`1 ≤ c₁`, `0 ≤ K₁`,
`1 ≤ |log ε|`), at most `k` nodes are marked, and every unmarked node costs
at most its factor: the node product is at most
`c₁ ^ k · |log ε| ^ (K₁ k)` times the product of the factors. -/
theorem prod_cost_le_logPower (N k : ℕ) (cost : ℕ → ℝ≥0∞) (f : ℕ → ℝ)
    (fNonnegative : ∀ j, 0 ≤ f j) (P : ℕ → Prop) [DecidablePred P]
    (epsilon c₁ K₁ : ℝ) (one_le_c₁ : 1 ≤ c₁) (K₁Nonnegative : 0 ≤ K₁)
    (logOne : 1 ≤ |Real.log epsilon|)
    (count : ((Finset.range N).filter P).card ≤ k)
    (unit : ∀ j < N, ¬ P j → cost j ≤ ENNReal.ofReal (f j))
    (loss : ∀ j < N, P j → cost j ≤
      ENNReal.ofReal (c₁ * |Real.log epsilon| ^ K₁) * ENNReal.ofReal (f j)) :
    ∏ j ∈ Finset.range N, cost j ≤
      ENNReal.ofReal (c₁ ^ k * |Real.log epsilon| ^ (K₁ * k)) *
        ENNReal.ofReal (∏ j ∈ Finset.range N, f j) := by
  have logPower : 1 ≤ |Real.log epsilon| ^ K₁ := Real.one_le_rpow logOne K₁Nonnegative
  have product := prod_cost_le_of_unit_or_loss N k cost f fNonnegative P
    (c₁ * |Real.log epsilon| ^ K₁) (one_le_mul_of_one_le_of_one_le one_le_c₁ logPower) count
    unit loss
  rwa [mul_pow, ← Real.rpow_mul_natCast (abs_nonneg _)] at product

end ProductBound

/-! ## The block of each node and the non-unit nodes -/

section Blocks

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **A unit block**: a `{2}` block, or a selected `{3}` block (its node is on
the angular spine). Both carry the factor `1`; every other block carries the
logarithmic loss of (9.78). -/
def BlockUnitB {M : RawIncidence} (B : BlockB M) : Prop :=
  B.tag = .two ∨ (B.tag = .three ∧ B.select = true)

/-- A unit block carries the factor `1`. -/
theorem blockFactorB_eq_one_of_unit (output : PerLeafCore constants input)
    (leaf : Leaf output.word) {B : BlockB (output.word.target leaf.1).incidence}
    (unit : BlockUnitB B) : blockFactorB output leaf B = 1 := by
  rcases unit with two | ⟨three, selected⟩
  · exact two_block_factorB output leaf two
  · exact three_block_factorB_selected output leaf three selected

/-- The (9.78) factor of a component is nonnegative. -/
theorem componentFactorCore_nonneg (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (positive : 0 < epsilon) (i : ℕ) :
    0 ≤ componentFactorCore output leaf i := by
  unfold componentFactorCore
  split
  · exact zero_le_one
  · apply mul_nonneg
    · split_ifs
      · exact Real.rpow_nonneg positive.le _
      · exact zero_le_one
    · split_ifs
      · exact Real.rpow_nonneg positive.le _
      · exact zero_le_one

/-- The (9.78) factor of a block is nonnegative. -/
theorem blockFactorB_nonneg (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (positive : 0 < epsilon) (B : BlockB (output.word.target leaf.1).incidence) :
    0 ≤ blockFactorB output leaf B := by
  obtain ⟨atoms, tag, selected, src⟩ := B
  cases tag <;> cases selected <;>
    first
    | exact zero_le_one
    | exact componentFactorCore_nonneg output leaf positive src

/-- **The (9.78) factor of the block peeled at node `n`** of the actual
extended prefix: the `n`-th block of the reversed plan (`1` past its end).
The node at index `n` of `actualBuildPrefixFreeRemainderB` peels exactly this
block (`walk_drop` in `Section92ActualWordBuildPrefixB`); at the terminal
index `N = length - 1` it is the first block of the plan, carried by the
terminal remainder. -/
def prefixBlockFactorB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (n : ℕ) : ℝ :=
  ((refinePlanB select (outputMolecule output.word leaf)).reverse[n]?).elim 1
    (blockFactorB output leaf)

theorem prefixBlockFactorB_nonneg (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool) (positive : 0 < epsilon) (n : ℕ) :
    0 ≤ prefixBlockFactorB output leaf select n := by
  unfold prefixBlockFactorB
  cases ((refinePlanB select (outputMolecule output.word leaf)).reverse[n]?) with
  | none => exact zero_le_one
  | some B => exact blockFactorB_nonneg output leaf positive B

private theorem prod_range_getElem?_elim {α : Type*} (f : α → ℝ) :
    ∀ l : List α, ∏ j ∈ Finset.range l.length, (l[j]?).elim 1 f = (l.map f).prod
  | [] => by simp
  | a :: l => by
      rw [List.length_cons, Finset.prod_range_succ', List.map_cons, List.prod_cons,
        ← prod_range_getElem?_elim f l]
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.elim_some]
      ring

/-- **The values at the nodes times the value at the terminal are the whole
product over the plan**, for any real function of the blocks read along the
reversed plan. -/
theorem prefix_prod_elim (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (F : BlockB (output.word.target leaf.1).incidence → ℝ) :
    (∏ j ∈ Finset.range ((refinePlanB select (outputMolecule output.word leaf)).length - 1),
        ((refinePlanB select (outputMolecule output.word leaf)).reverse[j]?).elim 1 F) *
      ((refinePlanB select (outputMolecule output.word leaf)).reverse[
        (refinePlanB select (outputMolecule output.word leaf)).length - 1]?).elim 1 F =
    ((refinePlanB select (outputMolecule output.word leaf)).map F).prod := by
  have whole := prod_range_getElem?_elim F
    (refinePlanB select (outputMolecule output.word leaf)).reverse
  rw [List.length_reverse, List.map_reverse, List.prod_reverse] at whole
  rw [← whole]
  rcases Nat.eq_zero_or_pos (refinePlanB select (outputMolecule output.word leaf)).length with
    empty | positive
  · have planEmpty : refinePlanB select (outputMolecule output.word leaf) = [] :=
      List.eq_nil_of_length_eq_zero empty
    simp [planEmpty]
  · conv_rhs => rw [show (refinePlanB select (outputMolecule output.word leaf)).length =
      (refinePlanB select (outputMolecule output.word leaf)).length - 1 + 1 by omega]
    rw [Finset.prod_range_succ]

/-- **The node factors times the terminal factor are the whole block
product** of the extended refined plan. -/
theorem prefixBlockFactorB_prod (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool) :
    (∏ j ∈ Finset.range ((refinePlanB select (outputMolecule output.word leaf)).length - 1),
        prefixBlockFactorB output leaf select j) *
      prefixBlockFactorB output leaf select
        ((refinePlanB select (outputMolecule output.word leaf)).length - 1) =
    ((refinePlanB select (outputMolecule output.word leaf)).map (blockFactorB output leaf)).prod :=
  prefix_prod_elim output leaf select (blockFactorB output leaf)

/-- **Node `n` of the actual extended prefix carries a loss**: the block it
peels is not a unit block. -/
def PrefixNodeNonUnitB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (n : ℕ) : Prop :=
  ∃ B, (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B ∧
    ¬ BlockUnitB B

/-- A unit node below the plan length carries the factor `1`. -/
theorem prefixBlockFactorB_eq_one_of_unit (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool) (n : ℕ)
    (small : n < (refinePlanB select (outputMolecule output.word leaf)).length)
    (unit : ¬ PrefixNodeNonUnitB output leaf select n) :
    prefixBlockFactorB output leaf select n = 1 := by
  have lookup : (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? =
      some ((refinePlanB select (outputMolecule output.word leaf)).reverse[n]'(by
        rw [List.length_reverse]; exact small)) :=
    List.getElem?_eq_getElem _
  unfold prefixBlockFactorB
  rw [lookup, Option.elim_some]
  apply blockFactorB_eq_one_of_unit
  by_contra notUnit
  exact unit ⟨_, lookup, notUnit⟩

/-- The number of non-unit blocks of a list of refined blocks. -/
def nonUnitCountB {M : RawIncidence} (L : List (BlockB M)) : ℕ :=
  L.countP (fun B => decide (¬ BlockUnitB B))

private theorem card_filter_nonUnit {M : RawIncidence} :
    ∀ L : List (BlockB M),
      ((Finset.range L.length).filter (fun n => ∃ B, L[n]? = some B ∧ ¬ BlockUnitB B)).card =
        nonUnitCountB L
  | [] => by simp [nonUnitCountB]
  | B :: L => by
      have previous := card_filter_nonUnit L
      have headTerm : (if ∃ B', (B :: L)[0]? = some B' ∧ ¬ BlockUnitB B' then 1 else 0) =
          (if decide (¬ BlockUnitB B) = true then 1 else 0) := by
        by_cases unit : BlockUnitB B <;> simp [unit]
      have tailTerms : ∑ j ∈ Finset.range L.length,
          (if ∃ B', (B :: L)[j + 1]? = some B' ∧ ¬ BlockUnitB B' then 1 else 0) =
          ∑ j ∈ Finset.range L.length,
            (if ∃ B', L[j]? = some B' ∧ ¬ BlockUnitB B' then 1 else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rfl
      have countCons : nonUnitCountB (B :: L) =
          nonUnitCountB L + (if decide (¬ BlockUnitB B) = true then 1 else 0) := by
        unfold nonUnitCountB
        rw [List.countP_cons]
      rw [Finset.card_filter] at previous ⊢
      rw [List.length_cons, Finset.sum_range_succ', headTerm, tailTerms, countCons, ← previous]

/-- **At most the non-unit blocks of the plan carry a loss** among the nodes
below `N ≤ length`. -/
theorem card_prefixNodeNonUnitB_le (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool) (N : ℕ)
    (small : N ≤ (refinePlanB select (outputMolecule output.word leaf)).length) :
    ((Finset.range N).filter (PrefixNodeNonUnitB output leaf select)).card ≤
      nonUnitCountB (refinePlanB select (outputMolecule output.word leaf)) := by
  have whole := card_filter_nonUnit (refinePlanB select (outputMolecule output.word leaf)).reverse
  rw [List.length_reverse] at whole
  have reverseCount : nonUnitCountB (refinePlanB select (outputMolecule output.word leaf)).reverse =
      nonUnitCountB (refinePlanB select (outputMolecule output.word leaf)) :=
    List.countP_reverse
  rw [← reverseCount, ← whole]
  apply Finset.card_le_card
  intro n member
  simp only [Finset.mem_filter, Finset.mem_range] at member ⊢
  exact ⟨lt_of_lt_of_le member.1 small, member.2⟩

private theorem nonUnitCount_refineComponentB {M : RawIncidence} (b : Bool) (i : ℕ)
    (X : M.CutComponent) (three : b = true → X.IsThree) :
    nonUnitCountB (refineComponentB b i X) ≤ (if b = true then 0 else 1) := by
  cases b with
  | false =>
      rw [ite_eq_right Bool.false_ne_true]
      unfold refineComponentB
      split_ifs <;> simp [nonUnitCountB, BlockUnitB]
  | true =>
      have isThree := three rfl
      rw [ite_eq_left rfl]
      unfold refineComponentB
      split_ifs
      all_goals simp [nonUnitCountB, BlockUnitB]

private theorem nonUnitCount_refinePlanFromB {M : RawIncidence} (select : ℕ → Bool) :
    ∀ (i : ℕ) (mol : M.CutMolecule),
      (∀ (j : ℕ) (X : M.CutComponent), mol[j]? = some X → select (i + j) = true → X.IsThree) →
      nonUnitCountB (refinePlanFromB select i mol) ≤
        ∑ j ∈ Finset.range mol.length, (if select (i + j) = true then 0 else 1)
  | _, [], _ => by simp [refinePlanFromB, nonUnitCountB]
  | i, X :: rest, three => by
      have head := nonUnitCount_refineComponentB (select i) i X
        (fun flagged => three 0 X rfl (by simpa using flagged))
      have tail := nonUnitCount_refinePlanFromB select (i + 1) rest (by
        intro j Y hY flagged
        refine three (j + 1) Y (by simpa using hY) ?_
        rw [show i + (j + 1) = i + 1 + j by omega]
        exact flagged)
      have shift : ∑ j ∈ Finset.range rest.length, (if select (i + (j + 1)) = true then 0 else 1) =
          ∑ j ∈ Finset.range rest.length, (if select (i + 1 + j) = true then 0 else 1) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show i + (j + 1) = i + 1 + j by omega]
      have expand : ∑ j ∈ Finset.range (rest.length + 1), (if select (i + j) = true then 0 else 1) =
          ∑ j ∈ Finset.range rest.length, (if select (i + 1 + j) = true then 0 else 1) +
            (if select i = true then 0 else 1) := by
        simp only [Finset.sum_range_succ', shift, Nat.add_zero]
      have countAppend : nonUnitCountB (refinePlanFromB select i (X :: rest)) =
          nonUnitCountB (refineComponentB (select i) i X) +
            nonUnitCountB (refinePlanFromB select (i + 1) rest) := by
        simp only [refinePlanFromB, nonUnitCountB, List.countP_append]
      rw [countAppend, List.length_cons, expand]
      omega

/-- The number `#¬N{3}` of (9.54) on the per-leaf core: the run-output
components of the leaf that are not Definition 9.4 normal `{3}` components.
The same body as `notNormalThreeCount` of
`MixedFixedRootCompositionReorderWordCount` (`normalThreeSelect_eq_core`). -/
def notNormalThreeCountCore (output : PerLeafCore constants input) (leaf : Leaf output.word) :
    ℕ :=
  ((Finset.range (outputMolecule output.word leaf).length).filter
    (fun i => normalThreeSelectCore output leaf i = false)).card

/-- **The non-unit blocks of the Definition 9.4 plan number at most
`#¬N{3}`**: each component that is not a normal `{3}` refines into at most
one non-unit block, and a normal `{3}` into a selected (unit) block. -/
theorem nonUnitCountB_le_notNormalThreeCountCore (output : PerLeafCore constants input)
    (leaf : Leaf output.word) :
    nonUnitCountB (refinePlanB (normalThreeSelectCore output leaf)
        (outputMolecule output.word leaf)) ≤
      notNormalThreeCountCore output leaf := by
  have bound := nonUnitCount_refinePlanFromB (normalThreeSelectCore output leaf) 0
    (outputMolecule output.word leaf) (by
      intro j X hX flagged
      rw [Nat.zero_add] at flagged
      exact ((normalThreeSelectCore_selectsOnlyNormalThree output leaf) j X hX flagged).1)
  have count : ∑ j ∈ Finset.range (outputMolecule output.word leaf).length,
      (if normalThreeSelectCore output leaf (0 + j) = true then 0 else 1) =
        notNormalThreeCountCore output leaf := by
    unfold notNormalThreeCountCore
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.zero_add]
    cases normalThreeSelectCore output leaf j <;> simp
  rw [count] at bound
  exact bound

end Blocks

/-! ## The once-gain ledger on the blocks -/

section GainLedger

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- The initial-gain weight paid by the atoms of the component at a run-output
index (`1` past the end): the per-piece factor of `GainPaidOnce`. -/
def componentGainWeightCore (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (i : ℕ) : ℝ :=
  ((outputMolecule output.word leaf)[i]?).elim 1 (fun X =>
    InitialGainAllocation.weight d epsilon
      (InitialGainAllocation.onAtoms (inheritedGain output.word leaf) X.atoms))

/-- **The gain weight carried by a block**: each component's weight is carried
by its one block that is not a `{2}` block (a `{2}` component, or the second
block of a `{33A}` pair, carries none). -/
def blockGainWeightB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (B : BlockB (output.word.target leaf.1).incidence) : ℝ :=
  if B.tag = .two then 1 else componentGainWeightCore output leaf B.source

/-- The gain weight carried by the block peeled at node `n` (and at the
terminal index, by the first block of the plan). -/
def prefixGainWeightB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (n : ℕ) : ℝ :=
  ((refinePlanB select (outputMolecule output.word leaf)).reverse[n]?).elim 1
    (blockGainWeightB output leaf)

/-- The initial-gain weight paid by the original empty ends of the leaf
target: the empty factor of `GainPaidOnce`. -/
def emptyGainWeightCore (output : PerLeafCore constants input) (leaf : Leaf output.word) : ℝ :=
  InitialGainAllocation.weight d epsilon
    (InitialGainAllocation.onEmpty (inheritedGain output.word leaf))

section Bounds

variable {data : MoleculeData}

private theorem weight_nonneg (positive : 0 < epsilon)
    (paid : Finset data.incidence.BottomEnd) :
    0 ≤ InitialGainAllocation.weight d epsilon paid :=
  pow_nonneg (initialLinkFarFactor_pos positive).le _

private theorem weight_le_one (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (paid : Finset data.incidence.BottomEnd) :
    InitialGainAllocation.weight d epsilon paid ≤ 1 :=
  pow_le_one₀ (initialLinkFarFactor_pos positive).le
    (Real.rpow_le_one positive.le small (initialLinkUpsilon_pos d).le)

end Bounds

theorem componentGainWeightCore_nonneg (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (positive : 0 < epsilon) (i : ℕ) :
    0 ≤ componentGainWeightCore output leaf i := by
  unfold componentGainWeightCore
  cases (outputMolecule output.word leaf)[i]? with
  | none => exact zero_le_one
  | some X => exact weight_nonneg positive _

theorem componentGainWeightCore_le_one (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (positive : 0 < epsilon) (small : epsilon ≤ 1) (i : ℕ) :
    componentGainWeightCore output leaf i ≤ 1 := by
  unfold componentGainWeightCore
  cases (outputMolecule output.word leaf)[i]? with
  | none => exact le_rfl
  | some X => exact weight_le_one positive small _

theorem blockGainWeightB_nonneg (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (positive : 0 < epsilon)
    (B : BlockB (output.word.target leaf.1).incidence) :
    0 ≤ blockGainWeightB output leaf B := by
  unfold blockGainWeightB
  split_ifs
  · exact zero_le_one
  · exact componentGainWeightCore_nonneg output leaf positive B.source

theorem blockGainWeightB_le_one (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (B : BlockB (output.word.target leaf.1).incidence) :
    blockGainWeightB output leaf B ≤ 1 := by
  unfold blockGainWeightB
  split_ifs
  · exact le_rfl
  · exact componentGainWeightCore_le_one output leaf positive small B.source

theorem prefixGainWeightB_nonneg (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool) (positive : 0 < epsilon) (n : ℕ) :
    0 ≤ prefixGainWeightB output leaf select n := by
  unfold prefixGainWeightB
  cases ((refinePlanB select (outputMolecule output.word leaf)).reverse[n]?) with
  | none => exact zero_le_one
  | some B => exact blockGainWeightB_nonneg output leaf positive B

theorem prefixGainWeightB_le_one (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool) (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (n : ℕ) :
    prefixGainWeightB output leaf select n ≤ 1 := by
  unfold prefixGainWeightB
  cases ((refinePlanB select (outputMolecule output.word leaf)).reverse[n]?) with
  | none => exact le_rfl
  | some B => exact blockGainWeightB_le_one output leaf positive small B

theorem emptyGainWeightCore_nonneg (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (positive : 0 < epsilon) :
    0 ≤ emptyGainWeightCore output leaf :=
  weight_nonneg positive _

theorem emptyGainWeightCore_le_one (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (positive : 0 < epsilon) (small : epsilon ≤ 1) :
    emptyGainWeightCore output leaf ≤ 1 :=
  weight_le_one positive small _

/-- The blocks of one component carry at least its weight: the one non-`{2}`
block carries it, a component with only `{2}` blocks (or none) carries `1`,
and the weight is at most `1`. -/
private theorem weight_le_prod_refineComponentB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (positive : 0 < epsilon) (small : epsilon ≤ 1) (b : Bool) (k : ℕ)
    {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[k]? = some X) :
    InitialGainAllocation.weight d epsilon
        (InitialGainAllocation.onAtoms (inheritedGain output.word leaf) X.atoms) ≤
      ((refineComponentB b k X).map (blockGainWeightB output leaf)).prod := by
  have value : componentGainWeightCore output leaf k = InitialGainAllocation.weight d epsilon
      (InitialGainAllocation.onAtoms (inheritedGain output.word leaf) X.atoms) := by
    unfold componentGainWeightCore
    rw [lookup, Option.elim_some]
  have atMostOne := weight_le_one (d := d) positive small
    (InitialGainAllocation.onAtoms (inheritedGain output.word leaf) X.atoms)
  unfold refineComponentB
  split_ifs <;> simp [blockGainWeightB, value, atMostOne]

/-- **The once-gain ledger on the plan**: the per-piece gain factors of
`GainPaidOnce` are at most the product of the block gain weights. -/
theorem prod_componentGainWeight_le (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool) (positive : 0 < epsilon) (small : epsilon ≤ 1) :
    ((outputMolecule output.word leaf).map fun piece => InitialGainAllocation.weight d epsilon
        (InitialGainAllocation.onAtoms (inheritedGain output.word leaf) piece.atoms)).prod ≤
      ((refinePlanB select (outputMolecule output.word leaf)).map
        (blockGainWeightB output leaf)).prod := by
  have general : ∀ (k : ℕ) (mol : (output.word.target leaf.1).incidence.CutMolecule),
      (∀ j, j < mol.length → mol[j]? = (outputMolecule output.word leaf)[k + j]?) →
      (mol.map fun piece => InitialGainAllocation.weight d epsilon
          (InitialGainAllocation.onAtoms (inheritedGain output.word leaf) piece.atoms)).prod ≤
        ((refinePlanFromB select k mol).map (blockGainWeightB output leaf)).prod := by
    intro k mol
    induction mol generalizing k with
    | nil => intro _; simp [refinePlanFromB]
    | cons X rest previous =>
        intro suffix
        have lookup : (outputMolecule output.word leaf)[k]? = some X := by
          have here := suffix 0 (by simp)
          simpa using here.symm
        have tail := previous (k + 1) (by
          intro j small'
          have shifted := suffix (j + 1) (by simp; omega)
          simpa [show k + (j + 1) = k + 1 + j by omega] using shifted)
        simp only [refinePlanFromB, List.map_cons, List.prod_cons, List.map_append,
          List.prod_append]
        exact mul_le_mul (weight_le_prod_refineComponentB output leaf positive small (select k) k
            lookup) tail
          (List.prod_nonneg fun x member => by
            obtain ⟨piece, _, rfl⟩ := List.mem_map.mp member
            exact weight_nonneg positive _)
          (List.prod_nonneg fun x member => by
            obtain ⟨B, _, rfl⟩ := List.mem_map.mp member
            exact blockGainWeightB_nonneg output leaf positive B)
  unfold refinePlanB
  exact general 0 _ (fun j _ => by simp)

/-- **The initial gain factor is paid once, by the empty ends and the blocks**
(`GainPaidOnce` with `prod_componentGainWeight_le`). -/
theorem gain_factor_le_blockGainWeights (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool) (positive : 0 < epsilon) (small : epsilon ≤ 1) :
    source.gain.factor d epsilon ≤
      emptyGainWeightCore output leaf *
        ((refinePlanB select (outputMolecule output.word leaf)).map
          (blockGainWeightB output leaf)).prod := by
  rw [(output.paidOnce leaf).2.2]
  exact mul_le_mul_of_nonneg_left
    (prod_componentGainWeight_le output leaf select positive small)
    (emptyGainWeightCore_nonneg output leaf positive)

end GainLedger

/-! ## The (9.54) counts on the per-leaf core -/

section Counts

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- The number of atoms the leaf's deletion prefix deletes (the form of
`leafDeletedCount` in the frozen R4 head `Section92Eq954BoundStatement`). -/
def leafDeletedCountCore (output : PerLeafCore constants input) (leaf : Leaf output.word) : ℕ :=
  source.molecule.data.incidence.atomCount - (output.word.target leaf.1).incidence.atomCount

/-- **The (9.54) counts of one word leaf, on the per-leaf core**: the shape of
`Eq954LeafCountBound` of the frozen R4 head (`Section92Eq954BoundStatement`,
cc/r4-t1), with its universal constant as the parameter `C954` (the R4 value
is `eq954Constant`). `#¬N{3}`, the deleted atoms and the empty ends are each
at most `C954 · (#good + ρ)`. -/
structure Eq954LeafCountBoundCore (C954 : ℕ) (output : PerLeafCore constants input)
    (leaf : Leaf output.word) : Prop where
  /-- `#¬N{3} ≤ C954 · (#good + ρ)`, the head count of (9.54). -/
  notNormalThree_le : notNormalThreeCountCore output leaf ≤
    C954 * (goodCount input output.word leaf + source.definition71Rho)
  /-- The deletion-prefix count `≤ C954 · (#good + ρ)`. -/
  deleted_le : leafDeletedCountCore output leaf ≤
    C954 * (goodCount input output.word leaf + source.definition71Rho)
  /-- The empty-end count `#ee ≤ C954 · (#good + ρ)`. -/
  emptyEnd_le : GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence ≤
    C954 * (goodCount input output.word leaf + source.definition71Rho)

end Counts

/-! ## Step 3: the sector constant -/

section SectorConstant

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **The sector constant of (9.79)–(9.80) on one word leaf, with the
once-gain ledger.** With the Definition 9.4 selection, let every unit node
cost at most `1`; let every other node, weighted by the initial-gain weight of
its block (`prefixGainWeightB`), cost at most `c₁ · |log ε| ^ K₁` times the
(9.78) factor of its block; and let the terminal, weighted by the gain weights
of the first block and of the empty ends, cost at most
`(c₁ · |log ε| ^ K₁) ^ (1 + #ee)` (one loss for the first block and one per
empty end it carries) times the factor of the first block and the empty-end
factors of the leaf target. Under the (9.54) counts, `1 ≤ ρ` (p. 90: "since
`ρ > 0`") and the line count `lineCount ≤ 2 · atomCount + #ee` of the leaf
(`source_lineCount_le_leaf` in `Section92ActualLeafCountsB`: an empty end is an
atom-free line), for `0 < ε ≤ 1`, `1 ≤ |log ε|`, `c₁ ≤ |log ε|` and
`Bq + 1 ≤ |log ε|`, the restored source constant times the node costs times the
terminal cost is at most
`((Bq + 1) ^ 2) ^ m · |log ε| ^ (((K₁ + 1)(2 C954 + 1) + C954)(#good + ρ)) ·
ε ^ (υ · #good - (d - 1) · #bad)`: the `#ee` extra lines cost
`(Bq + 1) ^ #ee ≤ |log ε| ^ (C954 (#good + ρ))` by (9.54). The initial gain
factor of the restored source is spent on the weights by `GainPaidOnce`
(`gain_factor_le_blockGainWeights`),
so a good factor `ε ^ υ` paid by an initial gain need not be produced by the
node integral. -/
theorem sector_constant_le_nineEightyOneB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (positive : 0 < epsilon) (small : epsilon ≤ 1) (logOne : 1 ≤ |Real.log epsilon|)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (c₁ K₁ : ℝ) (one_le_c₁ : 1 ≤ c₁) (K₁Nonnegative : 0 ≤ K₁)
    (logLarge : c₁ ≤ |Real.log epsilon|) (BqLog : Bq + 1 ≤ |Real.log epsilon|) (C954 : ℕ)
    (cost : ℕ → ℝ≥0∞) (t : ℝ≥0∞)
    (unitNodes : ∀ n < (refinePlanB (normalThreeSelectCore output leaf)
        (outputMolecule output.word leaf)).length - 1,
      ¬ PrefixNodeNonUnitB output leaf (normalThreeSelectCore output leaf) n → cost n ≤ 1)
    (lossNodes : ∀ n < (refinePlanB (normalThreeSelectCore output leaf)
        (outputMolecule output.word leaf)).length - 1,
      PrefixNodeNonUnitB output leaf (normalThreeSelectCore output leaf) n →
        ENNReal.ofReal (prefixGainWeightB output leaf (normalThreeSelectCore output leaf) n) *
            cost n ≤
          ENNReal.ofReal (c₁ * |Real.log epsilon| ^ K₁) *
            ENNReal.ofReal (prefixBlockFactorB output leaf (normalThreeSelectCore output leaf) n))
    (terminalBound : ENNReal.ofReal (prefixGainWeightB output leaf
          (normalThreeSelectCore output leaf) ((refinePlanB (normalThreeSelectCore output leaf)
            (outputMolecule output.word leaf)).length - 1) * emptyGainWeightCore output leaf) * t ≤
      ENNReal.ofReal ((c₁ * |Real.log epsilon| ^ K₁) ^
        (1 + GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence)) *
      ENNReal.ofReal (prefixBlockFactorB output leaf (normalThreeSelectCore output leaf)
          ((refinePlanB (normalThreeSelectCore output leaf)
            (outputMolecule output.word leaf)).length - 1) *
        ∏ e ∈ (output.word.target leaf.1).incidence.edgeFinset, emptyEndFactorCore output leaf e))
    (count954 : Eq954LeafCountBoundCore C954 output leaf)
    (rhoPositive : 1 ≤ source.definition71Rho)
    (linesBound : source.molecule.data.incidence.lineCount ≤
      2 * source.molecule.data.incidence.atomCount +
        GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence) :
    ENNReal.ofReal (source.gain.factor d epsilon *
        (Bq + 1) ^ source.molecule.data.incidence.lineCount) *
      (∏ j ∈ Finset.range ((refinePlanB (normalThreeSelectCore output leaf)
        (outputMolecule output.word leaf)).length - 1), cost j) * t ≤
    ENNReal.ofReal (((Bq + 1) ^ 2) ^ source.molecule.data.incidence.atomCount *
      |Real.log epsilon| ^ (((K₁ + 1) * (2 * (C954 : ℝ) + 1) + (C954 : ℝ)) *
        ((goodCount input output.word leaf : ℝ) + (source.definition71Rho : ℝ))) *
      epsilon ^ (upsilon d * (goodCount input output.word leaf : ℝ) -
        ((d : ℝ) - 1) * (badCount output.word leaf : ℝ))) := by
  set select := normalThreeSelectCore output leaf with selectDef
  set plan := refinePlanB select (outputMolecule output.word leaf) with planDef
  set N := plan.length - 1 with NDef
  set L := |Real.log epsilon| with LDef
  set f := prefixBlockFactorB output leaf select with fDef
  set pw := prefixGainWeightB output leaf select with pwDef
  set We := emptyGainWeightCore output leaf with WeDef
  set E := ∏ e ∈ (output.word.target leaf.1).incidence.edgeFinset,
    emptyEndFactorCore output leaf e with EDef
  set k := ((Finset.range N).filter (PrefixNodeNonUnitB output leaf select)).card with kDef
  set g := goodCount input output.word leaf with gDef
  set ρ := source.definition71Rho with ρDef
  set m := source.molecule.data.incidence.atomCount with mDef
  set e := upsilon d * (g : ℝ) - ((d : ℝ) - 1) * (badCount output.word leaf : ℝ) with eDef
  set ee := GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence with eeDef
  have LPositive : 0 < L := zero_lt_one.trans_le logOne
  have fNonnegative : ∀ j, 0 ≤ f j := fun j => prefixBlockFactorB_nonneg output leaf select
    positive j
  have pwNonnegative : ∀ j, 0 ≤ pw j := fun j => prefixGainWeightB_nonneg output leaf select
    positive j
  have pwOne : ∀ j, pw j ≤ 1 := fun j => prefixGainWeightB_le_one output leaf select positive
    small j
  have WeNonnegative : 0 ≤ We := emptyGainWeightCore_nonneg output leaf positive
  -- Step 1 on the weighted nodes.
  have unitBound : ∀ j < N, ¬ PrefixNodeNonUnitB output leaf select j →
      ENNReal.ofReal (pw j) * cost j ≤ ENNReal.ofReal (f j) := by
    intro j below notLoss
    have one : f j = 1 := prefixBlockFactorB_eq_one_of_unit output leaf select j
      (lt_of_lt_of_le below (Nat.sub_le _ 1)) notLoss
    rw [one, ENNReal.ofReal_one]
    exact mul_le_one' (ENNReal.ofReal_le_one.mpr (pwOne j)) (unitNodes j below notLoss)
  have nodes := prod_cost_le_logPower N k (fun j => ENNReal.ofReal (pw j) * cost j) f
    fNonnegative (PrefixNodeNonUnitB output leaf select) epsilon c₁ K₁ one_le_c₁ K₁Nonnegative
    logOne le_rfl unitBound lossNodes
  -- The restored source constant, its gain spent on the weights.
  have ledger : source.gain.factor d epsilon ≤
      We * ((∏ j ∈ Finset.range N, pw j) * pw N) := by
    have whole := prefix_prod_elim output leaf select (blockGainWeightB output leaf)
    have bound := gain_factor_le_blockGainWeights output leaf select positive small
    rw [← whole] at bound
    exact bound
  have BqOne : 1 ≤ Bq + 1 := by linarith
  have pwProductNonnegative : 0 ≤ ∏ j ∈ Finset.range N, pw j :=
    Finset.prod_nonneg fun j _ => pwNonnegative j
  have powerSourceNonnegative : 0 ≤ ((Bq + 1) ^ 2) ^ m :=
    pow_nonneg (pow_nonneg (by linarith) 2) m
  -- The source lines: `#lines ≤ 2 · #atoms + #ee`, the empty ends paid by (9.54).
  have lines : (Bq + 1) ^ source.molecule.data.incidence.lineCount ≤
      ((Bq + 1) ^ 2) ^ m * L ^ ((C954 : ℝ) * ((g : ℝ) + (ρ : ℝ))) := by
    have emptyReal : ((ee : ℕ) : ℝ) ≤ (C954 : ℝ) * ((g : ℝ) + (ρ : ℝ)) := by
      exact_mod_cast count954.emptyEnd_le
    calc
      (Bq + 1) ^ source.molecule.data.incidence.lineCount ≤ (Bq + 1) ^ (2 * m + ee) :=
        pow_le_pow_right₀ BqOne linesBound
      _ = ((Bq + 1) ^ 2) ^ m * (Bq + 1) ^ ee := by rw [pow_add, pow_mul]
      _ ≤ ((Bq + 1) ^ 2) ^ m * L ^ ee :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) BqLog _) powerSourceNonnegative
      _ = ((Bq + 1) ^ 2) ^ m * L ^ ((ee : ℕ) : ℝ) := by rw [Real.rpow_natCast]
      _ ≤ ((Bq + 1) ^ 2) ^ m * L ^ ((C954 : ℝ) * ((g : ℝ) + (ρ : ℝ))) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le logOne emptyReal)
          powerSourceNonnegative
  set A := ((Bq + 1) ^ 2) ^ m * L ^ ((C954 : ℝ) * ((g : ℝ) + (ρ : ℝ))) with ADef
  have sourceNonnegative : 0 ≤ A :=
    mul_nonneg powerSourceNonnegative (Real.rpow_nonneg LPositive.le _)
  have sourceConstant : source.gain.factor d epsilon *
      (Bq + 1) ^ source.molecule.data.incidence.lineCount ≤
      A * ((∏ j ∈ Finset.range N, pw j) * (pw N * We)) := by
    calc
      source.gain.factor d epsilon * (Bq + 1) ^ source.molecule.data.incidence.lineCount ≤
          (We * ((∏ j ∈ Finset.range N, pw j) * pw N)) * A :=
        mul_le_mul ledger lines (pow_nonneg (by linarith) _)
          (mul_nonneg WeNonnegative (mul_nonneg pwProductNonnegative (pwNonnegative N)))
      _ = A * ((∏ j ∈ Finset.range N, pw j) * (pw N * We)) := by ring
  -- The (9.79) epsilon factor.
  have epsilonFactor : (∏ j ∈ Finset.range N, f j) * (f N * E) = epsilon ^ e := by
    rw [← mul_assoc, prefixBlockFactorB_prod output leaf select]
    exact nineSeventyEight_epsilon_factorB output leaf positive
  -- The logarithmic count.
  have countBound : k + (1 + ee) ≤ (2 * C954 + 1) * (g + ρ) := by
    have nonUnit := card_prefixNodeNonUnitB_le output leaf select N (Nat.sub_le _ 1)
    have plan954 := nonUnitCountB_le_notNormalThreeCountCore output leaf
    have head := count954.notNormalThree_le
    have empty := count954.emptyEnd_le
    calc
      k + (1 + ee) ≤ C954 * (g + ρ) + ((g + ρ) + C954 * (g + ρ)) := by
        apply Nat.add_le_add
        · exact nonUnit.trans (plan954.trans head)
        · apply Nat.add_le_add
          · omega
          · exact empty
      _ = (2 * C954 + 1) * (g + ρ) := by ring
  have countReal : ((k + (1 + ee) : ℕ) : ℝ) ≤
      (2 * (C954 : ℝ) + 1) * ((g : ℝ) + (ρ : ℝ)) := by
    exact_mod_cast countBound
  have lossPower : c₁ ^ k * L ^ (K₁ * k) * (c₁ * L ^ K₁) ^ (1 + ee) ≤
      L ^ ((K₁ + 1) * (2 * (C954 : ℝ) + 1) * ((g : ℝ) + (ρ : ℝ))) := by
    have LK : 0 ≤ L ^ K₁ := Real.rpow_nonneg LPositive.le K₁
    calc
      c₁ ^ k * L ^ (K₁ * k) * (c₁ * L ^ K₁) ^ (1 + ee) =
          (c₁ * L ^ K₁) ^ (k + (1 + ee)) := by
        rw [Real.rpow_mul_natCast LPositive.le, ← mul_pow, ← pow_add]
      _ ≤ (L * L ^ K₁) ^ (k + (1 + ee)) :=
        pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans one_le_c₁) LK)
          (mul_le_mul_of_nonneg_right logLarge LK) _
      _ = L ^ ((K₁ + 1) * ((k + (1 + ee) : ℕ) : ℝ)) := by
        rw [Real.rpow_mul_natCast LPositive.le, Real.rpow_add LPositive, Real.rpow_one,
          mul_comm L]
      _ ≤ L ^ ((K₁ + 1) * (2 * (C954 : ℝ) + 1) * ((g : ℝ) + (ρ : ℝ))) := by
        apply Real.rpow_le_rpow_of_exponent_le logOne
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left countReal (by linarith)
  have epsilonNonnegative : 0 ≤ epsilon ^ e := Real.rpow_nonneg positive.le e
  have prodNonnegative : 0 ≤ ∏ j ∈ Finset.range N, f j :=
    Finset.prod_nonneg fun j _ => fNonnegative j
  have powerNonnegative : 0 ≤ c₁ ^ k * L ^ (K₁ * k) :=
    mul_nonneg (pow_nonneg (zero_le_one.trans one_le_c₁) k) (Real.rpow_nonneg LPositive.le _)
  have lossNonnegative : 0 ≤ (c₁ * L ^ K₁) ^ (1 + ee) :=
    pow_nonneg (mul_nonneg (zero_le_one.trans one_le_c₁) (Real.rpow_nonneg LPositive.le K₁)) _
  have regroup : ENNReal.ofReal (A *
        ((∏ j ∈ Finset.range N, pw j) * (pw N * We))) * (∏ j ∈ Finset.range N, cost j) * t =
      ENNReal.ofReal A *
        (∏ j ∈ Finset.range N, ENNReal.ofReal (pw j) * cost j) *
        (ENNReal.ofReal (pw N * We) * t) := by
    rw [Finset.prod_mul_distrib, ← ENNReal.ofReal_prod_of_nonneg (fun j _ => pwNonnegative j),
      ENNReal.ofReal_mul sourceNonnegative, ENNReal.ofReal_mul pwProductNonnegative]
    ring
  calc
    ENNReal.ofReal (source.gain.factor d epsilon *
          (Bq + 1) ^ source.molecule.data.incidence.lineCount) *
        (∏ j ∈ Finset.range N, cost j) * t ≤
        ENNReal.ofReal (A *
          ((∏ j ∈ Finset.range N, pw j) * (pw N * We))) * (∏ j ∈ Finset.range N, cost j) * t :=
      mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal sourceConstant) le_rfl) le_rfl
    _ = ENNReal.ofReal A *
          (∏ j ∈ Finset.range N, ENNReal.ofReal (pw j) * cost j) *
          (ENNReal.ofReal (pw N * We) * t) := regroup
    _ ≤ ENNReal.ofReal A *
          (ENNReal.ofReal (c₁ ^ k * L ^ (K₁ * k)) *
            ENNReal.ofReal (∏ j ∈ Finset.range N, f j)) *
          (ENNReal.ofReal ((c₁ * L ^ K₁) ^ (1 + ee)) * ENNReal.ofReal (f N * E)) :=
      mul_le_mul' (mul_le_mul' le_rfl nodes) terminalBound
    _ = ENNReal.ofReal (A *
          (c₁ ^ k * L ^ (K₁ * k) * (c₁ * L ^ K₁) ^ (1 + ee)) *
          ((∏ j ∈ Finset.range N, f j) * (f N * E))) := by
      rw [ENNReal.ofReal_mul (mul_nonneg sourceNonnegative
          (mul_nonneg powerNonnegative lossNonnegative)),
        ENNReal.ofReal_mul sourceNonnegative,
        ENNReal.ofReal_mul powerNonnegative, ENNReal.ofReal_mul prodNonnegative]
      ring
    _ ≤ ENNReal.ofReal (((Bq + 1) ^ 2) ^ m *
          L ^ (((K₁ + 1) * (2 * (C954 : ℝ) + 1) + (C954 : ℝ)) * ((g : ℝ) + (ρ : ℝ))) *
          epsilon ^ e) := by
      rw [epsilonFactor]
      apply ENNReal.ofReal_le_ofReal
      have split : L ^ (((K₁ + 1) * (2 * (C954 : ℝ) + 1) + (C954 : ℝ)) * ((g : ℝ) + (ρ : ℝ))) =
          L ^ ((K₁ + 1) * (2 * (C954 : ℝ) + 1) * ((g : ℝ) + (ρ : ℝ))) *
            L ^ ((C954 : ℝ) * ((g : ℝ) + (ρ : ℝ))) := by
        rw [add_mul, Real.rpow_add LPositive]
      rw [split]
      calc
        A * (c₁ ^ k * L ^ (K₁ * k) * (c₁ * L ^ K₁) ^ (1 + ee)) * epsilon ^ e ≤
            A * L ^ ((K₁ + 1) * (2 * (C954 : ℝ) + 1) * ((g : ℝ) + (ρ : ℝ))) * epsilon ^ e :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lossPower sourceNonnegative)
            epsilonNonnegative
        _ = ((Bq + 1) ^ 2) ^ m * (L ^ ((K₁ + 1) * (2 * (C954 : ℝ) + 1) * ((g : ℝ) + (ρ : ℝ))) *
              L ^ ((C954 : ℝ) * ((g : ℝ) + (ρ : ℝ)))) * epsilon ^ e := by
          rw [ADef]
          ring

/-- **The sector constant without the gain ledger**: the unweighted node and
terminal bounds (the costs alone at most `c₁ · |log ε| ^ K₁`, resp.
`(c₁ · |log ε| ^ K₁) ^ (1 + #ee)`, times their factors) imply the weighted ones,
since every gain weight is at most one. They demand that every good factor
`ε ^ υ`, including one paid by an initial gain, be produced by a node or the
terminal. -/
theorem sector_constant_le_nineEightyOneB_of_unweighted
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (positive : 0 < epsilon) (small : epsilon ≤ 1) (logOne : 1 ≤ |Real.log epsilon|)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (c₁ K₁ : ℝ) (one_le_c₁ : 1 ≤ c₁) (K₁Nonnegative : 0 ≤ K₁)
    (logLarge : c₁ ≤ |Real.log epsilon|) (BqLog : Bq + 1 ≤ |Real.log epsilon|) (C954 : ℕ)
    (cost : ℕ → ℝ≥0∞) (t : ℝ≥0∞)
    (unitNodes : ∀ n < (refinePlanB (normalThreeSelectCore output leaf)
        (outputMolecule output.word leaf)).length - 1,
      ¬ PrefixNodeNonUnitB output leaf (normalThreeSelectCore output leaf) n → cost n ≤ 1)
    (lossNodes : ∀ n < (refinePlanB (normalThreeSelectCore output leaf)
        (outputMolecule output.word leaf)).length - 1,
      PrefixNodeNonUnitB output leaf (normalThreeSelectCore output leaf) n →
        cost n ≤ ENNReal.ofReal (c₁ * |Real.log epsilon| ^ K₁) *
          ENNReal.ofReal (prefixBlockFactorB output leaf (normalThreeSelectCore output leaf) n))
    (terminalBound : t ≤ ENNReal.ofReal ((c₁ * |Real.log epsilon| ^ K₁) ^
        (1 + GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence)) *
      ENNReal.ofReal (prefixBlockFactorB output leaf (normalThreeSelectCore output leaf)
          ((refinePlanB (normalThreeSelectCore output leaf)
            (outputMolecule output.word leaf)).length - 1) *
        ∏ e ∈ (output.word.target leaf.1).incidence.edgeFinset, emptyEndFactorCore output leaf e))
    (count954 : Eq954LeafCountBoundCore C954 output leaf)
    (rhoPositive : 1 ≤ source.definition71Rho)
    (linesBound : source.molecule.data.incidence.lineCount ≤
      2 * source.molecule.data.incidence.atomCount +
        GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence) :
    ENNReal.ofReal (source.gain.factor d epsilon *
        (Bq + 1) ^ source.molecule.data.incidence.lineCount) *
      (∏ j ∈ Finset.range ((refinePlanB (normalThreeSelectCore output leaf)
        (outputMolecule output.word leaf)).length - 1), cost j) * t ≤
    ENNReal.ofReal (((Bq + 1) ^ 2) ^ source.molecule.data.incidence.atomCount *
      |Real.log epsilon| ^ (((K₁ + 1) * (2 * (C954 : ℝ) + 1) + (C954 : ℝ)) *
        ((goodCount input output.word leaf : ℝ) + (source.definition71Rho : ℝ))) *
      epsilon ^ (upsilon d * (goodCount input output.word leaf : ℝ) -
        ((d : ℝ) - 1) * (badCount output.word leaf : ℝ))) := by
  refine sector_constant_le_nineEightyOneB output leaf positive small logOne Bq BqNonnegative c₁
    K₁ one_le_c₁ K₁Nonnegative logLarge BqLog C954 cost t unitNodes ?_ ?_ count954 rhoPositive
    linesBound
  · intro n below loss
    refine le_trans ?_ (lossNodes n below loss)
    calc
      ENNReal.ofReal (prefixGainWeightB output leaf (normalThreeSelectCore output leaf) n) *
          cost n ≤ 1 * cost n :=
        mul_le_mul' (ENNReal.ofReal_le_one.mpr
          (prefixGainWeightB_le_one output leaf _ positive small n)) le_rfl
      _ = cost n := one_mul _
  · refine le_trans ?_ terminalBound
    calc
      ENNReal.ofReal (prefixGainWeightB output leaf (normalThreeSelectCore output leaf)
            ((refinePlanB (normalThreeSelectCore output leaf)
              (outputMolecule output.word leaf)).length - 1) *
          emptyGainWeightCore output leaf) * t ≤ 1 * t :=
        mul_le_mul' (ENNReal.ofReal_le_one.mpr ((mul_le_of_le_one_left
          (emptyGainWeightCore_nonneg output leaf positive)
          (prefixGainWeightB_le_one output leaf _ positive small _)).trans
          (emptyGainWeightCore_le_one output leaf positive small))) le_rfl
      _ = t := one_mul _

end SectorConstant

/-! ## Step 4: the per-leaf (9.81) bound on the capped sector -/

section PerLeaf

/-- The clock constant of the Proposition 9.8 payment in
`exists_actual_word_975_capped_assembly_of_sectorB`: `γ ^ (-1/2) · c₂(Γ)`. -/
def clockConstant (Gamma : ℕ) (gamma : ℝ) : ℝ :=
  (Real.sqrt gamma)⁻¹ *
    (let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
     let A := c * (1 + 8 * (Gamma : ℝ))
     Real.exp (64 * A ^ 3) * c)

theorem clockConstant_nonneg (Gamma : ℕ) (gamma : ℝ) : 0 ≤ clockConstant Gamma gamma := by
  unfold clockConstant
  have c := ActualAncestorWeightSummability.ancestorWeightConstant_nonneg
  exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (mul_nonneg (Real.exp_pos _).le (by linarith))

/-- The logarithmic exponent of the clock payment of
`exists_actual_word_975_capped_assembly_of_sectorB`; it depends on the layer
count. -/
def clockLogExponent (d layers : ℕ) (Cv : ℝ) : ℝ :=
  max (max 0 Cv + 2) (((2 * (((10 * d) ^ 2) ^ layers * (10 * d)) + 3 : ℕ) : ℝ) + 1)

theorem clockLogExponent_nonneg (d layers : ℕ) (Cv : ℝ) : 0 ≤ clockLogExponent d layers Cv := by
  unfold clockLogExponent
  exact le_max_of_le_left (by have := le_max_left 0 Cv; linarith)

/-- **The constant `C` of (9.81)**, chosen before the layer count: the clock
constant, the restored source constant per atom `(Bq + 1) ^ 2`, the
end-radius sector constant `(6 e^{2π}) ^ (5d)` and the collision sphere
mass (at least one). -/
def nineEightyOneConstant (d Gamma : ℕ) (gamma Bq : ℝ) : ℝ :=
  clockConstant Gamma gamma * (Bq + 1) ^ 2 * (6 * Real.exp (2 * Real.pi)) ^ (5 * d) *
    max 1 (HardSphere.collisionSphereMeasure d Set.univ).toReal

/-- **The logarithmic exponent `K` of (9.81)**, chosen after the layer count:
the clock exponent on `ρ + |A|`, the sector exponent `(K₁ + 1)(2 C954 + 1) + C954`
(the last `C954` pays the empty-end lines of the restored source factor) and the
end-radius exponent on the unselected terminals. -/
def nineEightyOneLogExponent (d layers C954 : ℕ) (Cv K₁ : ℝ) : ℝ :=
  clockLogExponent d layers Cv * (1 + 3 * (C954 : ℝ)) +
    ((K₁ + 1) * (2 * (C954 : ℝ) + 1) + (C954 : ℝ)) +
    3 * (1 + 8 * (d : ℝ) * max 0 Cv) * (C954 : ℝ)

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

-- copy of the private endRadiusSector in Section92ActualCoveredWord975AssemblyB
/-- The original end-radius sector on the all-edge chart. -/
def endRadiusSectorB (X : ↥source.molecule.data.incidence.endEdges → ℝ) :
    Set (Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :=
  {raw | ∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(raw.1 edge.1).2‖ ≤ X edge}

-- copy of the private fullVelocityCap in Section92ActualCoveredWord975AssemblyB
/-- The full velocity cap on the all-edge chart. -/
def fullVelocityCapB (Cv : ℝ) :
    Set (Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :=
  {raw | ∀ edge : source.molecule.data.incidence.Edge,
    ‖(raw.1 edge).2‖ ≤ |Real.log p.epsilon| ^ Cv}

-- copy of the private cappedRadiusPayload in Section92ActualCoveredWord975AssemblyB
/-- The radius-and-cap restricted covered weighted payload of the capped (9.75)
assembly. -/
def cappedRadiusPayloadB (X : ↥source.molecule.data.incidence.endEdges → ℝ) (Cv beta : ℝ) :
    Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞ :=
  (endRadiusSectorB (source := source) (d := d) X).indicator
    ((fullVelocityCapB (p := p) (source := source) (d := d) Cv).indicator
      (Section92ActualCoveredWordGaussianAmplitude.coveredWeightedPlusPayload p hd two f0 finite
        input beta))

/-- **The selected-complement count of the clock budget, on the extended
co-spine** (`|A| ≤ 2 · #¬N{3}`, p. 90, plus the atoms deleted by the leaf's
deletion prefix): the `{33B}` analog of `card_sourceUnselectedAtoms_le`
(`MixedFixedRootCompositionReorderWordCount`, proved for `wordSpine` without
`{33B}` components), not yet ported to `outputCoSpineBCore`. -/
def UnselectedSourceAtomsCountB {epsilon : ℝ} {input : QualifiedSourceInput source family d epsilon}
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) : Prop :=
  ((Finset.univ : Finset source.molecule.data.incidence.Atom) \
      Section92ActualSelectedAtomsB.sourceSelectedAtomsB output leaf select noTwo).card ≤
    2 * notNormalThreeCountCore output leaf + leafDeletedCountCore output leaf

/-- **The unselected terminals of (9.73), on the extended co-spine**: at most
`2 · #¬N{3} + #ee`. The `{33B}` analog of `card_unselectedTerminals_le`
(`MixedFixedRootCompositionReorderWordTerminalCount`, proved for `wordSpine`
without `{33B}` components), not yet ported to `outputCoSpineBCore`. -/
def UnselectedTerminalsCountB {epsilon : ℝ} {input : QualifiedSourceInput source family d epsilon}
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) : Prop :=
  (Finset.univ \ Section92ActualSelectedAtomsB.selectedTerminalComponentsB
      (outputCoSpineBCore output leaf select noTwo).2).card ≤
    2 * notNormalThreeCountCore output leaf +
      GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence

/-- **The per-leaf (9.81) bound on the capped sector.** One epsilon threshold
is chosen before all parameters; for every source the SAME full-speed `B` of
Proposition 9.8 pays every omitted clock domain once. For every output, with
the Definition 9.4 selection on every leaf, node transfers and a terminal
transfer at the fold parameter `gammaFold` with the (9.78) costs of
`sector_constant_le_nineEightyOneB` (unit nodes at most `1`; every other node,
weighted by its block's initial-gain weight, at most `c₁ · |log ε| ^ K₁` times
its factor; the terminal, weighted by the gain weights of the first block and
the empty ends, at most `(c₁ · |log ε| ^ K₁) ^ (1 + #ee)` times the factor of
the first block and the empty-end factors), the (9.54) counts, the two extended counts
`UnselectedSourceAtomsCountB` and `UnselectedTerminalsCountB`, `1 ≤ ρ`, the line
count `lineCount ≤ 2 · atomCount + #ee` of every leaf and `Bq + 1 ≤ |log ε|`,
the normalized original integral of the
radius-and-cap restricted covered payload is at most the sum over the word
leaves of
`|log ε| ^ (K (ρ + #good)) · ε ^ (υ · #good - (d - 1) · #bad) · (C Δ) ^ m ·
∏ X_e ^ d`, with `C = nineEightyOneConstant d Γ γ Bq` (no layer count) and
`K = nineEightyOneLogExponent d layers C954 Cv K₁`. -/
theorem exists_actual_word_981_capped_per_leafB
    (layers Gamma : ℕ) (Delta : PositiveLayerWidth) (Cv beta gamma : ℝ)
    (dimension : 2 ≤ d) (betaPositive : 0 < beta)
    (gammaPositive : 0 < gamma) (gammaUpper : gamma ≤ 1)
    (gammaReserve : gamma ≤ beta / 40) (C954 : ℕ) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (p : Proposition325Parameters) (_dimensionEq : p.scaleDimension = d)
        (_layersEq : p.L = layers) (_GammaEq : p.Gamma = Gamma), p.epsilon ≤ epsilon0 →
      ∀ (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
        (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
        (source : InitialGainMolecule) (family : Family) (constants : Constants)
        (input : QualifiedSourceInput source family d p.epsilon)
        (capLayer : PositiveCumulantLayerIndex p.L),
      (source.ExactIsFRepresentative (p.fParameters capLayer) ∨
        source.ExactIsFErrorRepresentativeBounded (p.fParameters capLayer)) →
      ∃ B : ℝ, 1 ≤ B ∧
        ∀ (output : PerLeafCore constants input)
          (noTwo : source.molecule.data.incidence.NoTwoOvSegments),
          ThirtyThreeBSeparatedOnRestrictionCore output →
          input.tau = p.tau → p.tau.1 ≤ Delta.1 →
        ∀ (q : TimeDependentDensity d) (ell : ℕ)
          (before : ActualCoveredProposition61Before p dimension two f0 finite beta q ell)
          (highest : source.molecule.data.layers.bounds.ellHi ≤ ell),
        ∀ (T : ℝ), (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T →
        ∀ (Bq : ℝ), 0 ≤ Bq →
          (∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq) →
        ∀ (gammaFold : ℝ), gammaFold ≤ beta / 10 →
        ∀ (c₁ K₁ : ℝ), 1 ≤ c₁ → 0 ≤ K₁ → c₁ ≤ |Real.log p.epsilon| →
          Bq + 1 ≤ |Real.log p.epsilon| →
        ∀ (cost : Leaf output.word → ℕ → ℝ≥0∞) (t : Leaf output.word → ℝ≥0∞),
          (∀ (leaf : Leaf output.word)
            (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
            (choices : ChoicesB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2)
            (orientations : OrientationsB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2)
            (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
            (theta : AnglesB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2 d)
            (n : ℕ) (more : n + 1 < (refinePlanB (normalThreeSelectCore output leaf)
              (outputMolecule output.word leaf)).length),
            Section92ActualEventFoldB.PrefixNodeTransferB p dimension two f0 finite output leaf
              (normalThreeSelectCore output leaf) noTwo choices orientations schedule theta beta
              Bq gammaFold q ell before highest alpha Cv n more (cost leaf n)) →
          (∀ (leaf : Leaf output.word)
            (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
            (choices : ChoicesB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2)
            (orientations : OrientationsB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2)
            (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
            (theta : AnglesB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2 d),
            Section92ActualTerminalTransferB.PrefixTerminalTransferB p dimension two f0 finite
              output leaf (normalThreeSelectCore output leaf) noTwo choices orientations schedule
              theta beta Bq gammaFold q ell before highest alpha Cv (t leaf)) →
          (∀ (leaf : Leaf output.word),
            ∀ n < (refinePlanB (normalThreeSelectCore output leaf)
                (outputMolecule output.word leaf)).length - 1,
              ¬ PrefixNodeNonUnitB output leaf (normalThreeSelectCore output leaf) n →
                cost leaf n ≤ 1) →
          (∀ (leaf : Leaf output.word),
            ∀ n < (refinePlanB (normalThreeSelectCore output leaf)
                (outputMolecule output.word leaf)).length - 1,
              PrefixNodeNonUnitB output leaf (normalThreeSelectCore output leaf) n →
                ENNReal.ofReal (prefixGainWeightB output leaf
                    (normalThreeSelectCore output leaf) n) * cost leaf n ≤
                  ENNReal.ofReal (c₁ * |Real.log p.epsilon| ^ K₁) *
                    ENNReal.ofReal (prefixBlockFactorB output leaf
                      (normalThreeSelectCore output leaf) n)) →
          (∀ (leaf : Leaf output.word),
            ENNReal.ofReal (prefixGainWeightB output leaf (normalThreeSelectCore output leaf)
                ((refinePlanB (normalThreeSelectCore output leaf)
                  (outputMolecule output.word leaf)).length - 1) *
                emptyGainWeightCore output leaf) * t leaf ≤
              ENNReal.ofReal ((c₁ * |Real.log p.epsilon| ^ K₁) ^
                (1 + GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence)) *
              ENNReal.ofReal (prefixBlockFactorB output leaf (normalThreeSelectCore output leaf)
                  ((refinePlanB (normalThreeSelectCore output leaf)
                    (outputMolecule output.word leaf)).length - 1) *
                ∏ e ∈ (output.word.target leaf.1).incidence.edgeFinset,
                  emptyEndFactorCore output leaf e)) →
          (∀ (leaf : Leaf output.word), Eq954LeafCountBoundCore C954 output leaf) →
          (∀ (leaf : Leaf output.word), UnselectedSourceAtomsCountB output leaf
            (normalThreeSelectCore output leaf) noTwo) →
          (∀ (leaf : Leaf output.word), UnselectedTerminalsCountB output leaf
            (normalThreeSelectCore output leaf) noTwo) →
          1 ≤ source.definition71Rho →
          (∀ (leaf : Leaf output.word), source.molecule.data.incidence.lineCount ≤
            2 * source.molecule.data.incidence.atomCount +
              GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence) →
          ∀ (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
            (X : ↥source.molecule.data.incidence.endEdges → ℝ), (∀ edge, 1 ≤ X edge) →
            ENNReal.ofReal (definition73AssociatedEpsilonFactor
                d source.molecule.data.incidence p.epsilon) *
              ∫⁻ state, cappedRadiusPayloadB p dimension two f0 finite (input := input) X Cv beta
                  state
                ∂sourceSchedule.definition73ScheduledRegularJointMeasure input.presentations
                  p.epsilon ≤
            ∑ leaf : Leaf output.word, ENNReal.ofReal
              (|Real.log p.epsilon| ^ (nineEightyOneLogExponent d layers C954 Cv K₁ *
                  ((source.definition71Rho : ℝ) + (goodCount input output.word leaf : ℝ))) *
                p.epsilon ^ (upsilon d * (goodCount input output.word leaf : ℝ) -
                  ((d : ℝ) - 1) * (badCount output.word leaf : ℝ)) *
                (nineEightyOneConstant d Gamma gamma Bq * (Delta.1 : ℝ)) ^
                  source.molecule.data.incidence.atomCount *
                ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d) := by
  obtain ⟨epsilon0, positive0, assembly⟩ :=
    exists_actual_word_975_capped_assembly_of_sectorB
      layers Gamma Delta Cv beta gamma dimension betaPositive gammaPositive gammaUpper gammaReserve
  refine ⟨min epsilon0 (Real.exp (-1)), lt_min positive0 (Real.exp_pos _), ?_⟩
  intro p dimensionEq layersEq GammaEq small two f0 finite source family constants input capLayer
    member
  have smallAssembly : p.epsilon ≤ epsilon0 := small.trans (min_le_left _ _)
  have smallLog : p.epsilon ≤ Real.exp (-1) := small.trans (min_le_right _ _)
  have epsilonPositive : 0 < p.epsilon := p.epsilon_positive
  have epsilonOne : p.epsilon ≤ 1 :=
    smallLog.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have logOne : 1 ≤ |Real.log p.epsilon| := by
    have logLe : Real.log p.epsilon ≤ -1 := (Real.log_le_iff_le_exp epsilonPositive).mpr smallLog
    rw [abs_of_neg (by linarith)]
    linarith
  obtain ⟨B, oneB, clocks, perOutput⟩ := assembly p dimensionEq layersEq GammaEq smallAssembly
    two f0 finite source family constants input capLayer member
  refine ⟨B, oneB, ?_⟩
  intro output noTwo separated tau_same tauRange q ell before highest T horizon Bq BqNonnegative
    solutionBound gammaFold gammaFoldUpper c₁ K₁ one_le_c₁ K₁Nonnegative logLarge BqLog cost t
    transfer terminal unitNodes lossNodes terminalBound count954 sourceCount terminalCount
    rhoPositive linesBound sourceSchedule X one
  -- The sector constant of every leaf.
  let Csec := fun leaf : Leaf output.word =>
    ENNReal.ofReal (source.gain.factor d p.epsilon *
        (Bq + 1) ^ source.molecule.data.incidence.lineCount) *
      (∏ j ∈ Finset.range ((refinePlanB (normalThreeSelectCore output leaf)
        (outputMolecule output.word leaf)).length - 1), cost leaf j) * t leaf
  have sectorConstant := fun leaf : Leaf output.word =>
    sector_constant_le_nineEightyOneB output leaf epsilonPositive epsilonOne logOne Bq
      BqNonnegative c₁ K₁ one_le_c₁ K₁Nonnegative logLarge BqLog C954 (cost leaf) (t leaf)
      (unitNodes leaf) (lossNodes leaf) (terminalBound leaf) (count954 leaf) rhoPositive
      (linesBound leaf)
  have finiteSec : ∀ leaf, Csec leaf ≠ ⊤ := fun leaf =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (sectorConstant leaf)
  have sectors := fun leaf : Leaf output.word =>
    Section92ActualTerminalTransferB.actual_word_sector_le_terminal_costB p dimension two f0
      finite output leaf (normalThreeSelectCore output leaf) noTwo beta betaPositive.le gammaFold
      gammaFoldUpper q ell before highest Bq Cv (cost leaf) (transfer leaf) (t leaf)
      (terminal leaf)
  have bound := perOutput output (normalThreeSelectCore output) noTwo separated tau_same q ell
    before highest T horizon Bq BqNonnegative solutionBound Csec finiteSec sectors sourceSchedule
    X one
  refine bound.trans ?_
  apply Finset.sum_le_sum
  intro leaf _
  -- The per-leaf term.
  set L := |Real.log p.epsilon| with LDef
  set m := source.molecule.data.incidence.atomCount with mDef
  set g := goodCount input output.word leaf with gDef
  set ρ := source.definition71Rho with ρDef
  set e := upsilon d * (g : ℝ) - ((d : ℝ) - 1) * (badCount output.word leaf : ℝ) with eDef
  set spine := (outputCoSpineBCore output leaf (normalThreeSelectCore output leaf) noTwo).2
    with spineDef
  set omitted := (Finset.univ : Finset source.molecule.data.incidence.Atom) \
    Section92ActualSelectedAtomsB.sourceSelectedAtomsB output leaf
      (normalThreeSelectCore output leaf) noTwo with omittedDef
  set u := (Finset.univ \ Section92ActualSelectedAtomsB.selectedTerminalComponentsB spine).card
    with uDef
  set P := ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d with PDef
  set σ' := max 1 (HardSphere.collisionSphereMeasure d Set.univ).toReal with σDef
  set KB := clockLogExponent d layers Cv with KBDef
  set a := 1 + 8 * (d : ℝ) * max 0 Cv with aDef
  set Ks := (K₁ + 1) * (2 * (C954 : ℝ) + 1) + (C954 : ℝ) with KsDef
  set cc := clockConstant Gamma gamma with ccDef
  set c₃ := (6 * Real.exp (2 * Real.pi)) ^ (5 * d) with c₃Def
  set Δ := (Delta.1 : ℝ) with ΔDef
  have LPositive : 0 < L := zero_lt_one.trans_le logOne
  have ΔNonnegative : 0 ≤ Δ := NNReal.coe_nonneg _
  have ccNonnegative : 0 ≤ cc := clockConstant_nonneg Gamma gamma
  have KBNonnegative : 0 ≤ KB := clockLogExponent_nonneg d layers Cv
  have aNonnegative : 0 ≤ a := by
    have : 0 ≤ max 0 Cv := le_max_left 0 Cv
    have dNonnegative : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    positivity
  have σOne : 1 ≤ σ' := le_max_left _ _
  have c₃Nonnegative : 0 ≤ c₃ := pow_nonneg (by positivity) _
  have PNonnegative : 0 ≤ P :=
    Finset.prod_nonneg fun edge _ => pow_nonneg (zero_le_one.trans (one edge)) d
  have epsilonPowerNonnegative : 0 ≤ p.epsilon ^ e := Real.rpow_nonneg epsilonPositive.le e
  have AbNonnegative : 0 ≤ ((Bq + 1) ^ 2) ^ m := pow_nonneg (pow_nonneg (by linarith) 2) m
  -- The clock payment of Proposition 9.8.
  have tauLe : input.tau.1 ≤ Delta.1 := by rw [tau_same]; exact tauRange
  have clock := clocks input.tau tauLe omitted
  -- The collision sphere mass of the selected terminals.
  have selectedCard :
      (Section92ActualSelectedAtomsB.selectedTerminalComponentsB spine).card ≤ m := by
    rw [Section92ActualSelectedAtomsB.card_selectedTerminalComponentsB,
      ← Section92ActualSelectedAtomsB.card_selectedAtomsB]
    have mapped : (Section92ActualSelectedAtomsB.sourceSelectedAtomsB output leaf
        (normalThreeSelectCore output leaf) noTwo).card =
        (Section92ActualSelectedAtomsB.selectedAtomsB spine).card := Finset.card_map _
    rw [← mapped]
    calc
      _ ≤ (Finset.univ : Finset source.molecule.data.incidence.Atom).card := Finset.card_le_univ _
      _ = m := by simp [mDef]
  have sphere : (Measure.pi (fun _ : ↥(Section92ActualSelectedAtomsB.selectedTerminalComponentsB
      spine) => HardSphere.collisionSphereMeasure d)) Set.univ ≤ ENNReal.ofReal (σ' ^ m) := by
    rw [Measure.pi_univ, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    have sphereLe : HardSphere.collisionSphereMeasure d Set.univ ≤ ENNReal.ofReal σ' := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top (HardSphere.collisionSphereMeasure d) Set.univ)]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
    have oneLe : 1 ≤ ENNReal.ofReal σ' := ENNReal.one_le_ofReal.mpr σOne
    calc
      HardSphere.collisionSphereMeasure d Set.univ ^
          (Section92ActualSelectedAtomsB.selectedTerminalComponentsB spine).card ≤
          ENNReal.ofReal σ' ^
            (Section92ActualSelectedAtomsB.selectedTerminalComponentsB spine).card :=
        pow_le_pow_left₀ zero_le sphereLe _
      _ ≤ ENNReal.ofReal σ' ^ m := pow_le_pow_right₀ oneLe selectedCard
      _ = ENNReal.ofReal (σ' ^ m) := (ENNReal.ofReal_pow (zero_le_one.trans σOne) m).symm
  -- The (9.54) counts of the clock and end-radius exponents.
  have counts := count954 leaf
  have omittedCount : (omitted.card : ℝ) ≤ 3 * (C954 : ℝ) * ((g : ℝ) + (ρ : ℝ)) := by
    have natural : omitted.card ≤ 3 * C954 * (g + ρ) := by
      have bound := sourceCount leaf
      have head := counts.notNormalThree_le
      have deleted := counts.deleted_le
      calc
        omitted.card ≤ 2 * notNormalThreeCountCore output leaf + leafDeletedCountCore output leaf :=
          bound
        _ ≤ 2 * (C954 * (g + ρ)) + C954 * (g + ρ) :=
          Nat.add_le_add (Nat.mul_le_mul_left 2 head) deleted
        _ = 3 * C954 * (g + ρ) := by ring
    exact_mod_cast natural
  have terminalCountReal : (u : ℝ) ≤ 3 * (C954 : ℝ) * ((g : ℝ) + (ρ : ℝ)) := by
    have natural : u ≤ 3 * C954 * (g + ρ) := by
      have bound := terminalCount leaf
      have head := counts.notNormalThree_le
      have empty := counts.emptyEnd_le
      calc
        u ≤ 2 * notNormalThreeCountCore output leaf +
            GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence := bound
        _ ≤ 2 * (C954 * (g + ρ)) + C954 * (g + ρ) :=
          Nat.add_le_add (Nat.mul_le_mul_left 2 head) empty
        _ = 3 * C954 * (g + ρ) := by ring
    exact_mod_cast natural
  have exponentBound : KB * ((ρ : ℝ) + (omitted.card : ℝ)) + Ks * ((g : ℝ) + (ρ : ℝ)) +
      a * (u : ℝ) ≤ nineEightyOneLogExponent d layers C954 Cv K₁ * ((ρ : ℝ) + (g : ℝ)) := by
    have gNonnegative : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    have h1 : KB * (omitted.card : ℝ) ≤ KB * (3 * (C954 : ℝ) * ((g : ℝ) + (ρ : ℝ))) :=
      mul_le_mul_of_nonneg_left omittedCount KBNonnegative
    have h2 : a * (u : ℝ) ≤ a * (3 * (C954 : ℝ) * ((g : ℝ) + (ρ : ℝ))) :=
      mul_le_mul_of_nonneg_left terminalCountReal aNonnegative
    have h3 : KB * (ρ : ℝ) ≤ KB * ((g : ℝ) + (ρ : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) KBNonnegative
    calc
      KB * ((ρ : ℝ) + (omitted.card : ℝ)) + Ks * ((g : ℝ) + (ρ : ℝ)) + a * (u : ℝ) =
          KB * (ρ : ℝ) + KB * (omitted.card : ℝ) + Ks * ((g : ℝ) + (ρ : ℝ)) + a * (u : ℝ) := by
        ring
      _ ≤ KB * ((g : ℝ) + (ρ : ℝ)) + KB * (3 * (C954 : ℝ) * ((g : ℝ) + (ρ : ℝ))) +
          Ks * ((g : ℝ) + (ρ : ℝ)) + a * (3 * (C954 : ℝ) * ((g : ℝ) + (ρ : ℝ))) := by
        linarith
      _ = nineEightyOneLogExponent d layers C954 Cv K₁ * ((ρ : ℝ) + (g : ℝ)) := by
        simp only [nineEightyOneLogExponent, ← KBDef, ← aDef, ← KsDef]
        ring
  -- Assembly of the four factors.
  have clockNonnegative : 0 ≤ (cc * Δ) ^ m * L ^ (KB * ((ρ : ℝ) + (omitted.card : ℝ))) :=
    mul_nonneg (pow_nonneg (mul_nonneg ccNonnegative ΔNonnegative) m)
      (Real.rpow_nonneg LPositive.le _)
  have sectorNonnegative : 0 ≤ ((Bq + 1) ^ 2) ^ m *
      L ^ (Ks * ((g : ℝ) + (ρ : ℝ))) * p.epsilon ^ e :=
    mul_nonneg (mul_nonneg AbNonnegative (Real.rpow_nonneg LPositive.le _))
      epsilonPowerNonnegative
  have radiusNonnegative : 0 ≤ c₃ ^ m * L ^ (a * (u : ℝ)) * P :=
    mul_nonneg (mul_nonneg (pow_nonneg c₃Nonnegative m) (Real.rpow_nonneg LPositive.le _))
      PNonnegative
  have sectorLe : Csec leaf ≤ ENNReal.ofReal (((Bq + 1) ^ 2) ^ m *
      L ^ (Ks * ((g : ℝ) + (ρ : ℝ))) * p.epsilon ^ e) := by
    exact sectorConstant leaf
  calc
    ENNReal.ofReal B * Csec leaf * ENNReal.ofReal (c₃ ^ m * L ^ (a * (u : ℝ)) * P) *
        volume (ActualProjectedClockDomain.projectedDomain source.molecule.data.layers
          input.tau omitted) *
        (Measure.pi (fun _ : ↥(Section92ActualSelectedAtomsB.selectedTerminalComponentsB spine) =>
          HardSphere.collisionSphereMeasure d)) Set.univ =
        (ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
          source.molecule.data.layers input.tau omitted)) * Csec leaf *
          ENNReal.ofReal (c₃ ^ m * L ^ (a * (u : ℝ)) * P) *
          (Measure.pi (fun _ : ↥(Section92ActualSelectedAtomsB.selectedTerminalComponentsB spine) =>
            HardSphere.collisionSphereMeasure d)) Set.univ := by
      ring
    _ ≤ ENNReal.ofReal ((cc * Δ) ^ m * L ^ (KB * ((ρ : ℝ) + (omitted.card : ℝ)))) *
          ENNReal.ofReal (((Bq + 1) ^ 2) ^ m * L ^ (Ks * ((g : ℝ) + (ρ : ℝ))) * p.epsilon ^ e) *
          ENNReal.ofReal (c₃ ^ m * L ^ (a * (u : ℝ)) * P) * ENNReal.ofReal (σ' ^ m) :=
      mul_le_mul' (mul_le_mul' (mul_le_mul' clock sectorLe) le_rfl) sphere
    _ = ENNReal.ofReal ((cc * Δ) ^ m * L ^ (KB * ((ρ : ℝ) + (omitted.card : ℝ))) *
          (((Bq + 1) ^ 2) ^ m * L ^ (Ks * ((g : ℝ) + (ρ : ℝ))) * p.epsilon ^ e) *
          (c₃ ^ m * L ^ (a * (u : ℝ)) * P) * σ' ^ m) := by
      rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg clockNonnegative sectorNonnegative)
          radiusNonnegative),
        ENNReal.ofReal_mul (mul_nonneg clockNonnegative sectorNonnegative),
        ENNReal.ofReal_mul clockNonnegative]
    _ ≤ ENNReal.ofReal (L ^ (nineEightyOneLogExponent d layers C954 Cv K₁ *
          ((ρ : ℝ) + (g : ℝ))) * p.epsilon ^ e *
          (nineEightyOneConstant d Gamma gamma Bq * Δ) ^ m * P) := by
      apply ENNReal.ofReal_le_ofReal
      have split : L ^ (KB * ((ρ : ℝ) + (omitted.card : ℝ)) + Ks * ((g : ℝ) + (ρ : ℝ)) +
          a * (u : ℝ)) = L ^ (KB * ((ρ : ℝ) + (omitted.card : ℝ))) *
            L ^ (Ks * ((g : ℝ) + (ρ : ℝ))) * L ^ (a * (u : ℝ)) := by
        rw [Real.rpow_add LPositive, Real.rpow_add LPositive]
      have constantSplit : (nineEightyOneConstant d Gamma gamma Bq * Δ) ^ m =
          (cc * Δ) ^ m * ((Bq + 1) ^ 2) ^ m * c₃ ^ m * σ' ^ m := by
        simp only [nineEightyOneConstant, ← ccDef, ← c₃Def, ← σDef]
        rw [← mul_pow, ← mul_pow, ← mul_pow]
        ring
      have monotone : L ^ (KB * ((ρ : ℝ) + (omitted.card : ℝ)) + Ks * ((g : ℝ) + (ρ : ℝ)) +
          a * (u : ℝ)) ≤ L ^ (nineEightyOneLogExponent d layers C954 Cv K₁ *
            ((ρ : ℝ) + (g : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le logOne exponentBound
      have constantNonnegative : 0 ≤ (cc * Δ) ^ m * ((Bq + 1) ^ 2) ^ m * c₃ ^ m * σ' ^ m :=
        mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg ccNonnegative ΔNonnegative) m)
          AbNonnegative) (pow_nonneg c₃Nonnegative m)) (pow_nonneg (zero_le_one.trans σOne) m)
      calc
        (cc * Δ) ^ m * L ^ (KB * ((ρ : ℝ) + (omitted.card : ℝ))) *
            (((Bq + 1) ^ 2) ^ m * L ^ (Ks * ((g : ℝ) + (ρ : ℝ))) * p.epsilon ^ e) *
            (c₃ ^ m * L ^ (a * (u : ℝ)) * P) * σ' ^ m =
            L ^ (KB * ((ρ : ℝ) + (omitted.card : ℝ)) + Ks * ((g : ℝ) + (ρ : ℝ)) +
              a * (u : ℝ)) * p.epsilon ^ e *
              ((cc * Δ) ^ m * ((Bq + 1) ^ 2) ^ m * c₃ ^ m * σ' ^ m) * P := by
          rw [split]
          ring
        _ ≤ L ^ (nineEightyOneLogExponent d layers C954 Cv K₁ * ((ρ : ℝ) + (g : ℝ))) *
              p.epsilon ^ e * ((cc * Δ) ^ m * ((Bq + 1) ^ 2) ^ m * c₃ ^ m * σ' ^ m) * P := by
          apply mul_le_mul_of_nonneg_right _ PNonnegative
          apply mul_le_mul_of_nonneg_right _ constantNonnegative
          exact mul_le_mul_of_nonneg_right monotone epsilonPowerNonnegative
        _ = L ^ (nineEightyOneLogExponent d layers C954 Cv K₁ * ((ρ : ℝ) + (g : ℝ))) *
              p.epsilon ^ e * (nineEightyOneConstant d Gamma gamma Bq * Δ) ^ m * P := by
          rw [constantSplit]

end PerLeaf

end

end Boltzmann.Estimates.Section92ActualPerLeafRateB
