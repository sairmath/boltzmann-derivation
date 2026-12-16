module

public import Boltzmann.Main.BlueprintActualCoveredTheoremOneFromCandidateLeafSum
public import Boltzmann.Estimates.Section92ActualLeafCountsB

/-!
# The final Section 9.2 assembly: the per-candidate leaf-sum producer

Locked arXiv:2408.07818v3: the velocity cut of printed p. 86, the dyadic end radii (9.67)–(9.71)
(p. 88), the per-sector bound (9.75) and its combination (9.80) (p. 89), the per-leaf (9.81),
the paragraph after it and Part 6 (p. 90), and the count (9.54) (pp. 84–85).

## What is proved

* `candidateOriginalPlusIntegral_eq_scheduled`: a candidate's whole PLUS integral on the
  original full regular associated measure is `ofReal (ε-factor) · ∫⁻ ofReal (Q ∘ chart⁻¹)` on
  the scheduled regular joint measure of the SAME schedule and presentations. The three actual
  candidate inputs carry the original full chart, presentations, physical width and density
  (all definitional), so this is the normalized integral of `input.originalPlusQ` of the `{33B}`
  chain, which `original_plus_lintegral_eq_covered_payload` turns into the covered payload.
* `normalized_originalPlus_le_leafScalar_sum_of_capped`: from a capped per-leaf bound of the
  (9.81) form (the conclusion of `exists_actual_word_981_capped_per_leafB`), the payload of
  weight `0` is summed over the dyadic end radii (`full_le_dyadic_capped_sum`,
  `5 · reserve ≤ β`), each leaf paying `endDyadicConstant ^ #ends` by
  `dyadicFactor ^ m · |log ε| ^ (2 C954 (ρ + #good))` (`endDyadicConstant_pow_le_leaf`:
  `#ends ≤ 2 #lines`, `#lines ≤ 2 m + #ee`, (9.54)); the velocity tail keeps
  `e^{-reserve |log ε|^{2Cv}}`, is bounded crudely and lies below the floor
  `ε^{υ m} · min 1 (C Δ) ^ m` of ONE leaf scalar (`tail_le_floor`), because the (9.81) epsilon
  exponent is at most `υ m` (`leafExponent_le_upsilon_mul_atomCount`: good empty ends are
  empty ends, `υ ≤ d - 1`, and the run output has nonempty pairwise disjoint components); one
  more logarithm pays it (`two_mul_leafScalar_le`, `1 ≤ ρ`). A word without leaves has an empty
  variable space.
* `cappedLeafSumInput_of_transfers`: the capped per-leaf bound from the unweighted event fold
  (`exists_actual_word_981_capped_per_leafB`), its counting hypotheses discharged by
  `Section92ActualLeafCountsB`.
* `candidateLeafSums_of_capped`: the three per-candidate leaf sums at the nonempty roots;
  `uniformActualCandidateLeafSumProducer_of_inputs` (the frozen head),
  `uniformActualCandidateLeafSumProducerBounded_of_inputs` (the bounded head below), its consumer
  `uniformActualImageCandidateRateProducerScaledPositive_of_leafSumBounded`, and Theorem 1:
  `theoremOneClassicalExplicitRateStatement_of_ninePointTwoInputs`.

## The named inputs

* `CappedLeafSumInput`: the per-leaf sector bound in the capped (9.81) form, the only analytic
  field; `cappedLeafSumInput_of_transfers` derives it from `NodeTerminalTransfersInput` (the
  node and terminal transfers with their (9.78) costs, in the exact shape of
  `exists_actual_word_981_capped_per_leafB`), and a weighted fold with the same conclusion can
  supply it without changing anything else.
* `Eq954RegularInput`, `Eq954ErrorInput` / `Eq954ErrorInputOn`: the (9.54) counts of R4 on the
  per-leaf cores of the actual Outputs with the lower no-weak export.

## Mismatches found

* The tail-absorbed full assemblies (`Section92ActualCoveredWordVelocityTailB`) end with
  `+ ofReal (ε ^ N)`, `N` fixed before `ε`. A leaf scalar can be as small as `ε^{υ m} (C Δ)^m`
  with `m` up to `|log ε| ^ S`, so no fixed `N` fits a per-candidate leaf sum. The composition
  here does not use them: dyadic sum, crude tail and `tail_le_floor` (the reserve beats
  `ε^{-(d-1) #lines} C^{#lines}` and the floor since `m, #lines ≤ |log ε| ^ S`, `S + 2 ≤ 2 Cv`).
* The frozen error heads (`LaterErrorCandidateLeafSum`, `FirstErrorCandidateLeafSum`) quantify
  every Output constant AFTER `K`. With the error loss `C* · |H|`, (9.51) bounds `#bad` only by
  `|H| + #good + C* |H| / (d - 1)`, so the (9.54) constant, hence `K`, depends on `C*`:
  `Eq954ErrorInput` (one `C954` for all constants) is the input the frozen head needs and is not
  expected to hold. The additive fix is `UniformActualCandidateLeafSumProducerBounded` (error
  Outputs with `C* ≤ cStarBound`, `cStarBound` after the layer count and before `K`), consumed
  exactly like the frozen head, since the Proposition 9.7 export constants depend on the layer
  count only.

## Nonclaims

None of the named inputs is proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualNinePointTwoAssembly

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Kinetic Proposition97Qualified
open RawIncidence
open Section92ActualCandidateLeafSum
open scoped ENNReal BigOperators

noncomputable section

/-! ## The components of a run output are nonempty and at most the source atoms -/

section Components

open RawIncidence.OperationTree

variable {M : RawIncidence} {V : Type}

/-- Every component of a cut molecule has atoms. -/
def AllComponentsNonempty (mol : M.CutMolecule) : Prop :=
  ∀ C ∈ mol, C.atoms ≠ ∅

theorem allComponentsNonempty_optional (C : M.CutComponent) :
    AllComponentsNonempty (CutMolecule.optional C) := by
  intro X member
  by_cases empty : C.atoms = ∅
  · rw [CutMolecule.optional_of_eq C empty] at member
    simp at member
  · rw [CutMolecule.optional_of_ne C empty, List.mem_singleton] at member
    rw [member]
    exact empty

theorem allComponentsNonempty_cutAt {mol : M.CutMolecule} (nonempty : AllComponentsNonempty mol)
    (i : ℕ) (A : Finset M.Atom) : AllComponentsNonempty (mol.cutAt i A) := by
  unfold CutMolecule.cutAt
  cases mol[i]? with
  | none => exact nonempty
  | some C =>
      intro X member
      simp only [List.mem_append] at member
      rcases member with ((inTake | inPiece) | inRemainder) | inDrop
      · exact nonempty X (List.mem_of_mem_take inTake)
      · exact allComponentsNonempty_optional _ X inPiece
      · exact allComponentsNonempty_optional _ X inRemainder
      · exact nonempty X (List.mem_of_mem_drop inDrop)

/-- Cuts and splittings keep every component nonempty. -/
theorem allComponentsNonempty_run :
    ∀ {t : OperationTree M V} (b : Branch t) (s : State M V),
      AllComponentsNonempty s.molecule → AllComponentsNonempty (b.run s).molecule
  | _, Branch.leaf, _, nonempty => nonempty
  | OperationTree.cut i A _, Branch.cut b, s, nonempty => by
      rw [Branch.run]
      exact allComponentsNonempty_run b _ (allComponentsNonempty_cutAt nonempty i A)
  | OperationTree.split _ _ _, Branch.split _ b, _, nonempty => by
      rw [Branch.run]
      exact allComponentsNonempty_run b _ nonempty

private theorem mem_foldr_union {α β : Type*} [DecidableEq α] (f : β → Finset α) (a : α) :
    ∀ l : List β, a ∈ l.foldr (fun x acc => f x ∪ acc) ∅ → ∃ y ∈ l, a ∈ f y
  | [], member => by simp at member
  | x :: l, member => by
      simp only [List.foldr_cons, Finset.mem_union] at member
      rcases member with here | there
      · exact ⟨x, by simp, here⟩
      · obtain ⟨y, inside, value⟩ := mem_foldr_union f a l there
        exact ⟨y, by simp [inside], value⟩

/-- Pairwise disjoint nonempty finite sets are at most as many as the cardinality of their
union. -/
theorem length_le_card_foldr_union {α β : Type*} [DecidableEq α] (f : β → Finset α) :
    ∀ l : List β, l.Pairwise (fun x y => Disjoint (f x) (f y)) → (∀ x ∈ l, f x ≠ ∅) →
      l.length ≤ (l.foldr (fun x acc => f x ∪ acc) ∅).card
  | [], _, _ => by simp
  | x :: l, pairwise, nonempty => by
      rw [List.pairwise_cons] at pairwise
      have rest := length_le_card_foldr_union f l pairwise.2
        (fun y inside => nonempty y (by simp [inside]))
      have disjoint : Disjoint (f x) (l.foldr (fun x acc => f x ∪ acc) ∅) := by
        rw [Finset.disjoint_left]
        intro a here there
        obtain ⟨y, inside, value⟩ := mem_foldr_union f a l there
        exact Finset.disjoint_left.mp (pairwise.1 y inside) here value
      have positive : 0 < (f x).card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (nonempty x (by simp)))
      simp only [List.foldr_cons, List.length_cons]
      rw [Finset.card_union_of_disjoint disjoint]
      omega

end Components

section Counting

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- The run output of a word leaf has only nonempty components. -/
theorem outputMolecule_allComponentsNonempty (word : Word source d) (leaf : Leaf word) :
    AllComponentsNonempty (outputMolecule word leaf) :=
  allComponentsNonempty_run leaf.2 _ (allComponentsNonempty_optional _)

/-- **The run output of a leaf has at most as many components as the source has atoms**: its
components are nonempty and pairwise disjoint (the once-gain ledger), the target atoms are
retained source atoms. -/
theorem length_outputMolecule_le_atomCount (output : PerLeafCore constants input)
    (leaf : Leaf output.word) :
    (outputMolecule output.word leaf).length ≤ source.molecule.data.incidence.atomCount := by
  have disjointList := (output.paidOnce leaf).1
  have union := length_le_card_foldr_union
    (fun C : (output.word.target leaf.1).incidence.CutComponent => C.atoms)
    (outputMolecule output.word leaf) disjointList
    (outputMolecule_allComponentsNonempty output.word leaf)
  have target : (output.word.target leaf.1).incidence.atomCount ≤
      source.molecule.data.incidence.atomCount := by
    simpa only [Identity.card] using
      Fintype.card_le_of_embedding (output.word.trace leaf.1).retainedAtomEmbedding
  have univ : ((outputMolecule output.word leaf).foldr
      (fun (C : (output.word.target leaf.1).incidence.CutComponent) acc => C.atoms ∪ acc)
        ∅).card ≤ (output.word.target leaf.1).incidence.atomCount := by
    have bound := Finset.card_le_univ ((outputMolecule output.word leaf).foldr
      (fun (C : (output.word.target leaf.1).incidence.CutComponent) acc => C.atoms ∪ acc) ∅)
    simpa only [RawIncidence.Atom, Identity.card] using bound
  omega

/-- The good empty ends are empty ends. -/
theorem goodEmptyCount_le_emptyEndCount (word : Word source d) (leaf : Leaf word) :
    goodEmptyCount input word leaf ≤
      GoodnessContext.emptyEndCount (word.target leaf.1).incidence := by
  unfold goodEmptyCount GoodnessContext.emptyEndCount
  apply Finset.card_le_card
  intro edge member
  simp only [Finset.mem_filter] at member ⊢
  refine ⟨member.1, ?_⟩
  rcases member.2 with old | marked
  · exact old.1
  · exact marked.1

/-- `υ ≤ d - 1` in every dimension `d ≥ 2`. -/
theorem upsilon_le_dimension_sub_one {d : ℕ} (hd : 2 ≤ d) : upsilon d ≤ (d : ℝ) - 1 := by
  have small : upsilon d ≤ 1 := by
    rw [upsilon_eq]
    apply inv_le_one_of_one_le₀
    exact one_le_pow₀ (by norm_num)
  have large : (2 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

theorem upsilon_nonneg' (d : ℕ) : 0 ≤ upsilon d := by
  rw [upsilon_eq]
  positivity

/-- **The (9.81) epsilon exponent of a leaf is at most `υ · m`**: the good empty ends are paid
by the empty ends among the bad ones (`υ ≤ d - 1`), and the good components are at most the
components of the run output, hence at most the source atoms. -/
theorem leafExponent_le_upsilon_mul_atomCount (hd : 2 ≤ d) (output : PerLeafCore constants input)
    (leaf : Leaf output.word) :
    upsilon d * (goodCount input output.word leaf : ℝ) -
        ((d : ℝ) - 1) * (badCount output.word leaf : ℝ) ≤
      upsilon d * (source.molecule.data.incidence.atomCount : ℝ) := by
  have goodSplit : goodCount input output.word leaf =
      goodComponentCount input output.word leaf + goodEmptyCount input output.word leaf := rfl
  have badSplit : badCount output.word leaf =
      GoodnessContext.fourCount (outputMolecule output.word leaf) +
        GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence := rfl
  have components : goodComponentCount input output.word leaf ≤
      source.molecule.data.incidence.atomCount := by
    have filtered : goodComponentCount input output.word leaf ≤
        (outputMolecule output.word leaf).length := by
      unfold goodComponentCount
      exact (List.length_filter_le _ _).trans (List.length_range).le
    exact filtered.trans (length_outputMolecule_le_atomCount output leaf)
  have empties := goodEmptyCount_le_emptyEndCount (input := input) output.word leaf
  have upsilonSmall := upsilon_le_dimension_sub_one hd
  have upsilonNonnegative := upsilon_nonneg' d
  rw [goodSplit, badSplit]
  push_cast
  have componentsReal : (goodComponentCount input output.word leaf : ℝ) ≤
      (source.molecule.data.incidence.atomCount : ℝ) := by exact_mod_cast components
  have emptiesReal : (goodEmptyCount input output.word leaf : ℝ) ≤
      (GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence : ℝ) := by
    exact_mod_cast empties
  have fourNonnegative :
      (0 : ℝ) ≤ (GoodnessContext.fourCount (outputMolecule output.word leaf) : ℝ) :=
    Nat.cast_nonneg _
  have emptyNonnegative : (0 : ℝ) ≤ (goodEmptyCount input output.word leaf : ℝ) := Nat.cast_nonneg _
  have dimensionNonnegative : (0 : ℝ) ≤ (d : ℝ) - 1 := upsilonNonnegative.trans upsilonSmall
  nlinarith [mul_le_mul_of_nonneg_left componentsReal upsilonNonnegative,
    mul_le_mul_of_nonneg_left emptiesReal dimensionNonnegative,
    mul_le_mul_of_nonneg_right upsilonSmall emptyNonnegative,
    mul_nonneg dimensionNonnegative fourNonnegative]

end Counting

/-! ## Numerical lemmas -/

section Numeric

/-- **The velocity tail below one leaf floor.** For `n` lines and `m` atoms, both at most
`|log ε| ^ S`, with `S + 2 ≤ 2 Cv`, the Gaussian reserve `e^{-r |log ε|^{2Cv}}` beats
`ε^{-(d-1) n} c^n` by the floor `ε^{υ' m} a^m` of the leaf scalar, below the explicit threshold
`exp (-max 1 (((d - 1) + log c + υ' + |log a|) / r))`. -/
theorem tail_le_floor {r Cv S c a upsilon' epsilon : ℝ} {d n m : ℕ}
    (rPositive : 0 < r) (capRoom : S + 2 ≤ 2 * Cv)
    (cOne : 1 ≤ c) (aPositive : 0 < a) (aOne : a ≤ 1) (upsilonNonnegative : 0 ≤ upsilon')
    (dOne : 1 ≤ d) (epsilonPositive : 0 < epsilon)
    (small : epsilon ≤
      Real.exp (-max 1 ((((d : ℝ) - 1) + Real.log c + upsilon' + |Real.log a|) / r)))
    (lines : (n : ℝ) ≤ |Real.log epsilon| ^ S) (atoms : (m : ℝ) ≤ |Real.log epsilon| ^ S) :
    Real.exp (-r * (|Real.log epsilon| ^ Cv) ^ 2) * ((epsilon ^ ((d - 1) * n))⁻¹ * c ^ n) ≤
      epsilon ^ (upsilon' * (m : ℝ)) * a ^ m := by
  set X := |Real.log epsilon| with XDef
  set Q := ((d : ℝ) - 1) + Real.log c + upsilon' + |Real.log a| with QDef
  have logBound : Real.log epsilon ≤ -max 1 (Q / r) := by
    have bound := Real.log_le_log epsilonPositive small
    rwa [Real.log_exp] at bound
  have maxOne : (1 : ℝ) ≤ max 1 (Q / r) := le_max_left _ _
  have logNegative : Real.log epsilon < 0 := by linarith
  have xEq : X = -Real.log epsilon := abs_of_neg logNegative
  have large : max 1 (Q / r) ≤ X := by rw [xEq]; linarith
  have xOne : 1 ≤ X := maxOne.trans large
  have xPositive : 0 < X := by linarith
  have ratio : Q / r ≤ X := (le_max_right _ _).trans large
  have budget : Q ≤ r * X := by
    rw [div_le_iff₀ rPositive] at ratio
    linarith
  have logC : 0 ≤ Real.log c := Real.log_nonneg cOne
  have logA : Real.log a ≤ 0 := Real.log_nonpos aPositive.le aOne
  have absA : |Real.log a| = -Real.log a := abs_of_nonpos logA
  have dCast : (1 : ℝ) ≤ d := by exact_mod_cast dOne
  have dNonnegative : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
  have powS : 0 ≤ X ^ S := Real.rpow_nonneg xPositive.le S
  have succEq : X ^ (S + 1) = X ^ S * X := Real.rpow_add_one xPositive.ne' S
  have succSuccEq : X ^ (S + 2) = X ^ (S + 1) * X := by
    rw [show S + 2 = (S + 1) + 1 by ring]
    exact Real.rpow_add_one xPositive.ne' (S + 1)
  have capEq : (X ^ Cv) ^ 2 = X ^ (2 * Cv) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul xPositive.le]
    congr 1
    push_cast
    ring
  have capMono : X ^ (S + 2) ≤ X ^ (2 * Cv) := Real.rpow_le_rpow_of_exponent_le xOne capRoom
  have lineTerm : (n : ℝ) * (((d : ℝ) - 1) * X + Real.log c) ≤
      X ^ S * (((d : ℝ) - 1) * X + Real.log c) :=
    mul_le_mul_of_nonneg_right lines (by positivity)
  have atomTerm : (m : ℝ) * (upsilon' * X + |Real.log a|) ≤
      X ^ S * (upsilon' * X + |Real.log a|) :=
    mul_le_mul_of_nonneg_right atoms (by positivity)
  have collect : X ^ S * (((d : ℝ) - 1) * X + Real.log c) +
      X ^ S * (upsilon' * X + |Real.log a|) ≤ Q * X ^ (S + 1) := by
    have h1 : Real.log c ≤ Real.log c * X := le_mul_of_one_le_right logC xOne
    have h2 : |Real.log a| ≤ |Real.log a| * X := le_mul_of_one_le_right (abs_nonneg _) xOne
    have inner : ((d : ℝ) - 1) * X + Real.log c + (upsilon' * X + |Real.log a|) ≤ Q * X := by
      rw [QDef]
      nlinarith
    calc X ^ S * (((d : ℝ) - 1) * X + Real.log c) + X ^ S * (upsilon' * X + |Real.log a|) =
          X ^ S * (((d : ℝ) - 1) * X + Real.log c + (upsilon' * X + |Real.log a|)) := by ring
      _ ≤ X ^ S * (Q * X) := mul_le_mul_of_nonneg_left inner powS
      _ = Q * X ^ (S + 1) := by rw [succEq]; ring
  have reserveBound : Q * X ^ (S + 1) ≤ r * (X ^ Cv) ^ 2 := by
    calc Q * X ^ (S + 1) ≤ (r * X) * X ^ (S + 1) :=
          mul_le_mul_of_nonneg_right budget (Real.rpow_nonneg xPositive.le _)
      _ = r * X ^ (S + 2) := by rw [succSuccEq]; ring
      _ ≤ r * X ^ (2 * Cv) := mul_le_mul_of_nonneg_left capMono rPositive.le
      _ = r * (X ^ Cv) ^ 2 := by rw [capEq]
  have castEq : (((d - 1) * n : ℕ) : ℝ) = ((d : ℝ) - 1) * n := by
    rw [Nat.cast_mul, Nat.cast_sub dOne, Nat.cast_one]
  have exponent : -r * (X ^ Cv) ^ 2 + ((((d - 1) * n : ℕ) : ℝ) * X + (n : ℝ) * Real.log c) ≤
      upsilon' * (m : ℝ) * (-X) + (m : ℝ) * Real.log a := by
    rw [castEq]
    nlinarith [lineTerm, atomTerm, collect, reserveBound, absA]
  have epsilonEq : epsilon = Real.exp (-X) := by
    rw [xEq, neg_neg, Real.exp_log epsilonPositive]
  have epsilonPow : (epsilon ^ ((d - 1) * n))⁻¹ = Real.exp ((((d - 1) * n : ℕ) : ℝ) * X) := by
    rw [epsilonEq, ← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1
    ring
  have cPow : c ^ n = Real.exp ((n : ℝ) * Real.log c) := by
    rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
  have epsilonRpow : epsilon ^ (upsilon' * (m : ℝ)) = Real.exp (upsilon' * (m : ℝ) * (-X)) := by
    rw [Real.rpow_def_of_pos epsilonPositive, xEq]
    congr 1
    ring
  have aPow : a ^ m = Real.exp ((m : ℝ) * Real.log a) := by
    rw [Real.exp_nat_mul, Real.exp_log aPositive]
  rw [epsilonPow, cPow, epsilonRpow, aPow, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.mpr exponent

/-- **The floor of one leaf scalar**: for `0 < ε ≤ 1`, `1 ≤ |log ε|`, `0 ≤ K`, `0 < C Δ` and an
epsilon exponent at most `υ m`, the leaf scalar is at least `ε^{υ m} · min 1 (C Δ) ^ m`. -/
theorem floor_le_leafScalar {d : ℕ} {epsilon C K Delta : ℝ} {m rho good bad : ℕ}
    (epsilonPositive : 0 < epsilon) (epsilonOne : epsilon ≤ 1) (logOne : 1 ≤ |Real.log epsilon|)
    (KNonnegative : 0 ≤ K) (CDeltaPositive : 0 < C * Delta)
    (exponent : upsilon d * (good : ℝ) - ((d : ℝ) - 1) * (bad : ℝ) ≤ upsilon d * (m : ℝ)) :
    epsilon ^ (upsilon d * (m : ℝ)) * (min 1 (C * Delta)) ^ m ≤
      leafScalar d epsilon C K Delta m rho good bad := by
  unfold leafScalar
  have logPower : 1 ≤ |Real.log epsilon| ^ (K * ((rho : ℝ) + (good : ℝ))) :=
    Real.one_le_rpow logOne (mul_nonneg KNonnegative (by positivity))
  have epsilonPower : epsilon ^ (upsilon d * (m : ℝ)) ≤
      epsilon ^ (upsilon d * (good : ℝ) - ((d : ℝ) - 1) * (bad : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge epsilonPositive epsilonOne exponent
  have minPower : (min 1 (C * Delta)) ^ m ≤ (C * Delta) ^ m :=
    pow_le_pow_left₀ (le_min zero_le_one CDeltaPositive.le) (min_le_right _ _) m
  have epsilonNonnegative : 0 ≤ epsilon ^ (upsilon d * (m : ℝ)) :=
    Real.rpow_nonneg epsilonPositive.le _
  have minNonnegative : 0 ≤ (min 1 (C * Delta)) ^ m :=
    pow_nonneg (le_min zero_le_one CDeltaPositive.le) m
  calc epsilon ^ (upsilon d * (m : ℝ)) * (min 1 (C * Delta)) ^ m ≤
        epsilon ^ (upsilon d * (good : ℝ) - ((d : ℝ) - 1) * (bad : ℝ)) * (C * Delta) ^ m :=
        mul_le_mul epsilonPower minPower minNonnegative (Real.rpow_nonneg epsilonPositive.le _)
    _ = 1 * (epsilon ^ (upsilon d * (good : ℝ) - ((d : ℝ) - 1) * (bad : ℝ)) *
          (C * Delta) ^ m) := by ring
    _ ≤ |Real.log epsilon| ^ (K * ((rho : ℝ) + (good : ℝ))) *
          (epsilon ^ (upsilon d * (good : ℝ) - ((d : ℝ) - 1) * (bad : ℝ)) * (C * Delta) ^ m) :=
        mul_le_mul_of_nonneg_right logPower
          (mul_nonneg (Real.rpow_nonneg epsilonPositive.le _)
            (pow_nonneg CDeltaPositive.le m))
    _ = |Real.log epsilon| ^ (K * ((rho : ℝ) + (good : ℝ))) *
          epsilon ^ (upsilon d * (good : ℝ) - ((d : ℝ) - 1) * (bad : ℝ)) * (C * Delta) ^ m := by
        ring

/-- **One more logarithm doubles the leaf scalar**: for `2 ≤ |log ε|` and `1 ≤ ρ`,
`2 · leafScalar(K) ≤ leafScalar(K + 1)`. -/
theorem two_mul_leafScalar_le {d : ℕ} {epsilon C K Delta : ℝ} {m rho good bad : ℕ}
    (epsilonPositive : 0 < epsilon) (logTwo : 2 ≤ |Real.log epsilon|) (rhoOne : 1 ≤ rho)
    (CDeltaNonnegative : 0 ≤ C * Delta) :
    2 * leafScalar d epsilon C K Delta m rho good bad ≤
      leafScalar d epsilon C (K + 1) Delta m rho good bad := by
  unfold leafScalar
  have logPositive : 0 < |Real.log epsilon| := by linarith
  have countOne : (1 : ℝ) ≤ (rho : ℝ) + (good : ℝ) := by
    have : (1 : ℝ) ≤ rho := by exact_mod_cast rhoOne
    have : (0 : ℝ) ≤ good := Nat.cast_nonneg good
    linarith
  have split : |Real.log epsilon| ^ ((K + 1) * ((rho : ℝ) + (good : ℝ))) =
      |Real.log epsilon| ^ (K * ((rho : ℝ) + (good : ℝ))) *
        |Real.log epsilon| ^ ((rho : ℝ) + (good : ℝ)) := by
    rw [← Real.rpow_add logPositive]
    congr 1
    ring
  have growth : 2 ≤ |Real.log epsilon| ^ ((rho : ℝ) + (good : ℝ)) := by
    calc (2 : ℝ) ≤ |Real.log epsilon| := logTwo
      _ = |Real.log epsilon| ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ |Real.log epsilon| ^ ((rho : ℝ) + (good : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) countOne
  have restNonnegative : 0 ≤ |Real.log epsilon| ^ (K * ((rho : ℝ) + (good : ℝ))) *
      epsilon ^ (upsilon d * (good : ℝ) - ((d : ℝ) - 1) * (bad : ℝ)) * (C * Delta) ^ m :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg logPositive.le _)
      (Real.rpow_nonneg epsilonPositive.le _)) (pow_nonneg CDeltaNonnegative m)
  rw [split]
  nlinarith [mul_le_mul_of_nonneg_right growth restNonnegative]

end Numeric

/-! ## The candidate integral on the scheduled joint measure -/

section Identification

open BlueprintActualImageClassRateAssembly

/-- **The candidate's whole PLUS integral on the scheduled joint measure**: the original full
regular associated measure is the scheduled regular joint measure read through the full chart
(`definition73FullRegularAssociatedMeasure_map_allEdge`). -/
theorem candidateOriginalPlusIntegral_eq_scheduled {original : InitialGainMolecule} {d : ℕ}
    {epsilon : ℝ} (schedule : original.molecule.data.incidence.Definition73AtomLinearization)
    (input : Proposition97Blueprint.SourceInput original d epsilon)
    (candidatePlusQ : Definition73RealAssociatedVariables d original.molecule.data.incidence → ℝ) :
    candidateOriginalPlusIntegral schedule input candidatePlusQ =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d original.molecule.data.incidence
          epsilon) *
        ∫⁻ raw, ENNReal.ofReal (candidatePlusQ
          ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm raw))
          ∂schedule.definition73ScheduledRegularJointMeasure input.presentations epsilon := by
  unfold candidateOriginalPlusIntegral
    RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
  congr 1
  rw [← schedule.definition73FullRegularAssociatedMeasure_map_allEdge input.full
    original.molecule.wellFormed.linePathWellFormed input.presentations epsilon,
    lintegral_map_equiv]
  simp only [MeasurableEquiv.symm_apply_apply]

end Identification

/-! ## The full covered integral as a leaf sum of (9.81) scalars -/

section Assembly

open Section92ActualCoveredWordFullAssemblyB Section92ActualCoveredWordVelocityTailB
open Section92ActualCoveredOriginalPlusSource Section92ActualCoveredWordGaussianAmplitude
open BlueprintActualCoveredNativeLayerRecursion
open Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualMeasurableLayerApproximation

/-- The dyadic end-radius constant per atom: `max 1 (endDyadicConstant d reserve) ^ 4`. Every
line has at most two ends, and `#lines ≤ 2 · #atoms + #ee` (`source_lineCount_le_leaf`). -/
def dyadicFactor (d : ℕ) (reserve : ℝ) : ℝ :=
  (max 1 (endDyadicConstant d reserve).toReal) ^ 4

theorem one_le_dyadicFactor (d : ℕ) (reserve : ℝ) : 1 ≤ dyadicFactor d reserve :=
  one_le_pow₀ (le_max_left _ _)

/-- The explicit threshold of the velocity tail against one leaf floor (`tail_le_floor`), with
`r = reserve`, the per-line constant `c` and the per-atom floor `a`. -/
def tailThreshold (d : ℕ) (reserve c a : ℝ) : ℝ :=
  Real.exp (-max 1 ((((d : ℝ) - 1) + Real.log c + upsilon d + |Real.log a|) / reserve))

theorem tailThreshold_pos (d : ℕ) (reserve c a : ℝ) : 0 < tailThreshold d reserve c a :=
  Real.exp_pos _

variable {d : ℕ}

/-- **The dyadic end constant on one leaf**: the end count is at most twice the line count, the
line count at most `2 · #atoms + #ee(target)`, and the empty ends are paid by (9.54); once
`max 1 (endDyadicConstant) ≤ |log ε|`,
`endDyadicConstant ^ #ends ≤ dyadicFactor ^ m · |log ε| ^ (2 C954 (ρ + #good))`. -/
theorem endDyadicConstant_pow_le_leaf {source : InitialGainMolecule} {family : Family}
    {epsilon : ℝ} {constants : Constants} {input : QualifiedSourceInput source family d epsilon}
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    {reserve : ℝ} (reservePositive : 0 < reserve) (C954 : ℕ)
    (emptyEnd : GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence ≤
      C954 * (goodCount input output.word leaf + source.definition71Rho))
    (large : max 1 (endDyadicConstant d reserve).toReal ≤ |Real.log epsilon|) :
    endDyadicConstant d reserve ^ source.molecule.data.incidence.endEdges.card ≤
      ENNReal.ofReal (dyadicFactor d reserve ^ source.molecule.data.incidence.atomCount *
        |Real.log epsilon| ^ (2 * (C954 : ℝ) *
          ((source.definition71Rho : ℝ) + (goodCount input output.word leaf : ℝ)))) := by
  set E := endDyadicConstant d reserve with EDef
  set μE := max 1 E.toReal with μEDef
  set ee := GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence with eeDef
  set m := source.molecule.data.incidence.atomCount with mDef
  have finite : E ≠ ⊤ := endDyadicConstant_ne_top d reservePositive
  have μEOne : 1 ≤ μE := le_max_left _ _
  have logOne : 1 ≤ |Real.log epsilon| := μEOne.trans large
  have lines := Section92ActualLeafCountsB.source_lineCount_le_leaf output leaf
  have cardLine : Fintype.card source.molecule.data.incidence.Line =
      source.molecule.data.incidence.lineCount := Identity.card
  have maxLe : max 1 E ≤ ENNReal.ofReal μE := by
    apply max_le
    · rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal μEOne
    · calc E = ENNReal.ofReal E.toReal := (ENNReal.ofReal_toReal finite).symm
        _ ≤ ENNReal.ofReal μE := ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have ofRealOne : 1 ≤ ENNReal.ofReal μE := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal μEOne
  have exponentCount : 2 * Fintype.card source.molecule.data.incidence.Line ≤ 4 * m + 2 * ee := by
    rw [cardLine]
    omega
  have emptyReal : ((2 * ee : ℕ) : ℝ) ≤
      2 * (C954 : ℝ) * ((source.definition71Rho : ℝ) + (goodCount input output.word leaf : ℝ)) := by
    have natural :
        2 * ee ≤ 2 * (C954 * (goodCount input output.word leaf + source.definition71Rho)) :=
      Nat.mul_le_mul_left 2 emptyEnd
    have cast : ((2 * ee : ℕ) : ℝ) ≤
        ((2 * (C954 * (goodCount input output.word leaf + source.definition71Rho)) : ℕ) : ℝ) := by
      exact_mod_cast natural
    calc ((2 * ee : ℕ) : ℝ) ≤
          ((2 * (C954 * (goodCount input output.word leaf + source.definition71Rho)) : ℕ) : ℝ) :=
          cast
      _ = 2 * (C954 : ℝ) *
          ((source.definition71Rho : ℝ) + (goodCount input output.word leaf : ℝ)) := by
          push_cast
          ring
  have realBound : μE ^ (4 * m + 2 * ee) ≤ dyadicFactor d reserve ^ m *
      |Real.log epsilon| ^ (2 * (C954 : ℝ) *
        ((source.definition71Rho : ℝ) + (goodCount input output.word leaf : ℝ))) := by
    have split : μE ^ (4 * m + 2 * ee) = dyadicFactor d reserve ^ m * μE ^ (2 * ee) := by
      rw [pow_add, pow_mul]
      rfl
    rw [split]
    apply mul_le_mul_of_nonneg_left _
      (pow_nonneg (zero_le_one.trans (one_le_dyadicFactor d reserve)) m)
    calc μE ^ (2 * ee) ≤ |Real.log epsilon| ^ (2 * ee) :=
          pow_le_pow_left₀ (zero_le_one.trans μEOne) large _
      _ = |Real.log epsilon| ^ (((2 * ee : ℕ) : ℝ)) := (Real.rpow_natCast _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le logOne emptyReal
  calc E ^ source.molecule.data.incidence.endEdges.card ≤
        max 1 E ^ (2 * Fintype.card source.molecule.data.incidence.Line) :=
        endDyadicConstant_pow_le_lines source.molecule.data.incidence
          source.molecule.wellFormed.linePathWellFormed d reserve
    _ ≤ ENNReal.ofReal μE ^ (2 * Fintype.card source.molecule.data.incidence.Line) :=
        pow_le_pow_left₀ zero_le maxLe _
    _ ≤ ENNReal.ofReal μE ^ (4 * m + 2 * ee) := pow_le_pow_right₀ ofRealOne exponentCount
    _ = ENNReal.ofReal (μE ^ (4 * m + 2 * ee)) :=
        (ENNReal.ofReal_pow (zero_le_one.trans μEOne) _).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal realBound

/-- The capped (9.81) leaf term, its dyadic end factor and the empty-end logarithms are the leaf
scalar at the constant `C₀ · dyadicFactor` and the exponent `K₀ + k`. -/
theorem leafTerm_mul_eq_leafScalar (d : ℕ) {epsilon : ℝ} (logPositive : 0 < |Real.log epsilon|)
    (C₀ D K₀ k Delta : ℝ) (m rho good bad : ℕ) :
    |Real.log epsilon| ^ (K₀ * ((rho : ℝ) + (good : ℝ))) *
        epsilon ^ (upsilon d * (good : ℝ) - ((d : ℝ) - 1) * (bad : ℝ)) * (C₀ * Delta) ^ m *
        (D ^ m * |Real.log epsilon| ^ (k * ((rho : ℝ) + (good : ℝ)))) =
      leafScalar d epsilon (C₀ * D) (K₀ + k) Delta m rho good bad := by
  unfold leafScalar
  rw [show (K₀ + k) * ((rho : ℝ) + (good : ℝ)) =
      K₀ * ((rho : ℝ) + (good : ℝ)) + k * ((rho : ℝ) + (good : ℝ)) by ring,
    Real.rpow_add logPositive]
  ring

/-- **The normalized whole PLUS integral of one source as a leaf sum of (9.81) scalars**, from
any capped per-leaf bound of the (9.81) form (the conclusion of
`Section92ActualPerLeafRateB.exists_actual_word_981_capped_per_leafB` at the constant `C₀` and
the exponent `K₀`). The original PLUS magnitude is the covered payload on the scheduled joint
measure (`original_plus_lintegral_eq_covered_payload`), bounded by the payload of weight `0`;
the dyadic end radii are summed (`full_le_dyadic_capped_sum`) at a reserve with
`5 · reserve ≤ β`, each leaf paying `endDyadicConstant ^ #ends` by
`endDyadicConstant_pow_le_leaf` (exponent `+ 2 C954`); the velocity tail beyond the cap
`|log ε|^Cv` keeps `e^{-reserve |log ε|^{2Cv}}` (`tail_integral_le_reserve`), is bounded crudely
(`normalized_velocityTail_le_crude`) and lies below the floor of one leaf scalar
(`tail_le_floor`, `floor_le_leafScalar`, `leafExponent_le_upsilon_mul_atomCount`), which one
more logarithm pays (`two_mul_leafScalar_le`, `1 ≤ ρ`). A word without leaves has an empty
variable space. -/
theorem normalized_originalPlus_le_leafScalar_sum_of_capped
    (p : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
    {source : InitialGainMolecule} {family : Family} {constants : Constants}
    (input : QualifiedSourceInput source family d p.epsilon)
    (tau_same : input.tau = p.tau)
    (density_same : input.fA = actualMeasurableLayerApproximation p hd two f0 finite)
    (Cv beta reserve S Bq C₀ K₀ Delta : ℝ) (C954 : ℕ)
    (betaPositive : 0 < beta) (reservePositive : 0 < reserve) (reserveUpper : reserve ≤ 1)
    (reserveRoom : 5 * reserve ≤ beta) (capRoom : S + 2 ≤ 2 * Cv)
    (BqNonnegative : 0 ≤ Bq) (C₀Positive : 0 < C₀) (K₀Nonnegative : 0 ≤ K₀)
    (DeltaPositive : 0 < Delta)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (logTwo : 2 ≤ |Real.log p.epsilon|)
    (dyadicSmall : max 1 (endDyadicConstant d reserve).toReal ≤ |Real.log p.epsilon|)
    (tailSmall : p.epsilon ≤ tailThreshold d reserve (max 1 (velocityTailLineConstant d beta Bq))
      (min 1 (C₀ * dyadicFactor d reserve * Delta)))
    (lines : (source.molecule.data.incidence.lineCount : ℝ) ≤ |Real.log p.epsilon| ^ S)
    (atoms : (source.molecule.data.incidence.atomCount : ℝ) ≤ |Real.log p.epsilon| ^ S)
    (rhoOne : 1 ≤ source.definition71Rho)
    (output : PerLeafCore constants input)
    (emptyEnds : ∀ leaf : Leaf output.word,
      GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence ≤
        C954 * (goodCount input output.word leaf + source.definition71Rho))
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (capped : ∀ X : ↥source.molecule.data.incidence.endEdges → ℝ, (∀ edge, 1 ≤ X edge) →
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.molecule.data.incidence
          p.epsilon) *
        ∫⁻ state, cappedPayload p hd two f0 finite input X Cv beta state
          ∂schedule.definition73ScheduledRegularJointMeasure input.presentations p.epsilon ≤
      ∑ leaf : Leaf output.word, ENNReal.ofReal
        (|Real.log p.epsilon| ^ (K₀ *
            ((source.definition71Rho : ℝ) + (goodCount input output.word leaf : ℝ))) *
          p.epsilon ^ (upsilon d * (goodCount input output.word leaf : ℝ) -
            ((d : ℝ) - 1) * (badCount output.word leaf : ℝ)) *
          (C₀ * Delta) ^ source.molecule.data.incidence.atomCount *
          ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d)) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.molecule.data.incidence
        p.epsilon) *
      ∫⁻ raw, ENNReal.ofReal (input.originalPlusQ
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm raw))
        ∂schedule.definition73ScheduledRegularJointMeasure input.presentations p.epsilon ≤
    ∑ leaf : Leaf output.word, ENNReal.ofReal (leafScalar d p.epsilon
      (C₀ * dyadicFactor d reserve) (K₀ + 2 * (C954 : ℝ) + 1) Delta
      source.molecule.data.incidence.atomCount source.definition71Rho
      (goodCount input output.word leaf) (badCount output.word leaf)) := by
  have epsilonPositive := p.epsilon_positive
  have epsilonOne : p.epsilon ≤ 1 := p.epsilon_lt_one.le
  have logPositive : 0 < |Real.log p.epsilon| := by linarith
  have logOne : 1 ≤ |Real.log p.epsilon| := by linarith
  have DOne := one_le_dyadicFactor d reserve
  have CDeltaPositive : 0 < C₀ * dyadicFactor d reserve * Delta := by positivity
  have KNonnegative : 0 ≤ K₀ + 2 * (C954 : ℝ) := by positivity
  -- A word without leaves has an empty variable space.
  by_cases hasLeaf : Nonempty (Leaf output.word)
  swap
  · have emptyLeaf : IsEmpty (Leaf output.word) := not_nonempty_iff.mp hasLeaf
    have emptyState : IsEmpty
        (Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) := by
      refine ⟨fun raw => ?_⟩
      obtain ⟨leaf, _, _⟩ := originalCell_existsUnique input output.word
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm raw)
      exact emptyLeaf.false leaf
    rw [Measure.eq_zero_of_isEmpty (schedule.definition73ScheduledRegularJointMeasure
      input.presentations p.epsilon), lintegral_zero_measure, mul_zero]
    exact zero_le
  obtain ⟨leaf₀⟩ := hasLeaf
  -- The original PLUS magnitude is the covered payload, at most the payload of weight `0`.
  have plain : ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        source.molecule.data.incidence p.epsilon) *
      ∫⁻ raw, ENNReal.ofReal (input.originalPlusQ
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm raw))
        ∂schedule.definition73ScheduledRegularJointMeasure input.presentations p.epsilon ≤
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        source.molecule.data.incidence p.epsilon) *
      ∫⁻ raw, coveredWeightedPlusPayload p hd two f0 finite input 0 raw
        ∂schedule.definition73ScheduledRegularJointMeasure input.presentations p.epsilon := by
    rw [original_plus_lintegral_eq_covered_payload p hd two f0 finite input tau_same density_same
      beta q ell before highest schedule]
    exact mul_le_mul_right (lintegral_mono fun raw =>
      coveredPlusPayload_le_weighted p hd two f0 finite input le_rfl raw) _
  -- The dyadic summation of the capped bound.
  have dyadic := full_le_dyadic_capped_sum p hd two f0 finite input Cv beta 0 reserve q ell
    before highest reservePositive reserveUpper (by linarith)
    (schedule.definition73ScheduledRegularJointMeasure input.presentations p.epsilon)
    (ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.molecule.data.incidence
      p.epsilon))
    (fun _ : Leaf output.word => (1 : ℝ≥0∞)) (fun _ => 1) (fun _ => 1)
    (fun leaf : Leaf output.word =>
      |Real.log p.epsilon| ^ (K₀ *
          ((source.definition71Rho : ℝ) + (goodCount input output.word leaf : ℝ))) *
        p.epsilon ^ (upsilon d * (goodCount input output.word leaf : ℝ) -
          ((d : ℝ) - 1) * (badCount output.word leaf : ℝ)) *
        (C₀ * Delta) ^ source.molecule.data.incidence.atomCount)
    (fun leaf => by positivity)
    (fun X one => (capped X one).trans_eq (by simp only [one_mul, mul_one]))
  -- Each leaf pays its dyadic end factor.
  have perLeaf : ∀ leaf : Leaf output.word,
      (fun _ : Leaf output.word => (1 : ℝ≥0∞)) leaf *
          ENNReal.ofReal (|Real.log p.epsilon| ^ (K₀ *
              ((source.definition71Rho : ℝ) + (goodCount input output.word leaf : ℝ))) *
            p.epsilon ^ (upsilon d * (goodCount input output.word leaf : ℝ) -
              ((d : ℝ) - 1) * (badCount output.word leaf : ℝ)) *
            (C₀ * Delta) ^ source.molecule.data.incidence.atomCount) *
          endDyadicConstant d reserve ^ source.molecule.data.incidence.endEdges.card *
          (fun _ : Leaf output.word => (1 : ℝ≥0∞)) leaf *
          (fun _ : Leaf output.word => (1 : ℝ≥0∞)) leaf ≤
        ENNReal.ofReal (leafScalar d p.epsilon (C₀ * dyadicFactor d reserve)
          (K₀ + 2 * (C954 : ℝ)) Delta source.molecule.data.incidence.atomCount
          source.definition71Rho (goodCount input output.word leaf)
          (badCount output.word leaf)) := by
    intro leaf
    simp only [one_mul, mul_one]
    have ends := endDyadicConstant_pow_le_leaf output leaf reservePositive C954 (emptyEnds leaf)
      dyadicSmall
    have termNonnegative : 0 ≤ |Real.log p.epsilon| ^ (K₀ *
          ((source.definition71Rho : ℝ) + (goodCount input output.word leaf : ℝ))) *
        p.epsilon ^ (upsilon d * (goodCount input output.word leaf : ℝ) -
          ((d : ℝ) - 1) * (badCount output.word leaf : ℝ)) *
        (C₀ * Delta) ^ source.molecule.data.incidence.atomCount := by positivity
    calc _ ≤ ENNReal.ofReal (|Real.log p.epsilon| ^ (K₀ *
              ((source.definition71Rho : ℝ) + (goodCount input output.word leaf : ℝ))) *
            p.epsilon ^ (upsilon d * (goodCount input output.word leaf : ℝ) -
              ((d : ℝ) - 1) * (badCount output.word leaf : ℝ)) *
            (C₀ * Delta) ^ source.molecule.data.incidence.atomCount) *
          ENNReal.ofReal (dyadicFactor d reserve ^ source.molecule.data.incidence.atomCount *
            |Real.log p.epsilon| ^ (2 * (C954 : ℝ) *
              ((source.definition71Rho : ℝ) + (goodCount input output.word leaf : ℝ)))) :=
          mul_le_mul_right ends _
      _ = _ := by
          rw [← ENNReal.ofReal_mul termNonnegative, leafTerm_mul_eq_leafScalar d logPositive]
  -- The velocity tail lies below the floor of the first leaf.
  have tailBound : ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        source.molecule.data.incidence p.epsilon) *
      ∫⁻ state, (velocityCapSet (source := source) (d := d) p Cv)ᶜ.indicator
        (coveredWeightedPlusPayload p hd two f0 finite input 0) state
        ∂schedule.definition73ScheduledRegularJointMeasure input.presentations p.epsilon ≤
      ENNReal.ofReal (leafScalar d p.epsilon (C₀ * dyadicFactor d reserve)
        (K₀ + 2 * (C954 : ℝ)) Delta source.molecule.data.incidence.atomCount
        source.definition71Rho (goodCount input output.word leaf₀)
        (badCount output.word leaf₀)) := by
    have reserveTail := tail_integral_le_reserve p hd two f0 finite input Cv beta 0 reserve
      reservePositive.le (by linarith)
      (schedule.definition73ScheduledRegularJointMeasure input.presentations p.epsilon)
    have crude := normalized_velocityTail_le_crude p hd two f0 finite input Cv beta betaPositive
      q ell before highest T horizon Bq BqNonnegative solutionBound schedule
    have floor := tail_le_floor (r := reserve) (Cv := Cv) (S := S)
      (c := max 1 (velocityTailLineConstant d beta Bq))
      (a := min 1 (C₀ * dyadicFactor d reserve * Delta)) (upsilon' := upsilon d) (d := d)
      (n := source.molecule.data.incidence.lineCount)
      (m := source.molecule.data.incidence.atomCount) reservePositive capRoom
      (le_max_left _ _) (lt_min one_pos CDeltaPositive) (min_le_left _ _) (upsilon_nonneg' d)
      (by omega) epsilonPositive tailSmall lines atoms
    have leafFloor := floor_le_leafScalar (d := d) (K := K₀ + 2 * (C954 : ℝ))
      (rho := source.definition71Rho) epsilonPositive epsilonOne logOne KNonnegative
      CDeltaPositive (leafExponent_le_upsilon_mul_atomCount hd output leaf₀)
    have lineConstant : velocityTailLineConstant d beta Bq ^
        source.molecule.data.incidence.lineCount ≤
        (max 1 (velocityTailLineConstant d beta Bq)) ^ source.molecule.data.incidence.lineCount :=
      pow_le_pow_left₀ (velocityTailLineConstant_nonneg d beta BqNonnegative) (le_max_right _ _) _
    have inverseNonnegative : 0 ≤
        (p.epsilon ^ ((d - 1) * source.molecule.data.incidence.lineCount))⁻¹ :=
      inv_nonneg.mpr (pow_nonneg epsilonPositive.le _)
    calc _ ≤ ENNReal.ofReal (definition73AssociatedEpsilonFactor d
            source.molecule.data.incidence p.epsilon) *
          (ENNReal.ofReal (Real.exp (-reserve * (|Real.log p.epsilon| ^ Cv) ^ 2)) *
            ∫⁻ state, (velocityCapSet (source := source) (d := d) p Cv)ᶜ.indicator
              (coveredWeightedPlusPayload p hd two f0 finite input beta) state
              ∂schedule.definition73ScheduledRegularJointMeasure input.presentations
                p.epsilon) := mul_le_mul_right reserveTail _
      _ = ENNReal.ofReal (Real.exp (-reserve * (|Real.log p.epsilon| ^ Cv) ^ 2)) *
          (ENNReal.ofReal (definition73AssociatedEpsilonFactor d
              source.molecule.data.incidence p.epsilon) *
            ∫⁻ state, (velocityCapSet (source := source) (d := d) p Cv)ᶜ.indicator
              (coveredWeightedPlusPayload p hd two f0 finite input beta) state
              ∂schedule.definition73ScheduledRegularJointMeasure input.presentations
                p.epsilon) := mul_left_comm _ _ _
      _ ≤ ENNReal.ofReal (Real.exp (-reserve * (|Real.log p.epsilon| ^ Cv) ^ 2)) *
          ENNReal.ofReal
            ((p.epsilon ^ ((d - 1) * source.molecule.data.incidence.lineCount))⁻¹ *
              velocityTailLineConstant d beta Bq ^ source.molecule.data.incidence.lineCount) :=
          mul_le_mul_right crude _
      _ = ENNReal.ofReal (Real.exp (-reserve * (|Real.log p.epsilon| ^ Cv) ^ 2) *
          ((p.epsilon ^ ((d - 1) * source.molecule.data.incidence.lineCount))⁻¹ *
            velocityTailLineConstant d beta Bq ^ source.molecule.data.incidence.lineCount)) :=
          (ENNReal.ofReal_mul (Real.exp_nonneg _)).symm
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          refine le_trans ?_ (floor.trans leafFloor)
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left lineConstant inverseNonnegative) (Real.exp_nonneg _)
  -- One more logarithm pays the tail.
  have doubling : ∀ leaf : Leaf output.word,
      2 * ENNReal.ofReal (leafScalar d p.epsilon (C₀ * dyadicFactor d reserve)
          (K₀ + 2 * (C954 : ℝ)) Delta source.molecule.data.incidence.atomCount
          source.definition71Rho (goodCount input output.word leaf)
          (badCount output.word leaf)) ≤
        ENNReal.ofReal (leafScalar d p.epsilon (C₀ * dyadicFactor d reserve)
          (K₀ + 2 * (C954 : ℝ) + 1) Delta source.molecule.data.incidence.atomCount
          source.definition71Rho (goodCount input output.word leaf)
          (badCount output.word leaf)) := by
    intro leaf
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (two_mul_leafScalar_le epsilonPositive logTwo rhoOne
      (by positivity))
  calc _ ≤ _ := plain
    _ ≤ _ := dyadic
    _ ≤ ∑ leaf : Leaf output.word, ENNReal.ofReal (leafScalar d p.epsilon
            (C₀ * dyadicFactor d reserve) (K₀ + 2 * (C954 : ℝ)) Delta
            source.molecule.data.incidence.atomCount source.definition71Rho
            (goodCount input output.word leaf) (badCount output.word leaf)) +
          ENNReal.ofReal (leafScalar d p.epsilon (C₀ * dyadicFactor d reserve)
            (K₀ + 2 * (C954 : ℝ)) Delta source.molecule.data.incidence.atomCount
            source.definition71Rho (goodCount input output.word leaf₀)
            (badCount output.word leaf₀)) :=
        add_le_add (Finset.sum_le_sum fun leaf _ => perLeaf leaf) tailBound
    _ ≤ ∑ leaf : Leaf output.word, ENNReal.ofReal (leafScalar d p.epsilon
            (C₀ * dyadicFactor d reserve) (K₀ + 2 * (C954 : ℝ)) Delta
            source.molecule.data.incidence.atomCount source.definition71Rho
            (goodCount input output.word leaf) (badCount output.word leaf)) +
          ∑ leaf : Leaf output.word, ENNReal.ofReal (leafScalar d p.epsilon
            (C₀ * dyadicFactor d reserve) (K₀ + 2 * (C954 : ℝ)) Delta
            source.molecule.data.incidence.atomCount source.definition71Rho
            (goodCount input output.word leaf) (badCount output.word leaf)) :=
        add_le_add le_rfl (Finset.single_le_sum (f := fun leaf : Leaf output.word =>
          ENNReal.ofReal (leafScalar d p.epsilon (C₀ * dyadicFactor d reserve)
            (K₀ + 2 * (C954 : ℝ)) Delta source.molecule.data.incidence.atomCount
            source.definition71Rho (goodCount input output.word leaf)
            (badCount output.word leaf))) (fun leaf _ => zero_le) (Finset.mem_univ leaf₀))
    _ = ∑ leaf : Leaf output.word, 2 * ENNReal.ofReal (leafScalar d p.epsilon
            (C₀ * dyadicFactor d reserve) (K₀ + 2 * (C954 : ℝ)) Delta
            source.molecule.data.incidence.atomCount source.definition71Rho
            (goodCount input output.word leaf) (badCount output.word leaf)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun leaf _ => (two_mul _).symm
    _ ≤ _ := Finset.sum_le_sum fun leaf _ => doubling leaf

end Assembly

/-! ## The per-leaf (9.81) chain on one source: E5, the dyadic sum and the tail -/

section Constants

open Section92ActualPerLeafRateB

theorem clockConstant_pos (Gamma : ℕ) {gamma : ℝ} (gammaPositive : 0 < gamma) :
    0 < clockConstant Gamma gamma := by
  unfold clockConstant
  have c := ActualAncestorWeightSummability.ancestorWeightConstant_nonneg
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr gammaPositive))
    (mul_pos (Real.exp_pos _) (by linarith))

theorem nineEightyOneConstant_pos (d Gamma : ℕ) {gamma Bq : ℝ} (gammaPositive : 0 < gamma)
    (BqNonnegative : 0 ≤ Bq) : 0 < nineEightyOneConstant d Gamma gamma Bq := by
  unfold nineEightyOneConstant
  exact mul_pos (mul_pos (mul_pos (clockConstant_pos Gamma gammaPositive)
    (pow_pos (by linarith) 2)) (pow_pos (by positivity) _))
    (lt_of_lt_of_le one_pos (le_max_left _ _))

theorem nineEightyOneLogExponent_nonneg (d layers C954 : ℕ) {Cv K₁ : ℝ}
    (K₁Nonnegative : 0 ≤ K₁) : 0 ≤ nineEightyOneLogExponent d layers C954 Cv K₁ := by
  unfold nineEightyOneLogExponent
  have clock := clockLogExponent_nonneg d layers Cv
  have cap : 0 ≤ max 0 Cv := le_max_left _ _
  have C954Nonnegative : (0 : ℝ) ≤ C954 := Nat.cast_nonneg C954
  have dNonnegative : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have one : 0 ≤ clockLogExponent d layers Cv * (1 + 3 * (C954 : ℝ)) :=
    mul_nonneg clock (by linarith)
  have two : 0 ≤ (K₁ + 1) * (2 * (C954 : ℝ) + 1) := mul_nonneg (by linarith) (by linarith)
  have three : 0 ≤ 3 * (1 + 8 * (d : ℝ) * max 0 Cv) * (C954 : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) (by positivity)) C954Nonnegative
  linarith

theorem le_abs_log_of_le_exp_neg {epsilon a : ℝ} (epsilonPositive : 0 < epsilon)
    (aNonnegative : 0 ≤ a) (small : epsilon ≤ Real.exp (-a)) : a ≤ |Real.log epsilon| := by
  have bound := Real.log_le_log epsilonPositive small
  rw [Real.log_exp] at bound
  rw [abs_of_nonpos (by linarith)]
  linarith

theorem le_exp_neg_of_le_abs_log {epsilon a : ℝ} (epsilonPositive : 0 < epsilon)
    (epsilonOne : epsilon < 1) (large : a ≤ |Real.log epsilon|) : epsilon ≤ Real.exp (-a) := by
  have logNegative : Real.log epsilon < 0 := Real.log_neg epsilonPositive epsilonOne
  rw [abs_of_neg logNegative] at large
  calc epsilon = Real.exp (Real.log epsilon) := (Real.exp_log epsilonPositive).symm
    _ ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)

end Constants

/-! ## The named inputs -/

section Inputs

open Section92ActualCoveredWordFullAssemblyB Section92ActualCoveredWordVelocityTailB
open Section92ActualPerLeafRateB Section92ActualWordComponentFactorB
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.ThirtyThreeB (ChoicesB OrientationsB AnglesB)
open BlueprintActualCoveredNativeLayerRecursion
open Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualMeasurableLayerApproximation

/-- The capped (9.81) leaf bound at fixed constants and threshold: the per-width part of
`CappedLeafSumInput`. For every actual member source on the relaxed-link chart with the
physical width and density, `1 ≤ ρ`, every output core with `noTwo`, (9.23) on its goodness
restriction and the (9.54) counts at `C954`, the solution data at the bound `Bq`, every schedule
and every end radius `X ≥ 1`, the normalized original integral of the radius-and-cap restricted
covered payload of weight `β` is at most the leaf sum of
`|log ε| ^ (K₀ (ρ + #good)) · ε ^ (υ #good - (d - 1) #bad) · (C₀ Δ) ^ m · ∏ X_e ^ d`. -/
def CappedLeafSumAt (d Gamma : ℕ) (hd : 2 ≤ d) (beta Bq C₀ : ℝ) (layers C954 : ℕ)
    (Cv K₀ : ℝ) (Delta : PositiveLayerWidth) (epsilon0 : ℝ) : Prop :=
  ∀ (p : Proposition325Parameters), p.scaleDimension = d → p.L = layers →
    p.Gamma = Gamma → p.epsilon ≤ epsilon0 →
    (p.Gamma : ℝ) + 2 ≤ |Real.log p.epsilon| → p.tau.1 ≤ Delta.1 →
  ∀ (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
    (source : InitialGainMolecule) (constants : Constants)
    (input : QualifiedSourceInput source .regular d p.epsilon)
    (capLayer : PositiveCumulantLayerIndex p.L),
    (source.ExactIsFRepresentative (p.fParameters capLayer) ∨
      source.ExactIsFErrorRepresentativeBounded (p.fParameters capLayer)) →
    input.tau = p.tau → input.fA = actualMeasurableLayerApproximation p hd two f0 finite →
    1 ≤ source.definition71Rho →
  ∀ (output : PerLeafCore constants input)
    (_noTwo : source.molecule.data.incidence.NoTwoOvSegments),
    ThirtyThreeBSeparatedOnRestrictionCore output →
    (∀ leaf : Leaf output.word, Eq954LeafCountBoundCore C954 output leaf) →
  ∀ (q : TimeDependentDensity d) (ell : ℕ)
    (_before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (_highest : source.molecule.data.layers.bounds.ellHi ≤ ell) (T : ℝ),
    (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T →
    (∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq) →
  ∀ (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (X : ↥source.molecule.data.incidence.endEdges → ℝ), (∀ edge, 1 ≤ X edge) →
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.molecule.data.incidence
        p.epsilon) *
      ∫⁻ state, cappedPayload p hd two f0 finite input X Cv beta state
        ∂schedule.definition73ScheduledRegularJointMeasure input.presentations p.epsilon ≤
    ∑ leaf : Leaf output.word, ENNReal.ofReal
      (|Real.log p.epsilon| ^ (K₀ *
          ((source.definition71Rho : ℝ) + (goodCount input output.word leaf : ℝ))) *
        p.epsilon ^ (upsilon d * (goodCount input output.word leaf : ℝ) -
          ((d : ℝ) - 1) * (badCount output.word leaf : ℝ)) *
        (C₀ * (Delta.1 : ℝ)) ^ source.molecule.data.incidence.atomCount *
        ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d)

/-- **Named input (i): the per-leaf sector bound in the capped (9.81) form**, the one field
through which the analytic per-leaf work enters (the unweighted event fold supplies it by
`cappedLeafSumInput_of_transfers`; a weighted fold with the same conclusion supplies it equally).
For the solution's weight `β` and bound `Bq`, a per-atom constant `C₀ > 0` (before the layer
count); for the layer count, the (9.54) constant and the velocity cap `Cv ≥ 1`, a logarithmic
exponent `K₀ ≥ 0`; for every payment width below `1`, a threshold with `CappedLeafSumAt`. -/
def CappedLeafSumInput (d Gamma : ℕ) (hd : 2 ≤ d) : Prop :=
  ∀ (beta Bq : ℝ), 0 < beta → 0 ≤ Bq →
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (layers C954 : ℕ) (Cv : ℝ), 1 ≤ Cv →
      ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ (Delta : PositiveLayerWidth), (Delta.1 : ℝ) < 1 →
        ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
          CappedLeafSumAt d Gamma hd beta Bq C₀ layers C954 Cv K₀ Delta epsilon0

/-- **The unweighted event-fold input: the node and terminal transfers with their (9.78)
costs** (the classification dispatch and the terminal workers), in exactly the shape that
`exists_actual_word_981_capped_per_leafB` consumes. For the solution's weight `β` and bound
`Bq`, the layer count and the velocity cap `Cv ≥ 1`, the loss constants `c₁ ≥ 1`, `K₁ ≥ 0` are
fixed before the payment width; for every payment width a threshold; then for every actual
member source on the relaxed-link chart with the physical width and density, `1 ≤ ρ`, every
output core with `noTwo` and (9.23) on its goodness restriction, and the solution data, a fold
parameter `γ' ≤ β / 10` and, per leaf, ONE node cost function and ONE terminal cost (for all
lattice labels, choices, orientations, schedules and angles) with the node transfers, the
terminal transfer, the unit-node bound, the weighted loss-node bound and the weighted terminal
bound of the (9.78) form. -/
def NodeTerminalTransfersInput (d Gamma : ℕ) (hd : 2 ≤ d) : Prop :=
  ∀ (beta Bq : ℝ), 0 < beta → 0 ≤ Bq → ∀ (layers : ℕ) (Cv : ℝ), 1 ≤ Cv →
    ∃ c₁ K₁ : ℝ, 1 ≤ c₁ ∧ 0 ≤ K₁ ∧
      ∀ (Delta : PositiveLayerWidth), (Delta.1 : ℝ) < 1 →
      ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
        ∀ (p : Proposition325Parameters), p.scaleDimension = d → p.L = layers →
          p.Gamma = Gamma → p.epsilon ≤ epsilon0 →
          (p.Gamma : ℝ) + 2 ≤ |Real.log p.epsilon| → p.tau.1 ≤ Delta.1 →
        ∀ (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
          (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
          (source : InitialGainMolecule) (constants : Constants)
          (input : QualifiedSourceInput source .regular d p.epsilon)
          (capLayer : PositiveCumulantLayerIndex p.L),
          (source.ExactIsFRepresentative (p.fParameters capLayer) ∨
            source.ExactIsFErrorRepresentativeBounded (p.fParameters capLayer)) →
          input.tau = p.tau → input.fA = actualMeasurableLayerApproximation p hd two f0 finite →
          1 ≤ source.definition71Rho →
        ∀ (output : PerLeafCore constants input)
          (noTwo : source.molecule.data.incidence.NoTwoOvSegments),
          ThirtyThreeBSeparatedOnRestrictionCore output →
        ∀ (q : TimeDependentDensity d) (ell : ℕ)
          (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
          (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) (T : ℝ),
          (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T →
          (∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq) →
        ∃ gammaFold : ℝ, gammaFold ≤ beta / 10 ∧
        ∃ (cost : Leaf output.word → ℕ → ℝ≥0∞) (t : Leaf output.word → ℝ≥0∞),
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
            Section92ActualEventFoldB.PrefixNodeTransferB p hd two f0 finite output leaf
              (normalThreeSelectCore output leaf) noTwo choices orientations schedule theta beta
              Bq gammaFold q ell before highest alpha Cv n more (cost leaf n)) ∧
          (∀ (leaf : Leaf output.word)
            (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
            (choices : ChoicesB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2)
            (orientations : OrientationsB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2)
            (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
            (theta : AnglesB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2 d),
            Section92ActualTerminalTransferB.PrefixTerminalTransferB p hd two f0 finite
              output leaf (normalThreeSelectCore output leaf) noTwo choices orientations schedule
              theta beta Bq gammaFold q ell before highest alpha Cv (t leaf)) ∧
          (∀ (leaf : Leaf output.word),
            ∀ n < (refinePlanB (normalThreeSelectCore output leaf)
                (outputMolecule output.word leaf)).length - 1,
              ¬ PrefixNodeNonUnitB output leaf (normalThreeSelectCore output leaf) n →
                cost leaf n ≤ 1) ∧
          (∀ (leaf : Leaf output.word),
            ∀ n < (refinePlanB (normalThreeSelectCore output leaf)
                (outputMolecule output.word leaf)).length - 1,
              PrefixNodeNonUnitB output leaf (normalThreeSelectCore output leaf) n →
                ENNReal.ofReal (prefixGainWeightB output leaf
                    (normalThreeSelectCore output leaf) n) * cost leaf n ≤
                  ENNReal.ofReal (c₁ * |Real.log p.epsilon| ^ K₁) *
                    ENNReal.ofReal (prefixBlockFactorB output leaf
                      (normalThreeSelectCore output leaf) n)) ∧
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
                  emptyEndFactorCore output leaf e))

/-- **Named input (ii), regular family: the (9.54) counts** (R4, `Eq954LeafCountBound` on the
per-leaf core): every leaf of every qualified regular Output with the lower no-weak export, of
any constants, satisfies `Eq954LeafCountBoundCore C954` (the shape
`exists_actual_word_981_capped_per_leafB` consumes). On the regular family (9.51) has no error
loss and bounds `#bad ≤ |H| + #good` whatever the Output constants. -/
def Eq954RegularInput (d C954 : ℕ) : Prop :=
  ∀ (p : Proposition325Parameters) (ell : PositiveCumulantLayerIndex p.L)
    (source : InitialGainMolecule),
    QualifiedMember (p.fParameters ell) .regular source →
    ∀ (input : QualifiedSourceInput source .regular d p.epsilon) (constants : Constants)
      (output : Output constants input), LowerNoWeakExport output →
    ∀ leaf : Leaf output.word, Eq954LeafCountBoundCore C954 output.toPerLeafCore leaf

/-- **Named input (ii), normalized `F^err` families: the (9.54) counts** for every normalized
`F^err` Output with the lower no-weak export whose constants satisfy `admissible`. -/
def Eq954ErrorInputOn (d : ℕ) (admissible : Constants → Prop) (C954 : ℕ) : Prop :=
  ∀ (p : Proposition325Parameters) (ell : PositiveCumulantLayerIndex p.L)
    (source : InitialGainMolecule),
    Proposition97NormalizedError.Member (p.fParameters ell) source →
    ∀ (input : Proposition97NormalizedError.SourceInput source d p.epsilon)
      (constants : Constants), admissible constants →
    ∀ (output : Proposition97NormalizedError.Output constants input),
      NormalizedErrorLowerNoWeakExport output →
    ∀ leaf : Leaf output.word, Eq954LeafCountBoundCore C954 output.toPerLeafCore leaf

/-- **Named input (ii), normalized `F^err` families, all constants**: the form the frozen head
`UniformActualCandidateLeafSumProducer` needs. Its error loss `C* · |H|` in (9.51) only gives
`#bad ≤ |H| + #good + C* |H| / (d - 1)`, so a universal `C954` over ALL Output constants is not
expected; see `NinePointTwoPerLeafInputsBounded`. -/
def Eq954ErrorInput (d C954 : ℕ) : Prop :=
  ∀ (p : Proposition325Parameters) (ell : PositiveCumulantLayerIndex p.L)
    (source : InitialGainMolecule),
    Proposition97NormalizedError.Member (p.fParameters ell) source →
    ∀ (input : Proposition97NormalizedError.SourceInput source d p.epsilon)
      (constants : Constants) (output : Proposition97NormalizedError.Output constants input),
      NormalizedErrorLowerNoWeakExport output →
    ∀ leaf : Leaf output.word, Eq954LeafCountBoundCore C954 output.toPerLeafCore leaf

theorem Eq954ErrorInput.on {d C954 : ℕ} (h : Eq954ErrorInput d C954) :
    Eq954ErrorInputOn d (fun _ => True) C954 :=
  fun p ell source member input constants _ output exported =>
    h p ell source member input constants output exported

/-- **The named inputs of the Section 9.2 per-leaf chain for the frozen head**: the per-leaf
sector bound in the capped (9.81) form (`CappedLeafSumInput`; from the unweighted event fold by
`cappedLeafSumInput_of_transfers`), and the (9.54) counts with one constant for both families and
ALL Output constants. The other counting hypotheses of the per-leaf bound (the unselected source
atoms and terminals, the line count, `1 ≤ ρ`, the source size) are proved
(`Section92ActualLeafCountsB`). -/
structure NinePointTwoPerLeafInputs (d Gamma : ℕ) (hd : 2 ≤ d) : Prop where
  sector : CappedLeafSumInput d Gamma hd
  eq954 : ∃ C954 : ℕ, Eq954RegularInput d C954 ∧ Eq954ErrorInput d C954

/-- **The named inputs with the (9.54) constant of the error families depending on a bound of
the Output constant `C*`**: the realistic form (Part 6, p. 90: the error loss `C* |H|` of (9.51)
enters the count). -/
structure NinePointTwoPerLeafInputsBounded (d Gamma : ℕ) (hd : 2 ≤ d) : Prop where
  sector : CappedLeafSumInput d Gamma hd
  eq954Regular : ∃ C954 : ℕ, Eq954RegularInput d C954
  eq954Error : ∀ cStarBound : ℝ, ∃ C954 : ℕ,
    Eq954ErrorInputOn d (fun constants => constants.cStar ≤ cStarBound) C954

theorem NinePointTwoPerLeafInputs.toBounded {d Gamma : ℕ} {hd : 2 ≤ d}
    (inputs : NinePointTwoPerLeafInputs d Gamma hd) : NinePointTwoPerLeafInputsBounded d Gamma hd :=
  ⟨inputs.sector, inputs.eq954.elim fun C954 both => ⟨C954, both.1⟩,
    fun _ => inputs.eq954.elim fun C954 both =>
      ⟨C954, fun p ell source member input constants _ output exported =>
        both.2 p ell source member input constants output exported⟩⟩

/-- The (9.54) counts are monotone in their constant. -/
theorem eq954LeafCountBoundCore_mono {source : InitialGainMolecule} {family : Family} {d : ℕ}
    {epsilon : ℝ} {constants : Constants} {input : QualifiedSourceInput source family d epsilon}
    {output : PerLeafCore constants input} {leaf : Leaf output.word} {C C' : ℕ} (le : C ≤ C')
    (h : Eq954LeafCountBoundCore C output leaf) : Eq954LeafCountBoundCore C' output leaf :=
  ⟨h.notNormalThree_le.trans (Nat.mul_le_mul_right _ le),
    h.deleted_le.trans (Nat.mul_le_mul_right _ le),
    h.emptyEnd_le.trans (Nat.mul_le_mul_right _ le)⟩

theorem Eq954RegularInput.mono {d C C' : ℕ} (le : C ≤ C') (h : Eq954RegularInput d C) :
    Eq954RegularInput d C' :=
  fun p ell source member input constants output exported leaf =>
    eq954LeafCountBoundCore_mono le (h p ell source member input constants output exported leaf)

theorem Eq954ErrorInputOn.mono {d C C' : ℕ} {admissible : Constants → Prop} (le : C ≤ C')
    (h : Eq954ErrorInputOn d admissible C) : Eq954ErrorInputOn d admissible C' :=
  fun p ell source member input constants allowed output exported leaf =>
    eq954LeafCountBoundCore_mono le
      (h p ell source member input constants allowed output exported leaf)

end Inputs

/-! ## The per-leaf sector bound from the unweighted event fold -/

section EventFold

open Section92ActualCoveredWordFullAssemblyB
open Section92ActualPerLeafRateB Section92ActualLeafCountsB

/-- **The capped (9.81) per-leaf bound from the node and terminal transfers** (the unweighted
event fold): `exists_actual_word_981_capped_per_leafB` at the clock parameter
`γ = min 1 (β/40)`, with `C₀ = nineEightyOneConstant d Γ γ Bq` and
`K₀ = nineEightyOneLogExponent d L C954 Cv K₁`; its threshold also contains `e^{-c₁}` and
`e^{-(Bq+1)}` (so `c₁ ≤ |log ε|` and `Bq + 1 ≤ |log ε|`). The counting hypotheses are proved:
`unselectedSourceAtomsCountB`, `unselectedTerminalsCountB` and `source_lineCount_le_leaf`. -/
theorem cappedLeafSumInput_of_transfers (d Gamma : ℕ) (hd : 2 ≤ d)
    (transfers : NodeTerminalTransfersInput d Gamma hd) : CappedLeafSumInput d Gamma hd := by
  intro beta Bq betaPositive BqNonnegative
  set gamma := min 1 (beta / 40) with gammaDef
  have gammaPositive : 0 < gamma := lt_min one_pos (by positivity)
  have gammaUpper : gamma ≤ 1 := min_le_left _ _
  have gammaReserve : gamma ≤ beta / 40 := min_le_right _ _
  refine ⟨nineEightyOneConstant d Gamma gamma Bq,
    nineEightyOneConstant_pos d Gamma gammaPositive BqNonnegative, ?_⟩
  intro layers C954 Cv CvOne
  obtain ⟨c₁, K₁, one_le_c₁, K₁Nonnegative, perWidth⟩ :=
    transfers beta Bq betaPositive BqNonnegative layers Cv CvOne
  refine ⟨nineEightyOneLogExponent d layers C954 Cv K₁,
    nineEightyOneLogExponent_nonneg d layers C954 K₁Nonnegative, ?_⟩
  intro Delta DeltaSmall
  obtain ⟨epsilonT, positiveT, transfersAt⟩ := perWidth Delta DeltaSmall
  obtain ⟨epsilonE, positiveE, perLeafBound⟩ := exists_actual_word_981_capped_per_leafB
    layers Gamma Delta Cv beta gamma hd betaPositive gammaPositive gammaUpper gammaReserve C954
  refine ⟨min epsilonT (min epsilonE (min (Real.exp (-c₁)) (Real.exp (-(Bq + 1))))),
    lt_min positiveT (lt_min positiveE (lt_min (Real.exp_pos _) (Real.exp_pos _))), ?_⟩
  intro p dimensionEq layersEq GammaEq small logSmall tauRange two f0 finite source constants
    input capLayer member tau_same density_same rhoOne output noTwo separated count954 q ell
    before highest T horizon solutionBound schedule X one
  have epsilonPositive := p.epsilon_positive
  have smallT : p.epsilon ≤ epsilonT := small.trans (min_le_left _ _)
  have smallE : p.epsilon ≤ epsilonE := (small.trans (min_le_right _ _)).trans (min_le_left _ _)
  have smallC₁ : p.epsilon ≤ Real.exp (-c₁) :=
    ((small.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have smallBq : p.epsilon ≤ Real.exp (-(Bq + 1)) :=
    ((small.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have logLarge : c₁ ≤ |Real.log p.epsilon| :=
    le_abs_log_of_le_exp_neg epsilonPositive (by linarith) smallC₁
  have BqLog : Bq + 1 ≤ |Real.log p.epsilon| :=
    le_abs_log_of_le_exp_neg epsilonPositive (by linarith) smallBq
  obtain ⟨gammaFold, gammaFoldUpper, cost, t, transfer, terminal, unitNodes, lossNodes,
    terminalBound⟩ := transfersAt p dimensionEq layersEq GammaEq smallT logSmall tauRange two f0
      finite source constants input capLayer member tau_same density_same rhoOne output noTwo
      separated q ell before highest T horizon solutionBound
  obtain ⟨_B, _oneB, perOutput⟩ := perLeafBound p dimensionEq layersEq GammaEq smallE two f0
    finite source .regular constants input capLayer member
  exact perOutput output noTwo separated tau_same tauRange q ell before highest T horizon Bq
    BqNonnegative solutionBound gammaFold gammaFoldUpper c₁ K₁ one_le_c₁ K₁Nonnegative
    logLarge BqLog cost t transfer terminal unitNodes lossNodes terminalBound count954
    (fun leaf => unselectedSourceAtomsCountB output leaf noTwo)
    (fun leaf => unselectedTerminalsCountB output leaf noTwo) rhoOne
    (fun leaf => source_lineCount_le_leaf output leaf) schedule X one

/-- The bounded named inputs from the unweighted event fold and the (9.54) counts. -/
theorem NinePointTwoPerLeafInputsBounded.ofTransfers {d Gamma : ℕ} {hd : 2 ≤ d}
    (transfers : NodeTerminalTransfersInput d Gamma hd)
    (eq954Regular : ∃ C954 : ℕ, Eq954RegularInput d C954)
    (eq954Error : ∀ cStarBound : ℝ, ∃ C954 : ℕ,
      Eq954ErrorInputOn d (fun constants => constants.cStar ≤ cStarBound) C954) :
    NinePointTwoPerLeafInputsBounded d Gamma hd :=
  ⟨cappedLeafSumInput_of_transfers d Gamma hd transfers, eq954Regular, eq954Error⟩

end EventFold

/-! ## The leaf sum of one source from the per-leaf sector bound -/

section SourceSum

open Section92ActualCoveredWordFullAssemblyB Section92ActualCoveredWordVelocityTailB
open Section92ActualPerLeafRateB Section92ActualLeafCountsB
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open BlueprintActualCoveredNativeLayerRecursion
open Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualMeasurableLayerApproximation

/-- **The (9.81) leaf sum of one source from the capped per-leaf bound**: at a threshold below
the capped bound's, `e^{-max 1 (endDyadicConstant)}` and the tail threshold, the normalized whole
PLUS integral of the original magnitude on the scheduled joint measure is at most the leaf sum
of the (9.81) scalars at `C = C₀ · dyadicFactor` and `K = K₀ + 2 C954 + 1`
(`normalized_originalPlus_le_leafScalar_sum_of_capped`). The source size bounds are the natural
caps (`lineCount_cast_le_log_pow`, `atomCount_cast_le_log_pow`); `2 ≤ |log ε|` comes from
`Γ + 2 ≤ |log ε|`. -/
theorem normalized_originalPlus_le_leafScalar_sum_of_cappedAt {d Gamma : ℕ} (hd : 2 ≤ d)
    {beta Bq C₀ : ℝ} {layers C954 : ℕ} {Cv K₀ : ℝ} {Delta : PositiveLayerWidth} {epsilonC : ℝ}
    (cappedAt : CappedLeafSumAt d Gamma hd beta Bq C₀ layers C954 Cv K₀ Delta epsilonC)
    (reserve : ℝ) (betaPositive : 0 < beta) (reservePositive : 0 < reserve)
    (reserveUpper : reserve ≤ 1) (reserveRoom : 5 * reserve ≤ beta)
    (capRoom : ((velocityTailSizeExponent d layers : ℕ) : ℝ) + 2 ≤ 2 * Cv)
    (BqNonnegative : 0 ≤ Bq) (C₀Positive : 0 < C₀) (K₀Nonnegative : 0 ≤ K₀)
    (p : Proposition325Parameters) (dimensionEq : p.scaleDimension = d)
    (layersEq : p.L = layers) (GammaEq : p.Gamma = Gamma)
    (small : p.epsilon ≤ min epsilonC (min (Real.exp (-max 1 (endDyadicConstant d reserve).toReal))
      (tailThreshold d reserve (max 1 (velocityTailLineConstant d beta Bq))
        (min 1 (C₀ * dyadicFactor d reserve * (Delta.1 : ℝ))))))
    (logSmall : (p.Gamma : ℝ) + 2 ≤ |Real.log p.epsilon|) (tauRange : p.tau.1 ≤ Delta.1)
    (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
    (source : InitialGainMolecule) (constants : Constants)
    (input : QualifiedSourceInput source .regular d p.epsilon)
    (capLayer : PositiveCumulantLayerIndex p.L)
    (member : source.ExactIsFRepresentative (p.fParameters capLayer) ∨
      source.ExactIsFErrorRepresentativeBounded (p.fParameters capLayer))
    (tau_same : input.tau = p.tau)
    (density_same : input.fA = actualMeasurableLayerApproximation p hd two f0 finite)
    (rhoOne : 1 ≤ source.definition71Rho)
    (output : PerLeafCore constants input)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (separated : ThirtyThreeBSeparatedOnRestrictionCore output)
    (count954 : ∀ leaf : Leaf output.word, Eq954LeafCountBoundCore C954 output leaf)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) (T : ℝ)
    (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.molecule.data.incidence
        p.epsilon) *
      ∫⁻ raw, ENNReal.ofReal (input.originalPlusQ
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm raw))
        ∂schedule.definition73ScheduledRegularJointMeasure input.presentations p.epsilon ≤
    ∑ leaf : Leaf output.word, ENNReal.ofReal (leafScalar d p.epsilon
      (C₀ * dyadicFactor d reserve) (K₀ + 2 * (C954 : ℝ) + 1) (Delta.1 : ℝ)
      source.molecule.data.incidence.atomCount source.definition71Rho
      (goodCount input output.word leaf) (badCount output.word leaf)) := by
  have epsilonPositive := p.epsilon_positive
  have smallC : p.epsilon ≤ epsilonC := small.trans (min_le_left _ _)
  have smallDyadic : p.epsilon ≤ Real.exp (-max 1 (endDyadicConstant d reserve).toReal) :=
    (small.trans (min_le_right _ _)).trans (min_le_left _ _)
  have smallTail := (small.trans (min_le_right _ _)).trans (min_le_right _ _)
  have dyadicSmall : max 1 (endDyadicConstant d reserve).toReal ≤ |Real.log p.epsilon| :=
    le_abs_log_of_le_exp_neg epsilonPositive (zero_le_one.trans (le_max_left _ _)) smallDyadic
  have GammaNonnegative : (0 : ℝ) ≤ p.Gamma := Nat.cast_nonneg _
  have logTwo : 2 ≤ |Real.log p.epsilon| := by linarith
  have smallGamma : p.epsilon ≤ Real.exp (-((Gamma : ℝ) + 2)) := by
    apply le_exp_neg_of_le_abs_log epsilonPositive p.epsilon_lt_one
    rw [← GammaEq]
    exact logSmall
  have lines := lineCount_cast_le_log_pow p hd dimensionEq layersEq GammaEq smallGamma
    source capLayer member
  have atoms := atomCount_cast_le_log_pow p hd dimensionEq layersEq GammaEq smallGamma
    source capLayer member
  exact normalized_originalPlus_le_leafScalar_sum_of_capped p hd two f0 finite input
    tau_same density_same Cv beta reserve ((velocityTailSizeExponent d layers : ℕ) : ℝ) Bq C₀ K₀
    (Delta.1 : ℝ) C954 betaPositive reservePositive reserveUpper reserveRoom capRoom
    BqNonnegative C₀Positive K₀Nonnegative Delta.2 q ell before highest T horizon solutionBound
    logTwo dyadicSmall smallTail lines atoms rhoOne output
    (fun leaf => (count954 leaf).emptyEnd_le) schedule
    (cappedAt p dimensionEq layersEq GammaEq smallC logSmall tauRange two f0 finite source
      constants input capLayer member tau_same density_same rhoOne output noTwo separated
      count954 q ell before highest T horizon solutionBound schedule)

end SourceSum

/-! ## The per-candidate leaf sums from the named inputs -/

section Candidates

open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5InitialGainFullSourceTarget Section5InitialGainFullSourceWholeSum
open Section5InitialGainErrorSourceTarget Section5InitialGainErrorWholeSum
open Section5ActualFirstErrorWholeBound Section5ActualMeasurableLayerApproximation
open Section6InitialGainImageIntegralGrouping Section6FirstErrorAttainedIntegralGrouping
open Section92InitialLinkCandidateData Section92NormalizedRegularQualification
open Boltzmann.Molecule.Section10
open Prop97ActualSourceFamilyQualification BlueprintClassIntegralRateContract
open Boltzmann.Kinetic BlueprintNativeLayerRecursion BlueprintActualCoveredNativeLayerRecursion
open Boltzmann.Estimates.BlueprintActualImageClassRateAssembly
open MixedFixedRootComposition.Blocks
open Section92ActualCoveredWordVelocityTailB

variable {parameters : Proposition325Parameters} {d : ℕ}
  (hd : 2 ≤ d)
  (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
  (ell : PositiveCumulantLayerIndex parameters.L)
  (convention : InitialLinkBoundaryConvention)

/-- `LaterErrorCandidateLeafSum` restricted to the Outputs whose constants are `admissible`. -/
def LaterErrorCandidateLeafSumOn (admissible : Constants → Prop) (C K Delta : ℝ) : Prop :=
  ∀ (later : 2 ≤ ell.1) (compatible : parameters.DimensionCompatible d)
    (s : ℕ), 1 ≤ s → ∀ (rootCap : s ≤ parameters.A ell.1)
    (target : ↥(identitySourceTargetImage later hd compatible rootCap))
    (candidate : Candidate
      (errorSourceImageRepresentative later hd compatible rootCap target).1.molecule),
    Proposition97NormalizedError.Member (parameters.fParameters ell)
      (laterErrorImageCandidate hd later compatible rootCap target candidate) →
    ∀ (outputConstants : Proposition97Qualified.Constants), admissible outputConstants →
    ∀ (output : Proposition97NormalizedError.Output outputConstants
        (laterErrorImageCandidateInput hd two f0 finite convention later compatible rootCap
          target candidate)),
      Proposition97Qualified.NormalizedErrorLowerNoWeakExport output →
      candidateOriginalPlusIntegral
          (originalSchedule (errorSourceImageRepresentative later hd compatible rootCap target).1)
          (actualErrorImagePhysicalInput later hd compatible rootCap two f0 finite convention
            target)
          ((laterErrorImageCandidateInput hd two f0 finite convention later compatible rootCap
            target candidate).originalPlusQ) ≤
        ∑ leaf : Proposition97Qualified.Leaf output.word,
          ENNReal.ofReal (leafScalar d parameters.epsilon C K Delta
            (laterErrorImageCandidate hd later compatible rootCap target
              candidate).molecule.data.incidence.atomCount
            (laterErrorImageCandidate hd later compatible rootCap target candidate).definition71Rho
            (Proposition97Qualified.goodCount
              (laterErrorImageCandidateInput hd two f0 finite convention later compatible rootCap
                target candidate).toQualifiedSourceInput
              output.word leaf)
            (Proposition97Qualified.badCount output.word leaf))

/-- `FirstErrorCandidateLeafSum` restricted to the Outputs whose constants are `admissible`. -/
def FirstErrorCandidateLeafSumOn (admissible : Constants → Prop) (C K Delta : ℝ) : Prop :=
  ∀ (first : ell.1 = 1) (s : ℕ), 1 ≤ s → ∀ (rootCap : s ≤ parameters.A ell.1)
    (target : ↥(firstErrorAttainedTargetImage first rootCap))
    (candidate : Candidate
      (actualFirstErrorAttainedRepresentative first rootCap target).1.molecule),
    Proposition97NormalizedError.Member (parameters.fParameters ell)
      (firstErrorImageCandidate first rootCap target candidate) →
    ∀ (outputConstants : Proposition97Qualified.Constants), admissible outputConstants →
    ∀ (output : Proposition97NormalizedError.Output outputConstants
        (firstErrorImageCandidateInput hd two f0 finite first rootCap target candidate)),
      Proposition97Qualified.NormalizedErrorLowerNoWeakExport output →
      candidateOriginalPlusIntegral
          (originalSchedule (actualFirstErrorAttainedRepresentative first rootCap target).1)
          (actualFirstErrorAttainedPhysicalInput first rootCap hd two f0 finite
            InitialLinkBoundaryConvention.near target)
          ((firstErrorImageCandidateInput hd two f0 finite first rootCap target
            candidate).originalPlusQ) ≤
        ∑ leaf : Proposition97Qualified.Leaf output.word,
          ENNReal.ofReal (leafScalar d parameters.epsilon C K Delta
            (firstErrorImageCandidate first rootCap target
              candidate).molecule.data.incidence.atomCount
            (firstErrorImageCandidate first rootCap target candidate).definition71Rho
            (Proposition97Qualified.goodCount
              (firstErrorImageCandidateInput hd two f0 finite first rootCap target
                candidate).toQualifiedSourceInput
              output.word leaf)
            (Proposition97Qualified.badCount output.word leaf))

theorem laterErrorCandidateLeafSum_of_on {C K Delta : ℝ}
    (h : LaterErrorCandidateLeafSumOn hd two f0 finite ell convention (fun _ => True) C K Delta) :
    LaterErrorCandidateLeafSum hd two f0 finite ell convention C K Delta :=
  fun later compatible s positiveS rootCap target candidate member outputConstants output
    exported =>
  h later compatible s positiveS rootCap target candidate member outputConstants trivial output
    exported

theorem firstErrorCandidateLeafSum_of_on {C K Delta : ℝ}
    (h : FirstErrorCandidateLeafSumOn hd two f0 finite ell (fun _ => True) C K Delta) :
    FirstErrorCandidateLeafSum hd two f0 finite ell C K Delta :=
  fun first s positiveS rootCap target candidate member outputConstants output exported =>
  h first s positiveS rootCap target candidate member outputConstants trivial output exported

end Candidates

section Production

open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5InitialGainFullSourceTarget Section5InitialGainFullSourceWholeSum
open Section5InitialGainErrorSourceTarget Section5InitialGainErrorWholeSum
open Section5ActualFirstErrorWholeBound Section5ActualMeasurableLayerApproximation
open Section6InitialGainImageIntegralGrouping Section6FirstErrorAttainedIntegralGrouping
open Section92InitialLinkCandidateData Section92NormalizedRegularQualification
open Boltzmann.Molecule.Section10
open Prop97ActualSourceFamilyQualification BlueprintClassIntegralRateContract
open Boltzmann.Kinetic BlueprintNativeLayerRecursion BlueprintActualCoveredNativeLayerRecursion
open Boltzmann.Estimates.BlueprintActualImageClassRateAssembly
open MixedFixedRootComposition.Blocks
open Section92ActualCoveredWordVelocityTailB Section92ActualCoveredWordFullAssemblyB

/-- **The per-candidate leaf sums from the per-leaf sector bound and the (9.54) counts.**
For the datum `T β A B0`: the solution bound `Bq` of the standing Bol hypothesis, the reserve
`min 1 (β/5)`, the sector constant `C₀` and `C = C₀ · dyadicFactor` (before the layer count);
for the layer count and a (9.54) constant `C954` with its counts on the admissible Outputs: the
cap `Cv = max 1 ((S + 2)/2)` (`S` the natural-cap size exponent), the sector exponent `K₀` and
`K = K₀ + 2 C954 + 1`; for the payment width, the minimum of the sector threshold, the dyadic
threshold and the tail threshold. Every actual candidate of a nonempty root set of the three
families then satisfies the (9.81) leaf sum: the candidate integral is the normalized original
PLUS integral on the scheduled joint measure of the original schedule
(`candidateOriginalPlusIntegral_eq_scheduled`); the candidate input carries the original full
chart, presentations, physical width and density; `1 ≤ ρ` at the nonempty roots, `noTwo` and
the membership from the published qualification, (9.23) from the lower no-weak export, and
`normalized_originalPlus_le_leafScalar_sum_of_cappedAt` applies to its Output's core. -/
theorem candidateLeafSums_of_capped (d Gamma : ℕ) (hd : 2 ≤ d)
    (sector : CappedLeafSumInput d Gamma hd) :
    ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∀ (C954 : ℕ) (admissible : Constants → Prop),
        Eq954RegularInput d C954 → Eq954ErrorInputOn d admissible C954 →
        ∃ K : ℝ, 0 ≤ K ∧ ∀ Delta : ℝ, 0 < Delta → Delta < 1 →
          ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
          ∀ (parameters : Proposition325Parameters),
            parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
            parameters.epsilon ≤ epsilon0 →
            (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon| →
            (parameters.tau.1 : ℝ) ≤ Delta → nativeGridTime parameters parameters.L ≤ T →
            ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
              (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
              (q : TimeDependentDensity d),
              (∀ t ∈ paperSolutionTimeInterval T,
                BolNormBounded beta (q t)
                  (Boltzmann.Main.theoremOneSpatialEssentialDensityCoefficient beta T A B0
                    d).toReal) →
              ∀ (convention : InitialLinkBoundaryConvention)
                (ell : PositiveCumulantLayerIndex parameters.L),
                ActualCoveredProposition61Before parameters hd two f0 finite beta q ell.1 →
                RegularCandidateLeafSum hd two f0 finite ell convention C K Delta ∧
                  LaterErrorCandidateLeafSumOn hd two f0 finite ell convention admissible C K
                    Delta ∧
                  FirstErrorCandidateLeafSumOn hd two f0 finite ell admissible C K Delta := by
  intro T beta A B0 _nonnegativeT betaPositive _nonnegativeA _nonnegativeB0
  set Bq := (Boltzmann.Main.theoremOneSpatialEssentialDensityCoefficient beta T A B0 d).toReal
    with BqDef
  have BqNonnegative : 0 ≤ Bq := ENNReal.toReal_nonneg
  set reserve := min 1 (beta / 5) with reserveDef
  have reservePositive : 0 < reserve := lt_min one_pos (by positivity)
  have reserveUpper : reserve ≤ 1 := min_le_left _ _
  have reserveRoom : 5 * reserve ≤ beta := by
    have := min_le_right 1 (beta / 5)
    linarith
  obtain ⟨C₀, C₀Positive, perLayers⟩ := sector beta Bq betaPositive BqNonnegative
  refine ⟨C₀ * dyadicFactor d reserve,
    mul_pos C₀Positive (lt_of_lt_of_le one_pos (one_le_dyadicFactor d reserve)), ?_⟩
  intro L _positiveL C954 admissible regular954 error954
  set Cv := max 1 ((((velocityTailSizeExponent d L : ℕ) : ℝ) + 2) / 2) with CvDef
  have CvOne : 1 ≤ Cv := le_max_left _ _
  have capRoom : ((velocityTailSizeExponent d L : ℕ) : ℝ) + 2 ≤ 2 * Cv := by
    have := le_max_right 1 ((((velocityTailSizeExponent d L : ℕ) : ℝ) + 2) / 2)
    linarith
  obtain ⟨K₀, K₀Nonnegative, perWidth⟩ := perLayers L C954 Cv CvOne
  have C954Nonnegative : (0 : ℝ) ≤ C954 := Nat.cast_nonneg C954
  refine ⟨K₀ + 2 * (C954 : ℝ) + 1, by linarith, ?_⟩
  intro Delta DeltaPositive DeltaSmall
  let width : PositiveLayerWidth := ⟨⟨Delta, DeltaPositive.le⟩, NNReal.coe_pos.mp DeltaPositive⟩
  obtain ⟨epsilonC, positiveC, cappedAt⟩ := perWidth width DeltaSmall
  refine ⟨min epsilonC (min (Real.exp (-max 1 (endDyadicConstant d reserve).toReal))
      (tailThreshold d reserve (max 1 (velocityTailLineConstant d beta Bq))
        (min 1 (C₀ * dyadicFactor d reserve * Delta)))),
    lt_min positiveC (lt_min (Real.exp_pos _) (tailThreshold_pos _ _ _ _)), ?_⟩
  intro parameters compatible sameL sameGamma small logSmall widthBound gridBound two f0 finite q
    standing convention ell coveredBefore
  have widthLe : parameters.tau.1 ≤ width.1 := NNReal.coe_le_coe.mp widthBound
  have horizon : (parameters.L : ℝ) * (parameters.tau.1 : ℝ) ≤ T := by
    simpa only [BlueprintNativeLayerRecursion.nativeGridTime, NNReal.coe_mul,
      NNReal.coe_natCast] using gridBound
  have solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq := standing
  refine ⟨?_, ?_, ?_⟩
  · intro H nonempty cap target candidate member outputConstants output exported
    rw [candidateOriginalPlusIntegral_eq_scheduled]
    have noTwo : (actualRegularImageCandidate cap target
        candidate).molecule.data.incidence.NoTwoOvSegments := member.2.noTwoOvSegments
    have rhoOne : 1 ≤ (actualRegularImageCandidate cap target candidate).definition71Rho := by
      apply Section92ActualLeafCountsB.one_le_definition71Rho_of_rootCard_pos
      rw [actualRegularImageCandidate_rootCard cap target candidate]
      exact nonempty.card_pos
    have separated := thirtyThreeBSeparatedOnRestriction_of_lowerNoWeakCore output.toPerLeafCore
      noTwo (lowerNoWeakExport_core output exported)
    have highest : (actualRegularImageCandidate cap target
        candidate).molecule.data.layers.bounds.ellHi ≤ ell.1 := member.1.2.1.le
    exact normalized_originalPlus_le_leafScalar_sum_of_cappedAt hd cappedAt reserve betaPositive
      reservePositive reserveUpper reserveRoom capRoom BqNonnegative C₀Positive K₀Nonnegative
      parameters compatible sameL sameGamma small logSmall widthLe two f0 finite
      (actualRegularImageCandidate cap target candidate) outputConstants
      (actualRegularImageCandidateInput cap hd two f0 finite convention target candidate) ell
      (Section92ActualLeafCountsB.member_of_regularQualifiedMember member) rfl rfl rhoOne
      output.toPerLeafCore noTwo separated
      (regular954 parameters ell _ member _ outputConstants output exported) q ell.1
      coveredBefore highest T horizon solutionBound
      (originalSchedule (fullSourceImageRepresentative cap target).1)
  · intro later compatible' s positiveS rootCap target candidate member outputConstants
      admissibleConstants output exported
    rw [candidateOriginalPlusIntegral_eq_scheduled]
    obtain ⟨_aligned, _roots, _rootCount, _profile, _bounds, perCandidate⟩ :=
      actualErrorImage_input_readback later hd compatible' rootCap two f0 finite convention target
    obtain ⟨roots, _profileEq, _candidateAligned⟩ := perCandidate candidate
    have rhoOne : 1 ≤ (laterErrorImageCandidate hd later compatible' rootCap target
        candidate).definition71Rho :=
      Section92ActualLeafCountsB.one_le_definition71Rho_of_rootLabelSet _ (Finset.Icc 1 s)
        (Finset.nonempty_Icc.mpr positiveS) roots
    have noTwo : (laterErrorImageCandidate hd later compatible' rootCap target
        candidate).molecule.data.incidence.NoTwoOvSegments := member.1.2.noTwoOvSegments
    have separated := thirtyThreeBSeparatedOnRestriction_of_lowerNoWeakCore output.toPerLeafCore
      noTwo exported
    have highest : (laterErrorImageCandidate hd later compatible' rootCap target
        candidate).molecule.data.layers.bounds.ellHi ≤ ell.1 := member.1.1.1.2.1.le
    exact normalized_originalPlus_le_leafScalar_sum_of_cappedAt hd cappedAt reserve betaPositive
      reservePositive reserveUpper reserveRoom capRoom BqNonnegative C₀Positive K₀Nonnegative
      parameters compatible sameL sameGamma small logSmall widthLe two f0 finite
      (laterErrorImageCandidate hd later compatible' rootCap target candidate) outputConstants
      (laterErrorImageCandidateInput hd two f0 finite convention later compatible' rootCap
        target candidate).toQualifiedSourceInput ell
      (Section92ActualLeafCountsB.member_of_normalizedErrorMember member) rfl rfl rhoOne
      output.toPerLeafCore noTwo separated
      (error954 parameters ell _ member _ outputConstants admissibleConstants output exported)
      q ell.1 coveredBefore highest T horizon solutionBound
      (originalSchedule (errorSourceImageRepresentative later hd compatible' rootCap target).1)
  · intro first s positiveS rootCap target candidate member outputConstants admissibleConstants
      output exported
    rw [candidateOriginalPlusIntegral_eq_scheduled]
    obtain ⟨_aligned, _gain, _roots, _rootCount, _profile, _bounds, perCandidate⟩ :=
      actualFirstErrorAttained_input_readback first rootCap hd two f0 finite
        InitialLinkBoundaryConvention.near target
    obtain ⟨roots, _profileEq, _candidateAligned⟩ := perCandidate candidate
    have rhoOne : 1 ≤ (firstErrorImageCandidate first rootCap target candidate).definition71Rho :=
      Section92ActualLeafCountsB.one_le_definition71Rho_of_rootLabelSet _ (Finset.Icc 1 s)
        (Finset.nonempty_Icc.mpr positiveS) roots
    have noTwo : (firstErrorImageCandidate first rootCap target
        candidate).molecule.data.incidence.NoTwoOvSegments := member.1.2.noTwoOvSegments
    have separated := thirtyThreeBSeparatedOnRestriction_of_lowerNoWeakCore output.toPerLeafCore
      noTwo exported
    have highest : (firstErrorImageCandidate first rootCap target
        candidate).molecule.data.layers.bounds.ellHi ≤ ell.1 := member.1.1.1.2.1.le
    exact normalized_originalPlus_le_leafScalar_sum_of_cappedAt hd cappedAt reserve betaPositive
      reservePositive reserveUpper reserveRoom capRoom BqNonnegative C₀Positive K₀Nonnegative
      parameters compatible sameL sameGamma small logSmall widthLe two f0 finite
      (firstErrorImageCandidate first rootCap target candidate) outputConstants
      (firstErrorImageCandidateInput hd two f0 finite first rootCap target
        candidate).toQualifiedSourceInput ell
      (Section92ActualLeafCountsB.member_of_normalizedErrorMember member) rfl rfl rhoOne
      output.toPerLeafCore noTwo separated
      (error954 parameters ell _ member _ outputConstants admissibleConstants output exported)
      q ell.1 coveredBefore highest T horizon solutionBound
      (originalSchedule (actualFirstErrorAttainedRepresentative first rootCap target).1)

end Production

/-! ## The leaf-sum producers and Theorem 1 -/

section Producers

open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5InitialGainFullSourceTarget Section5InitialGainFullSourceWholeSum
open Section5InitialGainErrorSourceTarget Section5InitialGainErrorWholeSum
open Section5ActualFirstErrorWholeBound Section5ActualMeasurableLayerApproximation
open Section6InitialGainImageIntegralGrouping Section6FirstErrorAttainedIntegralGrouping
open Section92InitialLinkCandidateData Section92NormalizedRegularQualification
open Boltzmann.Molecule.Section10
open Prop97ActualSourceFamilyQualification BlueprintClassIntegralRateContract
open Boltzmann.Kinetic BlueprintNativeLayerRecursion BlueprintActualCoveredNativeLayerRecursion
open Boltzmann.Estimates.BlueprintActualImageClassRateAssembly
open Boltzmann.Estimates.BlueprintActualImageCandidateRootedRates
open Boltzmann.Main.BlueprintActualCoveredTheoremOneFromScaledProducers
open Boltzmann.Main.BlueprintActualCoveredTheoremOneFromNamedProducers
open Boltzmann.Main.BlueprintActualCoveredTheoremOneFromCandidateLeafSum
open Section92DiscreteInterpolation Section92WholeRateNumericAbsorption

/-- **The uniform per-candidate leaf-sum producer from the named inputs** (the frozen head of
`Section92ActualCandidateLeafSum`). The (9.54) input of the error families is quantified over
ALL Output constants, as the frozen head requires (`Eq954ErrorInput`). -/
theorem uniformActualCandidateLeafSumProducer_of_inputs (d Gamma : ℕ) (hd : 2 ≤ d)
    (inputs : NinePointTwoPerLeafInputs d Gamma hd) :
    UniformActualCandidateLeafSumProducer d Gamma hd := by
  intro T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0
  obtain ⟨C954, regular954, error954⟩ := inputs.eq954
  obtain ⟨C, positiveC, perL⟩ := candidateLeafSums_of_capped d Gamma hd inputs.sector
    T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0
  refine ⟨C, positiveC, fun L positiveL => ?_⟩
  obtain ⟨K, nonnegativeK, perWidth⟩ :=
    perL L positiveL C954 (fun _ => True) regular954 error954.on
  refine ⟨K, nonnegativeK, fun Delta positiveDelta smallDelta => ?_⟩
  obtain ⟨epsilon0, positive0, sums⟩ := perWidth Delta positiveDelta smallDelta
  refine ⟨epsilon0, positive0, ?_⟩
  intro parameters compatible sameL sameGamma small logSmall widthBound gridBound two f0 finite q
    _regularity _solution _maxwellian standing convention ell coveredBefore
  obtain ⟨regular, later, first⟩ := sums parameters compatible sameL sameGamma small logSmall
    widthBound gridBound two f0 finite q standing convention ell coveredBefore
  exact ⟨regular, laterErrorCandidateLeafSum_of_on hd two f0 finite ell convention later,
    firstErrorCandidateLeafSum_of_on hd two f0 finite ell first⟩

/-- **The per-candidate leaf-sum producer with the error-family Outputs of bounded `C*`**: the
frozen `UniformActualCandidateLeafSumProducer` with the error leaf sums read only at the
Outputs whose constant `C*` is at most a bound fixed after the layer count and before `K`. This
is the form the class-rate consumer uses (the Proposition 9.7 export constants are fixed by the
layer count), and the form in which the error loss `C* |H|` of (9.51) can enter (9.54). -/
def UniformActualCandidateLeafSumProducerBounded (d Gamma : ℕ) (hd : 2 ≤ d) : Prop :=
  ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∀ cStarBound : ℝ, ∃ K : ℝ, 0 ≤ K ∧
      ∀ Delta : ℝ, 0 < Delta → Delta < 1 → ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
        ∀ (parameters : Proposition325Parameters),
          parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
          parameters.epsilon ≤ epsilon0 →
          (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon| →
          (parameters.tau.1 : ℝ) ≤ Delta → nativeGridTime parameters parameters.L ≤ T →
          ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
            (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
            (q : TimeDependentDensity d),
            Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B0 f0 →
            FiniteIntervalClassicalBoltzmannSolution T f0 q →
            Boltzmann.Main.maxwellianEssSupBound beta A q T →
            (∀ t ∈ paperSolutionTimeInterval T,
              BolNormBounded beta (q t)
                (Boltzmann.Main.theoremOneSpatialEssentialDensityCoefficient beta T A B0
                  d).toReal) →
            ∀ (convention : InitialLinkBoundaryConvention)
              (ell : PositiveCumulantLayerIndex parameters.L),
              ActualCoveredProposition61Before parameters hd two f0 finite beta q ell.1 →
              RegularCandidateLeafSum hd two f0 finite ell convention C K Delta ∧
                LaterErrorCandidateLeafSumOn hd two f0 finite ell convention
                  (fun constants => constants.cStar ≤ cStarBound) C K Delta ∧
                FirstErrorCandidateLeafSumOn hd two f0 finite ell
                  (fun constants => constants.cStar ≤ cStarBound) C K Delta

/-- The frozen head implies the bounded one. -/
theorem uniformActualCandidateLeafSumProducerBounded_of_frozen (d Gamma : ℕ) (hd : 2 ≤ d)
    (frozen : UniformActualCandidateLeafSumProducer d Gamma hd) :
    UniformActualCandidateLeafSumProducerBounded d Gamma hd := by
  intro T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0
  obtain ⟨C, positiveC, perL⟩ :=
    frozen T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0
  refine ⟨C, positiveC, fun L positiveL _cStarBound => ?_⟩
  obtain ⟨K, nonnegativeK, perWidth⟩ := perL L positiveL
  refine ⟨K, nonnegativeK, fun Delta positiveDelta smallDelta => ?_⟩
  obtain ⟨epsilon0, positive0, sums⟩ := perWidth Delta positiveDelta smallDelta
  refine ⟨epsilon0, positive0, ?_⟩
  intro parameters compatible sameL sameGamma small logSmall widthBound gridBound two f0 finite q
    regularity solution maxwellian standing convention ell coveredBefore
  obtain ⟨regular, later, first⟩ := sums parameters compatible sameL sameGamma small logSmall
    widthBound gridBound two f0 finite q regularity solution maxwellian standing convention ell
    coveredBefore
  exact ⟨regular,
    fun later' compatible' s positiveS rootCap target candidate member outputConstants _ output
      exported => later later' compatible' s positiveS rootCap target candidate member
        outputConstants output exported,
    fun first' s positiveS rootCap target candidate member outputConstants _ output exported =>
      first first' s positiveS rootCap target candidate member outputConstants output exported⟩

/-- **The bounded per-candidate leaf-sum producer from the realistic named inputs**: the
(9.54) constant of the error families may depend on the bound of `C*`. -/
theorem uniformActualCandidateLeafSumProducerBounded_of_inputs (d Gamma : ℕ) (hd : 2 ≤ d)
    (inputs : NinePointTwoPerLeafInputsBounded d Gamma hd) :
    UniformActualCandidateLeafSumProducerBounded d Gamma hd := by
  intro T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0
  obtain ⟨C954r, regular954⟩ := inputs.eq954Regular
  obtain ⟨C, positiveC, perL⟩ := candidateLeafSums_of_capped d Gamma hd inputs.sector
    T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0
  refine ⟨C, positiveC, fun L positiveL cStarBound => ?_⟩
  obtain ⟨C954e, error954⟩ := inputs.eq954Error cStarBound
  obtain ⟨K, nonnegativeK, perWidth⟩ := perL L positiveL (max C954r C954e)
    (fun constants => constants.cStar ≤ cStarBound)
    (regular954.mono (le_max_left _ _)) (error954.mono (le_max_right _ _))
  refine ⟨K, nonnegativeK, fun Delta positiveDelta smallDelta => ?_⟩
  obtain ⟨epsilon0, positive0, sums⟩ := perWidth Delta positiveDelta smallDelta
  refine ⟨epsilon0, positive0, ?_⟩
  intro parameters compatible sameL sameGamma small logSmall widthBound gridBound two f0 finite q
    _regularity _solution _maxwellian standing convention ell coveredBefore
  exact sums parameters compatible sameL sameGamma small logSmall widthBound gridBound two f0
    finite q standing convention ell coveredBefore

/-- **The bounded leaf-sum producer yields the scaled rooted per-candidate rates at the
positive root sets**: `uniformActualImageCandidateRateProducerScaledPositive_of_leafSum` with
the Proposition 9.7 export constants obtained before `K` (they depend on the layer count only)
and `cStarBound = C*` of the export. -/
theorem uniformActualImageCandidateRateProducerScaledPositive_of_leafSumBounded
    (d Gamma : ℕ) (hd : 2 ≤ d)
    (leafSum : UniformActualCandidateLeafSumProducerBounded d Gamma hd) :
    UniformActualImageCandidateRateProducerScaledPositive d Gamma hd := by
  intro T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0
  obtain ⟨C, positiveC, perL⟩ :=
    leafSum T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0
  refine ⟨68719476736 * C, mul_pos (by norm_num) positiveC, ?_⟩
  intro L positiveL
  obtain ⟨outputConstants, caseBase, epsilonExport, exportPositive, _exportSmall,
    regularExport, errorExport⟩ :=
    Proposition97Qualified.c12_prop97_export d L Gamma hd positiveL
  obtain ⟨K, nonnegativeK, perWidth⟩ := perL L positiveL outputConstants.cStar
  obtain ⟨D, payment⟩ := exists_nat_ge outputConstants.cStar
  have cStarNonnegative : 0 ≤ outputConstants.cStar :=
    zero_le_one.trans outputConstants.cStar_one
  refine ⟨leafSumClassRates C K outputConstants.cStar outputConstants.cThirteen D positiveC
    nonnegativeK cStarNonnegative outputConstants.cThirteen_pos, rfl, ?_⟩
  intro Delta deltaPositive deltaSmall
  obtain ⟨epsilonLeaf, leafPositive, leafRates⟩ := perWidth Delta deltaPositive deltaSmall
  obtain ⟨epsilonNumeric, numericPositive, _numericSmall, absorb⟩ :=
    exists_whole_rate_numeric_absorption d K nonnegativeK
  refine ⟨min epsilonLeaf (min epsilonNumeric (epsilonExport / 2)),
    lt_min leafPositive (lt_min numericPositive (half_pos exportPositive)), ?_⟩
  intro parameters compatible sameL sameGamma small logSmall widthBound gridBound two f0 finite q
    regularity solution maxwellian standing convention ell coveredBefore
  have smallLeaf : parameters.epsilon ≤ epsilonLeaf := small.trans (min_le_left _ _)
  have smallNumeric : parameters.epsilon ≤ epsilonNumeric :=
    (small.trans (min_le_right _ _)).trans (min_le_left _ _)
  have smallExport : parameters.epsilon < epsilonExport :=
    ((small.trans (min_le_right _ _)).trans (min_le_right _ _)).trans_lt
      (half_lt_self exportPositive)
  have logPositive : 0 < |Real.log parameters.epsilon| := by
    have gammaNonnegative := Nat.cast_nonneg (α := ℝ) parameters.Gamma
    linarith
  have sameC : (leafSumClassRates C K outputConstants.cStar outputConstants.cThirteen D
      positiveC nonnegativeK cStarNonnegative outputConstants.cThirteen_pos).C =
        outputConstants.caseBase * C := by
    show (68719476736 : ℝ) * C = outputConstants.caseBase * C
    rw [caseBase]
  have deltaSmallOne : Delta ≤ 1 := deltaSmall.le
  obtain ⟨regularLeaf, laterLeaf, firstLeaf⟩ :=
    leafRates parameters compatible sameL sameGamma smallLeaf logSmall widthBound gridBound two
      f0 finite q regularity solution maxwellian standing convention ell coveredBefore
  refine ⟨?_, ?_, ?_⟩
  · intro H nonempty cap target candidate member
    obtain ⟨output, exported⟩ :=
      regularExport parameters compatible sameL sameGamma smallExport ell
        (actualRegularImageCandidate cap target candidate) member
        (actualRegularImageCandidateInput cap hd two f0 finite convention target candidate)
        (actualRegularImageCandidateInput_aligned cap hd two f0 finite convention target
          candidate)
    have rootEq := actualRegularImageCandidate_rootCard cap target candidate
    have profileEq := actualRegularImageCandidate_profile cap target candidate
    have atomEq :
        (actualRegularImageCandidate cap target candidate).molecule.data.incidence.atomCount =
        (regularImageProfile cap target).1 := congrArg Prod.fst profileEq
    have rhoEq : (actualRegularImageCandidate cap target candidate).definition71Rho =
        (regularImageProfile cap target).2 := congrArg Prod.snd profileEq
    have rhoPositive : 0 < (actualRegularImageCandidate cap target candidate).definition71Rho := by
      have bound := rootCard_le_definition71Rho (actualRegularImageCandidate cap target candidate)
      rw [rootEq] at bound
      exact lt_of_lt_of_le nonempty.card_pos bound
    have paid := rooted_le_of_regularOutput hd output absorb _ sameC rfl rfl
      parameters.epsilon_positive smallNumeric logPositive deltaPositive deltaSmallOne
      positiveC rhoPositive _
      (regularLeaf H nonempty cap target candidate member outputConstants.toConstants output
        exported)
    rw [rootEq, atomEq, rhoEq] at paid
    exact paid
  · intro later compatible' s positiveS rootCap target candidate member
    obtain ⟨output, exported⟩ :=
      errorExport parameters compatible sameL sameGamma smallExport ell
        (laterErrorImageCandidate hd later compatible' rootCap target candidate) member
        (laterErrorImageCandidateInput hd two f0 finite convention later compatible' rootCap
          target candidate) rfl
    obtain ⟨_aligned, _roots, _rootCount, _profile, _bounds, perCandidate⟩ :=
      actualErrorImage_input_readback later hd compatible' rootCap two f0 finite convention target
    obtain ⟨roots, profileEq, _candidateAligned⟩ := perCandidate candidate
    have rootEq := rootCard_eq_of_rootLabelSet_Icc
      (laterErrorImageCandidate hd later compatible' rootCap target candidate) s roots
    have atomEq : (laterErrorImageCandidate hd later compatible' rootCap target
        candidate).molecule.data.incidence.atomCount =
          (errorImageProfile later hd compatible' rootCap target).1 := congrArg Prod.fst profileEq
    have rhoEq : (laterErrorImageCandidate hd later compatible' rootCap target
        candidate).definition71Rho = (errorImageProfile later hd compatible' rootCap target).2 :=
      congrArg Prod.snd profileEq
    have rhoPositive : 0 < (laterErrorImageCandidate hd later compatible' rootCap target
        candidate).definition71Rho := by
      have bound := rootCard_le_definition71Rho
        (laterErrorImageCandidate hd later compatible' rootCap target candidate)
      rw [rootEq] at bound
      omega
    have paid := rooted_le_of_normalizedErrorOutput hd output absorb _ D sameC rfl rfl rfl payment
      parameters.epsilon_positive smallNumeric logPositive deltaPositive deltaSmallOne
      positiveC rhoPositive _
      (laterLeaf later compatible' s positiveS rootCap target candidate member
        outputConstants.toConstants le_rfl output exported)
    rw [rootEq, atomEq, rhoEq] at paid
    exact paid
  · intro first s positiveS rootCap target candidate member
    obtain ⟨output, exported⟩ :=
      errorExport parameters compatible sameL sameGamma smallExport ell
        (firstErrorImageCandidate first rootCap target candidate) member
        (firstErrorImageCandidateInput hd two f0 finite first rootCap target candidate) rfl
    obtain ⟨_aligned, _gain, _roots, _rootCount, _profile, _bounds, perCandidate⟩ :=
      actualFirstErrorAttained_input_readback first rootCap hd two f0 finite
        InitialLinkBoundaryConvention.near target
    obtain ⟨roots, profileEq, _candidateAligned⟩ := perCandidate candidate
    have rootEq := rootCard_eq_of_rootLabelSet_Icc
      (firstErrorImageCandidate first rootCap target candidate) s roots
    have atomEq : (firstErrorImageCandidate first rootCap target
        candidate).molecule.data.incidence.atomCount =
          (firstErrorAttainedProfile first rootCap target).1 := congrArg Prod.fst profileEq
    have rhoEq : (firstErrorImageCandidate first rootCap target candidate).definition71Rho =
        (firstErrorAttainedProfile first rootCap target).2 := congrArg Prod.snd profileEq
    have rhoPositive :
        0 < (firstErrorImageCandidate first rootCap target candidate).definition71Rho := by
      have bound := rootCard_le_definition71Rho
        (firstErrorImageCandidate first rootCap target candidate)
      rw [rootEq] at bound
      omega
    have paid := rooted_le_of_normalizedErrorOutput hd output absorb _ D sameC rfl rfl rfl payment
      parameters.epsilon_positive smallNumeric logPositive deltaPositive deltaSmallOne
      positiveC rhoPositive _
      (firstLeaf first s positiveS rootCap target candidate member outputConstants.toConstants
        le_rfl output exported)
    rw [rootEq, atomEq, rhoEq] at paid
    exact paid

/-- **Theorem 1 from the bounded per-candidate leaf-sum producer and the two other named
producers.** -/
theorem theoremOneClassicalExplicitRateStatement_of_candidateLeafSumBoundedProducers
    (d Gamma : ℕ) (hd : 2 ≤ d) (positiveGamma : 1 ≤ Gamma)
    (leafSum : UniformActualCandidateLeafSumProducerBounded d Gamma hd)
    (coveredThrough : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      NamedActualCoveredThroughProducer d hd T beta A B0)
    (proposition63 : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      NamedProposition63Producer d hd beta B0) :
    Boltzmann.Main.TheoremOneClassicalExplicitRateStatement d :=
  theoremOneClassicalExplicitRateStatement_of_positiveScaledProducers d Gamma hd positiveGamma
    (uniformActualImageCandidateRateProducerScaledPositive_of_leafSumBounded d Gamma hd leafSum)
    coveredThrough proposition63

/-- **Theorem 1 from the named Section 9.2 per-leaf inputs** (node and terminal transfers with
their (9.78) costs; the (9.54) counts, the error-family constant depending on a bound of `C*`)
and the two other named producers. -/
theorem theoremOneClassicalExplicitRateStatement_of_ninePointTwoInputs
    (d Gamma : ℕ) (hd : 2 ≤ d) (positiveGamma : 1 ≤ Gamma)
    (inputs : NinePointTwoPerLeafInputsBounded d Gamma hd)
    (coveredThrough : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      NamedActualCoveredThroughProducer d hd T beta A B0)
    (proposition63 : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      NamedProposition63Producer d hd beta B0) :
    Boltzmann.Main.TheoremOneClassicalExplicitRateStatement d :=
  theoremOneClassicalExplicitRateStatement_of_candidateLeafSumBoundedProducers d Gamma hd
    positiveGamma (uniformActualCandidateLeafSumProducerBounded_of_inputs d Gamma hd inputs)
    coveredThrough proposition63

end Producers

end

end Boltzmann.Estimates.Section92ActualNinePointTwoAssembly
