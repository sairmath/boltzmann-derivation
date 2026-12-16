module

public import Boltzmann.Molecule.Parent
public import Mathlib.Analysis.PSeries
public import Mathlib.Tactic.NormNum

/-!
# Actual ancestor weights in the binary-tree estimate

Locked arXiv:2408.07818v3, printed page 91, the step from (9.89) to (9.90).
The atom carrier, parent relation and reflexive descendant sets are the
actual `RawIncidence` objects of Definition 3.5. Parent acyclicity and the
paper's at-most-one-parent property imply that descendant counts are
injective on every ancestor set. Every such count is at least one.

The resulting reciprocal-power sum is bounded by one convergent p-series,
independently of the number of atoms. Exchanging two finite sums gives the
weighted descendant estimate used for the exponent in (9.89). In the paper
the nonnegative atom weights collect the relevant bottom-end velocity
norms to the power 4/3. The theorem also allows arbitrary nonnegative atom
weights; no energy, analytic bound or counting certificate is assumed.

The unique-parent condition is explicit and is not asserted for a general
molecule. No tree enumeration, forest decomposition, time-domain volume,
energy telescoping, or complete Proposition 9.8 is proved here.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualAncestorWeightSummability

open scoped BigOperators

noncomputable section

/-- The size-independent constant in the ancestor summation. The zero
summand is zero; actual descendant counts below are strictly positive. -/
def ancestorWeightConstant : ℝ :=
  ∑' k : ℕ, (k : ℝ) ^ (-(10 / 9 : ℝ))

/-- The constant is an actual convergent real p-series, not an assumed
bound or a convention for a divergent sum. -/
theorem summable_ancestor_weights :
    Summable (fun k : ℕ => (k : ℝ) ^ (-(10 / 9 : ℝ))) := by
  exact Real.summable_nat_rpow.mpr (by norm_num)

theorem ancestorWeightConstant_nonneg : 0 ≤ ancestorWeightConstant := by
  exact tsum_nonneg fun k => Real.rpow_nonneg (Nat.cast_nonneg k) _

/-- Definition 3.5 includes the atom itself among its descendants. -/
theorem one_le_descendant_count (M : RawIncidence) (atom : M.Atom) :
    1 ≤ (M.descendantsOf atom).card := by
  exact Finset.one_le_card.mpr ⟨atom, M.self_mem_descendantsOf atom⟩

private theorem descendant_count_lt_of_precedes
    (M : RawIncidence) (acyclic : M.ParentAcyclic)
    {lower upper : M.Atom} (before : M.Precedes lower upper) :
    (M.descendantsOf lower).card < (M.descendantsOf upper).card := by
  have subset : M.descendantsOf lower ⊆ M.descendantsOf upper := by
    intro atom member
    exact (M.mem_descendantsOf upper atom).mpr
      (RawIncidence.IsDescendant.trans M ((M.mem_descendantsOf lower atom).mp member)
        (Relation.TransGen.to_reflTransGen before))
  have absent : upper ∉ M.descendantsOf lower := by
    intro member
    rcases (M.isDescendant_iff_eq_or_precedes upper lower).mp
      ((M.mem_descendantsOf lower upper).mp member) with equal | reverse
    · subst upper
      exact acyclic.precedes_irrefl lower before
    · exact acyclic.precedes_asymm before reverse
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨subset, ?_⟩
  intro equal
  exact absent (equal.symm ▸ M.self_mem_descendantsOf upper)

private theorem ancestors_comparable
    (M : RawIncidence)
    (oneParent : ∀ {child first second : M.Atom},
      M.Parent first child → M.Parent second child → first = second)
    {atom first second : M.Atom}
    (firstAncestor : first ∈ M.ancestorsOf atom)
    (secondAncestor : second ∈ M.ancestorsOf atom) :
    M.IsDescendant first second ∨ M.IsDescendant second first := by
  have unique : Relator.RightUnique M.Child := by
    intro child first second hfirst hsecond
    exact oneParent hfirst hsecond
  have firstPath : Relation.ReflTransGen M.Child atom first :=
    Relation.reflTransGen_swap.mpr
      ((M.mem_ancestorsOf atom first).mp firstAncestor)
  have secondPath : Relation.ReflTransGen M.Child atom second :=
    Relation.reflTransGen_swap.mpr
      ((M.mem_ancestorsOf atom second).mp secondAncestor)
  rcases Relation.ReflTransGen.total_of_right_unique unique firstPath secondPath with
    forward | backward
  · exact Or.inl (Relation.reflTransGen_swap.mp forward)
  · exact Or.inr (Relation.reflTransGen_swap.mp backward)

/-- Distinct actual ancestors have distinct positive descendant counts.
Only the visible one-parent hypothesis, not a chosen tree encoding, is used. -/
theorem descendant_count_injective_on_ancestors
    (M : RawIncidence) (acyclic : M.ParentAcyclic)
    (oneParent : ∀ {child first second : M.Atom},
      M.Parent first child → M.Parent second child → first = second)
    (atom : M.Atom) :
    Set.InjOn (fun ancestor => (M.descendantsOf ancestor).card)
      (M.ancestorsOf atom : Set M.Atom) := by
  intro first firstAncestor second secondAncestor equalCounts
  rcases ancestors_comparable M oneParent firstAncestor secondAncestor with
    forward | backward
  · rcases (M.isDescendant_iff_eq_or_precedes first second).mp forward with
      equal | before
    · exact equal
    · exact False.elim ((Nat.ne_of_lt
        (descendant_count_lt_of_precedes M acyclic before)) equalCounts)
  · rcases (M.isDescendant_iff_eq_or_precedes second first).mp backward with
      equal | before
    · exact equal.symm
    · exact False.elim ((Nat.ne_of_lt
        (descendant_count_lt_of_precedes M acyclic before)) equalCounts.symm)

/-- The exact ancestor sum in (9.89) is uniformly bounded, without a
factor depending on the number of atoms or on a logarithmic cutoff. -/
theorem ancestor_weight_sum_le
    (M : RawIncidence) (acyclic : M.ParentAcyclic)
    (oneParent : ∀ {child first second : M.Atom},
      M.Parent first child → M.Parent second child → first = second)
    (atom : M.Atom) :
    (∑ ancestor ∈ M.ancestorsOf atom,
      ((M.descendantsOf ancestor).card : ℝ) ^ (-(10 / 9 : ℝ))) ≤
        ancestorWeightConstant := by
  classical
  let counts := (M.ancestorsOf atom).image fun ancestor => (M.descendantsOf ancestor).card
  calc
    (∑ ancestor ∈ M.ancestorsOf atom,
        ((M.descendantsOf ancestor).card : ℝ) ^ (-(10 / 9 : ℝ))) =
      ∑ k ∈ counts, (k : ℝ) ^ (-(10 / 9 : ℝ)) := by
        exact (Finset.sum_image (f := fun k : ℕ => (k : ℝ) ^ (-(10 / 9 : ℝ)))
          (descendant_count_injective_on_ancestors M acyclic oneParent atom)).symm
    _ ≤ ancestorWeightConstant := by
      exact summable_ancestor_weights.sum_le_tsum counts
        (fun k _ => Real.rpow_nonneg (Nat.cast_nonneg k) _)

/-- The finite-sum form used in the exponent of (9.89). Choosing the
nonnegative weights to be the sums of bottom-end `|v|^(4/3)` yields the
size-independent exponent estimate behind (9.90). No velocity or energy
premise is hidden in the combinatorial summation. -/
theorem weighted_descendant_sum_le
    (M : RawIncidence) (acyclic : M.ParentAcyclic)
    (oneParent : ∀ {child first second : M.Atom},
      M.Parent first child → M.Parent second child → first = second)
    (weight : M.Atom → ℝ) (nonnegative : ∀ atom, 0 ≤ weight atom) :
    (∑ ancestor : M.Atom,
      ((M.descendantsOf ancestor).card : ℝ) ^ (-(10 / 9 : ℝ)) *
        ∑ atom ∈ M.descendantsOf ancestor, weight atom) ≤
      ancestorWeightConstant * ∑ atom : M.Atom, weight atom := by
  classical
  let coefficient := fun ancestor : M.Atom =>
    ((M.descendantsOf ancestor).card : ℝ) ^ (-(10 / 9 : ℝ))
  change (∑ ancestor : M.Atom,
      coefficient ancestor * ∑ atom ∈ M.descendantsOf ancestor, weight atom) ≤
    ancestorWeightConstant * ∑ atom : M.Atom, weight atom
  calc
    (∑ ancestor : M.Atom,
        coefficient ancestor * ∑ atom ∈ M.descendantsOf ancestor, weight atom) =
      ∑ ancestor : M.Atom, ∑ atom : M.Atom,
        if M.IsDescendant atom ancestor then coefficient ancestor * weight atom else 0 := by
          apply Finset.sum_congr rfl
          intro ancestor _
          rw [Finset.mul_sum]
          exact Finset.sum_filter (fun atom => M.IsDescendant atom ancestor)
            (fun atom => coefficient ancestor * weight atom)
    _ = ∑ atom : M.Atom, ∑ ancestor : M.Atom,
        if M.IsDescendant atom ancestor then coefficient ancestor * weight atom else 0 :=
      Finset.sum_comm
    _ = ∑ atom : M.Atom,
        (∑ ancestor ∈ M.ancestorsOf atom, coefficient ancestor) * weight atom := by
          apply Finset.sum_congr rfl
          intro atom _
          rw [Finset.sum_mul]
          exact (Finset.sum_filter (fun ancestor => M.IsAncestor ancestor atom)
            (fun ancestor => coefficient ancestor * weight atom)).symm
    _ ≤ ∑ atom : M.Atom, ancestorWeightConstant * weight atom := by
      apply Finset.sum_le_sum
      intro atom _
      exact mul_le_mul_of_nonneg_right (ancestor_weight_sum_le M acyclic oneParent atom)
        (nonnegative atom)
    _ = ancestorWeightConstant * ∑ atom : M.Atom, weight atom :=
      (Finset.mul_sum Finset.univ weight ancestorWeightConstant).symm

end

end Boltzmann.Molecule.ActualAncestorWeightSummability
