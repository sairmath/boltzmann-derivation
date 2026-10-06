module

public import Boltzmann.Molecule.ActualRootedDescendantPartition
public import Boltzmann.Molecule.RootClockMoment
public import Boltzmann.Molecule.ProjectedClockFactorialBound
public import Boltzmann.Molecule.ActualProjectedRootClockVolume
public import Mathlib.Data.ENNReal.BigOperators

/-!
# The actual projected descendant clock bound

Locked arXiv:2408.07818v3, printed91--92, equations(9.91)--(9.95).
Strong induction keeps the SAME original RawIncidence and the literal
coordinate image of its descendant clock domain. Omitted coordinates are
counted only inside the actual descendant set; their values are never fixed.

If the root is retained, the proved projected-root integral bound and the
scalar clock moment supply one integration. If it is omitted, the proved
child-product bound supplies no root integration. The finite-child factorial
comparison and the actual descendant denominator split give exactly the
paper's factorial ratio, without a branching-dependent loss.

Arbitrary finite branching and empty retained child blocks are included.
Equal endpoints are allowed: all uses of projected recurrences are upper
bounds on literal images, so the empty original domain is never replaced
by a nonempty zero-dimensional domain. No volume law, integrability, tree
encoding, forest decomposition or source-kernel premise is supplied.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

namespace Boltzmann.Molecule.ActualProjectedClockBound

open Classical MeasureTheory Set
open ActualProjectedRootClockSections
open scoped BigOperators ENNReal

noncomputable section

/-- The literal projected-domain estimate(9.91), with the exact descendant
denominator and factorial ratio on the original atom carrier. -/
theorem volume_projectedRootDomain_le_descendant_factorial_quotient
    (M : RawIncidence) (acyclic : M.ParentAcyclic)
    (oneParent : ∀ {child first second : M.Atom},
      M.Parent first child → M.Parent second child → first = second)
    (root : M.Atom) (omitted : Finset M.Atom) (a b : ℝ) (hab : a ≤ b) :
    volume (projectedRootDomain M root omitted a b) ≤
      ENNReal.ofReal
        ((b - a) ^ ((M.descendantsOf root).card - (M.descendantsOf root ∩ omitted).card) /
          (∏ atom ∈ M.descendantsOf root, ((M.descendantsOf atom).card : ℝ)) *
          ((M.descendantsOf root).card.factorial : ℝ) /
          (((M.descendantsOf root).card - (M.descendantsOf root ∩ omitted).card).factorial : ℝ)) := by
  classical
  have retainedCount (node : M.Atom) :
      (M.descendantsOf node \ omitted).card =
        (M.descendantsOf node).card - (M.descendantsOf node ∩ omitted).card := by
    rw [Finset.card_sdiff, Finset.inter_comm]
  suffices result : ∀ n : ℕ, ∀ root : M.Atom,
      (M.descendantsOf root).card = n → ∀ a b : ℝ, a ≤ b →
        volume (projectedRootDomain M root omitted a b) ≤
          ENNReal.ofReal
            ((b - a) ^ (M.descendantsOf root \ omitted).card /
              (∏ atom ∈ M.descendantsOf root, ((M.descendantsOf atom).card : ℝ)) *
              ((M.descendantsOf root).card.factorial : ℝ) /
              ((M.descendantsOf root \ omitted).card.factorial : ℝ)) by
    simpa only [retainedCount] using result _ root rfl a b hab
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro root rootSize a b hab
    let children := (Finset.univ : Finset M.Atom).filter fun child => M.Parent root child
    let size (node : M.Atom) := (M.descendantsOf node).card
    let kept (node : M.Atom) := (M.descendantsOf node \ omitted).card
    let removed (node : M.Atom) := (M.descendantsOf node ∩ omitted).card
    let denominator (node : M.Atom) : ℝ :=
      ∏ atom ∈ M.descendantsOf node, ((M.descendantsOf atom).card : ℝ)
    let total := ∑ child ∈ children, size child
    let q := ∑ child ∈ children, kept child
    let D : ℝ := ∏ child ∈ children, denominator child
    let coefficient : ℝ := (total.factorial : ℝ) / (q.factorial : ℝ) / D
    have rootCount : size root = total + 1 := by
      calc
        size root = 1 + total :=
          ActualRootedDescendantPartition.descendant_count_eq_one_add_child_counts
            M acyclic oneParent root
        _ = total + 1 := Nat.add_comm _ _
    have childSmaller (child : M.Atom) (member : child ∈ children) : size child < n := by
      have bounded : size child ≤ total :=
        Finset.single_le_sum (f := size) (fun _ _ => Nat.zero_le _) member
      change size root = n at rootSize
      omega
    have denominatorPositive (node : M.Atom) : 0 < denominator node := by
      exact Finset.prod_pos fun atom _ => Nat.cast_pos.mpr
        (Finset.card_pos.mpr ⟨atom, M.self_mem_descendantsOf atom⟩)
    have Dpositive : 0 < D :=
      Finset.prod_pos (fun child _ => denominatorPositive child)
    have denominatorSplit : denominator root = (size root : ℝ) * D := by
      dsimp only [denominator, size, D, children]
      exact_mod_cast
        ActualRootedDescendantPartition.descendant_count_product_eq_root_mul_children
          M acyclic oneParent root
    have countSplit (child : M.Atom) : kept child + removed child = size child :=
      Finset.card_sdiff_add_card_inter (M.descendantsOf child) omitted
    have removedBound (child : M.Atom) : removed child ≤ size child := by
      exact Finset.card_le_card Finset.inter_subset_left
    have keptSubtract (child : M.Atom) : size child - removed child = kept child := by
      have split := countSplit child
      omega
    have sumCounts : q + ∑ child ∈ children, removed child = total := by
      change (∑ child ∈ children, kept child) + (∑ child ∈ children, removed child) = _
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun child _ => countSplit child)
    have totalSubtract : total - ∑ child ∈ children, removed child = q := by
      omega
    have factorialBound :
        (∏ child ∈ children, (size child).factorial / ((kept child).factorial : ℝ)) ≤
          (total.factorial : ℝ) / (q.factorial : ℝ) := by
      have comparison := ProjectedClockFactorialBound.prod_real_factorial_ratio_le
        children size removed (fun child _ => removedBound child)
      change (∏ child ∈ children,
          (size child).factorial / ((size child - removed child).factorial : ℝ)) ≤
        (total.factorial : ℝ) /
          ((total - ∑ child ∈ children, removed child).factorial : ℝ) at comparison
      simpa only [keptSubtract, totalSubtract] using comparison
    have retainedDisjoint : Set.PairwiseDisjoint (↑children)
        (fun child => M.descendantsOf child \ omitted) := by
      intro first firstMember second secondMember different
      have disjoint :=
        ActualRootedDescendantPartition.children_descendants_pairwiseDisjoint
          M acyclic oneParent root firstMember secondMember different
      refine Finset.disjoint_left.mpr ?_
      intro atom firstBelow secondBelow
      exact Finset.disjoint_left.mp disjoint
        (Finset.mem_sdiff.mp firstBelow).1 (Finset.mem_sdiff.mp secondBelow).1
    have erasedCarrier :
        (M.descendantsOf root \ omitted).erase root =
          children.biUnion (fun child => M.descendantsOf child \ omitted) := by
      rw [← Finset.erase_sdiff_comm,
        ActualRootedDescendantPartition.descendants_erase_eq_children_biUnion M acyclic root]
      ext atom
      simp only [Finset.mem_sdiff, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨child, childMember, below⟩, retained⟩
        exact ⟨child, childMember, below, retained⟩
      · rintro ⟨child, childMember, below, retained⟩
        exact ⟨⟨child, childMember, below⟩, retained⟩
    have erasedCount : ((M.descendantsOf root \ omitted).erase root).card = q := by
      rw [erasedCarrier, Finset.card_biUnion retainedDisjoint]
    have productBound (upper : ℝ) (interval : a ≤ upper) :
        (∏ child ∈ children, volume (projectedRootDomain M child omitted a upper)) ≤
          ENNReal.ofReal ((upper - a) ^ q * coefficient) := by
      have widthNonnegative : 0 ≤ upper - a := sub_nonneg.mpr interval
      calc
        _ ≤ ∏ child ∈ children,
            ENNReal.ofReal ((upper - a) ^ kept child / denominator child *
              ((size child).factorial : ℝ) / ((kept child).factorial : ℝ)) := by
          apply Finset.prod_le_prod'
          intro child member
          exact ih _ (childSmaller child member) child rfl a upper interval
        _ = ENNReal.ofReal
            (∏ child ∈ children, (upper - a) ^ kept child / denominator child *
              ((size child).factorial : ℝ) / ((kept child).factorial : ℝ)) := by
          exact (ENNReal.ofReal_prod_of_nonneg fun child _ =>
            div_nonneg
              (mul_nonneg (div_nonneg (pow_nonneg widthNonnegative _)
                (denominatorPositive child).le) (Nat.cast_nonneg _))
              (Nat.cast_nonneg _)).symm
        _ = ENNReal.ofReal ((upper - a) ^ q *
            ((∏ child ∈ children, (size child).factorial / ((kept child).factorial : ℝ)) / D)) := by
          congr 1
          calc
            _ = ∏ child ∈ children,
                ((upper - a) ^ kept child *
                  ((size child).factorial / ((kept child).factorial : ℝ))) /
                  denominator child := by
              apply Finset.prod_congr rfl
              intro child _
              ring
            _ = _ := by
              rw [Finset.prod_div_distrib, Finset.prod_mul_distrib,
                Finset.prod_pow_eq_pow_sum]
              dsimp only [q, D]
              ring
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right factorialBound Dpositive.le)
            (pow_nonneg widthNonnegative q)
    have totalNextNonzero : (total : ℝ) + 1 ≠ 0 :=
      ne_of_gt (add_pos_of_nonneg_of_pos (Nat.cast_nonneg total) zero_lt_one)
    have qNextNonzero : (q : ℝ) + 1 ≠ 0 :=
      ne_of_gt (add_pos_of_nonneg_of_pos (Nat.cast_nonneg q) zero_lt_one)
    have qFactorialNonzero : (q.factorial : ℝ) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
    by_cases rootOmitted : root ∈ omitted
    · have rootNotRetained : root ∉ M.descendantsOf root \ omitted := by
        intro member
        exact (Finset.mem_sdiff.mp member).2 rootOmitted
      have keptRoot : kept root = q := by
        simpa only [Finset.erase_eq_of_notMem rootNotRetained] using erasedCount
      have scalar :
          (b - a) ^ q * coefficient =
            (b - a) ^ kept root / denominator root *
              ((size root).factorial : ℝ) / ((kept root).factorial : ℝ) := by
        rw [denominatorSplit, rootCount, keptRoot]
        dsimp only [coefficient]
        rw [Nat.factorial_succ]
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        field_simp [Dpositive.ne', totalNextNonzero, qFactorialNonzero]
      calc
        _ ≤ ∏ child ∈ children, volume (projectedRootDomain M child omitted a b) :=
          ActualProjectedRootClockVolume.volume_projectedRootDomain_le_children_product
            M acyclic oneParent root omitted a b rootOmitted
        _ ≤ ENNReal.ofReal ((b - a) ^ q * coefficient) := productBound b hab
        _ = _ := congrArg ENNReal.ofReal scalar
    · have rootRetained : root ∈ M.descendantsOf root \ omitted :=
        Finset.mem_sdiff.mpr ⟨M.self_mem_descendantsOf root, rootOmitted⟩
      have keptRoot : kept root = q + 1 := by
        have cardinal := Finset.card_erase_add_one rootRetained
        rw [erasedCount] at cardinal
        exact cardinal.symm
      have scalar :
          ((b - a) ^ (q + 1) / ((q : ℝ) + 1)) * coefficient =
            (b - a) ^ kept root / denominator root *
              ((size root).factorial : ℝ) / ((kept root).factorial : ℝ) := by
        rw [denominatorSplit, rootCount, keptRoot]
        dsimp only [coefficient]
        rw [Nat.factorial_succ, Nat.factorial_succ]
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        field_simp [Dpositive.ne', totalNextNonzero, qNextNonzero,
          qFactorialNonzero]
      calc
        _ ≤ ∫⁻ rootTime in Ioo a b,
            ∏ child ∈ children, volume (projectedRootDomain M child omitted a rootTime) :=
          ActualProjectedRootClockVolume.volume_projectedRootDomain_le_root_integral
            M acyclic oneParent root omitted a b rootOmitted
        _ ≤ ∫⁻ rootTime in Ioo a b,
            ENNReal.ofReal ((rootTime - a) ^ q) * ENNReal.ofReal coefficient := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with rootTime member
          exact (productBound rootTime member.1.le).trans_eq
            (ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr member.1.le) q))
        _ = (∫⁻ rootTime in Ioo a b, ENNReal.ofReal ((rootTime - a) ^ q)) *
            ENNReal.ofReal coefficient :=
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal ((b - a) ^ (q + 1) / ((q : ℝ) + 1)) *
            ENNReal.ofReal coefficient := by
          rw [RootClockMoment.lintegral_Ioo_sub_pow a b hab q]
        _ = _ := by
          rw [← ENNReal.ofReal_mul (div_nonneg
            (pow_nonneg (sub_nonneg.mpr hab) (q + 1))
            (add_nonneg (Nat.cast_nonneg q) zero_le_one)), scalar]

end

end Boltzmann.Molecule.ActualProjectedClockBound
