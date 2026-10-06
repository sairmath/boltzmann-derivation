module

public import Boltzmann.Molecule.ActualRootedDescendantPartition
public import Boltzmann.Molecule.RootClockMoment
public import Boltzmann.Molecule.ActualRootClockFubini
public import Mathlib.Data.ENNReal.BigOperators

/-!
# Exact volume of an actual descendant clock domain

Locked arXiv:2408.07818v3, printed90--91, equation(9.86). The time
coordinates are the actual descendants of an original RawIncidence atom,
and the interval endpoints remain the original real numbers a and b.
Strong induction on the actual descendant count uses the proved root
Fubini identity, the actual child partition, and the scalar clock moment.

Each child has fewer descendants by the exact root cardinality split.
The denominator product splits over those same child descendant sets.
No atom carrier is replaced by an abstract tree, and no degree bound on
the number of children is imposed. Empty child products are one, so a
leaf has precisely the ordinary interval volume b-a. Equal endpoints
are included. No finite-volume hypothesis is supplied.

This is an ordinary Lebesgue-volume identity on descendant-subtype
clocks. It is not volume on the full clock carrier with unconstrained
outside coordinates, nor a projected-domain estimate or a source law.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualRootClockVolume

open Classical MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

/-- The exact descendant-count quotient in(9.86), for the literal actual
clock domain and arbitrary original real endpoints. -/
theorem volume_descendantClockDomain_eq_descendant_count_quotient
    (M : RawIncidence) (acyclic : M.ParentAcyclic)
    (oneParent : ∀ {child first second : M.Atom},
      M.Parent first child → M.Parent second child → first = second)
    (root : M.Atom) (a b : ℝ) (hab : a ≤ b) :
    volume (ActualRootClockFubini.descendantClockDomain M root a b) =
      ENNReal.ofReal
        ((b - a) ^ (M.descendantsOf root).card /
          ∏ atom ∈ M.descendantsOf root, ((M.descendantsOf atom).card : ℝ)) := by
  suffices result : ∀ n : ℕ, ∀ root : M.Atom,
      (M.descendantsOf root).card = n → ∀ a b : ℝ, a ≤ b →
        volume (ActualRootClockFubini.descendantClockDomain M root a b) =
          ENNReal.ofReal
            ((b - a) ^ (M.descendantsOf root).card /
              ∏ atom ∈ M.descendantsOf root, ((M.descendantsOf atom).card : ℝ)) by
    exact result _ root rfl a b hab
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro root rootSize a b hab
    let children := (Finset.univ : Finset M.Atom).filter fun child => M.Parent root child
    let denominator (node : M.Atom) : ℝ :=
      ∏ atom ∈ M.descendantsOf node, ((M.descendantsOf atom).card : ℝ)
    let q := ∑ child ∈ children, (M.descendantsOf child).card
    let D : ℝ := ∏ child ∈ children, denominator child
    have rootCount : (M.descendantsOf root).card = q + 1 := by
      calc
        (M.descendantsOf root).card = 1 + q :=
          ActualRootedDescendantPartition.descendant_count_eq_one_add_child_counts
            M acyclic oneParent root
        _ = q + 1 := Nat.add_comm _ _
    have childSmaller (child : M.Atom) (member : child ∈ children) :
        (M.descendantsOf child).card < n := by
      have bounded : (M.descendantsOf child).card ≤ q := by
        exact Finset.single_le_sum
          (f := fun node : M.Atom => (M.descendantsOf node).card)
          (fun _ _ => Nat.zero_le _) member
      omega
    have denominatorPositive (node : M.Atom) : 0 < denominator node := by
      exact Finset.prod_pos fun atom _ => Nat.cast_pos.mpr
        (Finset.card_pos.mpr ⟨atom, M.self_mem_descendantsOf atom⟩)
    have denominatorSplit :
        denominator root = ((M.descendantsOf root).card : ℝ) * D := by
      dsimp only [denominator, D, children]
      exact_mod_cast
        ActualRootedDescendantPartition.descendant_count_product_eq_root_mul_children
          M acyclic oneParent root
    have integrand (r : ℝ) (member : r ∈ Ioo a b) :
        (∏ child ∈ children,
          volume (ActualRootClockFubini.descendantClockDomain M child a r)) =
          ENNReal.ofReal ((r - a) ^ q) * ENNReal.ofReal (D⁻¹) := by
      have nonnegativeWidth : 0 ≤ r - a := sub_nonneg.mpr member.1.le
      calc
        (∏ child ∈ children,
            volume (ActualRootClockFubini.descendantClockDomain M child a r)) =
            ∏ child ∈ children,
              ENNReal.ofReal ((r - a) ^ (M.descendantsOf child).card /
                denominator child) := by
          refine Finset.prod_congr rfl ?_
          intro child childMember
          exact ih _ (childSmaller child childMember) child rfl a r member.1.le
        _ = ENNReal.ofReal
            (∏ child ∈ children,
              (r - a) ^ (M.descendantsOf child).card / denominator child) := by
          exact (ENNReal.ofReal_prod_of_nonneg fun child _ =>
            div_nonneg (pow_nonneg nonnegativeWidth _)
              (denominatorPositive child).le).symm
        _ = ENNReal.ofReal ((r - a) ^ q / D) := by
          dsimp only [q, D]
          rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
        _ = ENNReal.ofReal ((r - a) ^ q) * ENNReal.ofReal (D⁻¹) := by
          rw [div_eq_mul_inv, ENNReal.ofReal_mul (pow_nonneg nonnegativeWidth q)]
    have mass :
        volume (ActualRootClockFubini.descendantClockDomain M root a b) =
          ENNReal.ofReal ((b - a) ^ (q + 1) / ((q : ℝ) + 1)) *
            ENNReal.ofReal (D⁻¹) := by
      calc
        volume (ActualRootClockFubini.descendantClockDomain M root a b) =
            ∫⁻ r in Ioo a b, ∏ child ∈ children,
              volume (ActualRootClockFubini.descendantClockDomain M child a r) :=
          ActualRootClockFubini.volume_descendantClockDomain_eq_root_integral
            M acyclic oneParent root a b
        _ = ∫⁻ r in Ioo a b,
            ENNReal.ofReal ((r - a) ^ q) * ENNReal.ofReal (D⁻¹) := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with r member
          exact integrand r member
        _ = (∫⁻ r in Ioo a b, ENNReal.ofReal ((r - a) ^ q)) *
            ENNReal.ofReal (D⁻¹) :=
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
        _ = _ := by rw [RootClockMoment.lintegral_Ioo_sub_pow a b hab q]
    have scalar :
        ((b - a) ^ (q + 1) / ((q : ℝ) + 1)) * D⁻¹ =
          (b - a) ^ (M.descendantsOf root).card / denominator root := by
      rw [denominatorSplit, rootCount, Nat.cast_add, Nat.cast_one]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    calc
      volume (ActualRootClockFubini.descendantClockDomain M root a b) =
          ENNReal.ofReal ((b - a) ^ (q + 1) / ((q : ℝ) + 1)) *
            ENNReal.ofReal (D⁻¹) := mass
      _ = ENNReal.ofReal
          ((b - a) ^ (M.descendantsOf root).card / denominator root) := by
        rw [← ENNReal.ofReal_mul (div_nonneg
          (pow_nonneg (sub_nonneg.mpr hab) (q + 1))
          (add_nonneg (Nat.cast_nonneg q) zero_le_one)), scalar]

end

end Boltzmann.Molecule.ActualRootClockVolume
