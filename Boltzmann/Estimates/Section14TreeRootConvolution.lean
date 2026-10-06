module

public import Boltzmann.Estimates.Section14TreeTermCoefficient
public import Boltzmann.Estimates.Section14TreeClassRootIntegrable

/-! # Proposition 14.4: the actual finite root sum is the coefficient convolution -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical Kinetic
open scoped ENNReal BigOperators InnerProductSpace
noncomputable section

private instance kindFintype : Fintype AtomKind :=
  ⟨{.C, .O}, by intro kind; cases kind <;> simp⟩

private instance termFintype (n : ℕ) : Fintype (Section14TreeTermClass n) :=
  letI := section14TreeTermClass_finite n
  Fintype.ofFinite _

private def orderSplitData {n : ℕ} (split : Section14TreeTermOrderSplit n) :
    AtomKind × Section14TreeBranchClass × Section14TreeBranchClass :=
  (split.1, (section14TreeTermBranchEquiv split.2.1.val.1 split.2.2.1).val,
    (section14TreeTermBranchEquiv split.2.1.val.2 split.2.2.2).val)

private theorem orderSplitData_read {n : ℕ} (treeClass : Section14DescendantTreeClass (n + 1)) :
    orderSplitData (section14TreeClassOrderEquiv n treeClass) = section14TreeClassRootSplit treeClass := by
  have read : section14TreeTermOrderEquiv n (section14TreeClassOrderEquiv n treeClass) =
      section14TreeDescriptorOrderEquiv n (section14TreeClassRootEquiv (n + 1) treeClass) :=
    (section14TreeTermOrderEquiv n).apply_symm_apply _
  apply Prod.ext
  · exact congrArg (fun split : Section14TreeFiberOrderSplit n => split.1) read
  · apply Prod.ext
    · exact congrArg (fun split : Section14TreeFiberOrderSplit n => split.2.2.1.val) read
    · exact congrArg (fun split : Section14TreeFiberOrderSplit n => split.2.2.2.val) read

private theorem sum_terms_product {d : ℕ} (a b : ℕ) (tau : PositiveLayerWidth) (time : ℝ)
    (input : PhasePoint d → ℝ) (first second : PhasePoint d) (c : ℝ) :
    (∑ left : Section14TreeTermClass a, ∑ right : Section14TreeTermClass b,
      c * (section14TreeBranchSignedInput (section14TreeTermBranchEquiv a left).val tau time input first *
        section14TreeBranchSignedInput (section14TreeTermBranchEquiv b right).val tau time input second)) =
      c * (section14TreeTermCoefficient a tau time input first * section14TreeTermCoefficient b tau time input second) := by
  rw [section14TreeTermCoefficient_eq_branchSum, section14TreeTermCoefficient_eq_branchSum]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- The actual finite root-class integrand equals the C/O sum of the
convolution of its two actual coefficient sequences. The original
class/root bijection supplies multiplicity one, including empty inputs.
Consumer: the actual P14.4 quadratic Duhamel equation, then P6.1. -/
theorem section14TreeClassRootSum_eq_convolution {d : ℕ} (n : ℕ) (tau : PositiveLayerWidth) (time : ℝ)
    (input : PhasePoint d → ℝ) (rootPhase : PhasePoint d)
    (parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d)) :
    section14TreeClassSum (n + 1) (fun treeClass =>
      section14TreeRootClassIntegrand (section14TreeClassRootSplit treeClass) tau time input rootPhase parameters) =
    ∑ kind : AtomKind,
      (if kind = .O then -1 else 1) * max ⟪rootPhase.2 - parameters.2.2, (parameters.2.1 : Velocity d)⟫_ℝ 0 *
        (if parameters.1 ∈ Set.Ioo 0 time then
          ∑ orders : Finset.HasAntidiagonal.antidiagonal n,
            section14TreeTermCoefficient orders.val.1 tau parameters.1 input
              (section14BoltzmannBranchPair kind rootPhase parameters).1 *
            section14TreeTermCoefficient orders.val.2 tau parameters.1 input
              (section14BoltzmannBranchPair kind rootPhase parameters).2
        else 0) := by
  have reindex : section14TreeClassSum (n + 1) (fun treeClass =>
      section14TreeRootClassIntegrand (section14TreeClassRootSplit treeClass) tau time input rootPhase parameters) =
      section14TreeOrderSplitSum n (fun split => section14TreeRootClassIntegrand (orderSplitData split)
        tau time input rootPhase parameters) := by
    apply Eq.trans _ (section14TreeClassSum_orderSplit n (fun split =>
      section14TreeRootClassIntegrand (orderSplitData split) tau time input rootPhase parameters))
    apply congrArg (section14TreeClassSum (n + 1))
    funext treeClass
    rw [orderSplitData_read]
  rw [reindex]
  unfold section14TreeOrderSplitSum
  apply Finset.sum_congr rfl
  intro kind _
  by_cases member : parameters.1 ∈ Set.Ioo 0 time
  · simp only [orderSplitData, section14TreeRootClassIntegrand, ite_eq_left member]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro orders _
    convert sum_terms_product orders.val.1 orders.val.2 tau parameters.1 input
      (section14BoltzmannBranchPair kind rootPhase parameters).1
      (section14BoltzmannBranchPair kind rootPhase parameters).2
      ((if kind = .O then -1 else 1) * max ⟪rootPhase.2 - parameters.2.2, (parameters.2.1 : Velocity d)⟫_ℝ 0) using 1
    apply Finset.sum_congr (by ext; simp)
    intro left _
    apply Finset.sum_congr (by ext; simp)
    intro right _
    rfl
  · simp only [orderSplitData, section14TreeRootClassIntegrand, ite_eq_right member, mul_zero, Finset.sum_const_zero]

end
end Boltzmann.Molecule
