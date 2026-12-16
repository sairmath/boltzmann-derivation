module

public import Boltzmann.HardSphere.Proposition516Equation567ActualLabelAllocationCancellation
public import Mathlib.Data.Fintype.Option
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Normed.Group.InfiniteSum

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical
open scoped BigOperators Topology

noncomputable section

universe u v

/-- One exact residual/single reindexing step for an absolutely controlled
product family. -/
theorem proposition516Equation568_option_tsum_product
    {Root : Type*} [Fintype Root]
    {ComponentSize : Option Root → Type*}
    (componentTerm : ∀ component, ComponentSize component → ℝ)
    (hretained : Summable (componentTerm none))
    (hsingles : Summable
      (fun sizes : ∀ root, ComponentSize (some root) ↦
        ∏ root, componentTerm (some root) (sizes root)))
    (hjoint : Summable
      (fun sizes : ∀ component, ComponentSize component ↦
        ∏ component, componentTerm component (sizes component))) :
    (∑' sizes : ∀ component, ComponentSize component,
        ∏ component, componentTerm component (sizes component)) =
      (∑' retainedSize, componentTerm none retainedSize) *
        ∑' singleSizes : ∀ root, ComponentSize (some root),
          ∏ root, componentTerm (some root) (singleSizes root) := by
  let split := Equiv.piOptionEquivProd (β := ComponentSize)
  let pairTerm :
      ComponentSize none × (∀ root, ComponentSize (some root)) → ℝ :=
    fun pair ↦ componentTerm none pair.1 *
      ∏ root, componentTerm (some root) (pair.2 root)
  have hpair : Summable pairTerm := by
    have hreindexed := (split.symm.summable_iff).2 hjoint
    apply hreindexed.congr
    intro pair
    simp only [Function.comp_apply, pairTerm]
    rw [Fintype.prod_option]
    rfl
  symm
  calc
    (∑' retainedSize, componentTerm none retainedSize) *
          ∑' singleSizes : ∀ root, ComponentSize (some root),
            ∏ root, componentTerm (some root) (singleSizes root) =
        ∑' pair, pairTerm pair :=
      hretained.tsum_mul_tsum hsingles hpair
    _ = ∑' sizes : ∀ component, ComponentSize component,
          ∏ component, componentTerm component (sizes component) := by
      rw [← split.symm.tsum_eq]
      apply tsum_congr
      intro pair
      rw [Fintype.prod_option]
      rfl

/-- Absolute-summability version of the same reordering.  The joint product
summability required for Fubini is derived, rather than assumed. -/
theorem proposition516Equation568_option_tsum_product_of_summable_norm
    {Root : Type*} [Fintype Root]
    {ComponentSize : Option Root → Type*}
    (componentTerm : ∀ component, ComponentSize component → ℝ)
    (hretained : Summable (fun size ↦ ‖componentTerm none size‖))
    (hsingles : Summable
      (fun sizes : ∀ root, ComponentSize (some root) ↦
        ‖∏ root, componentTerm (some root) (sizes root)‖)) :
    (∑' sizes : ∀ component, ComponentSize component,
        ∏ component, componentTerm component (sizes component)) =
      (∑' retainedSize, componentTerm none retainedSize) *
        ∑' singleSizes : ∀ root, ComponentSize (some root),
          ∏ root, componentTerm (some root) (singleSizes root) := by
  let split := Equiv.piOptionEquivProd (β := ComponentSize)
  let retainedTerm : ComponentSize none → ℝ := componentTerm none
  let singleTerm : (∀ root, ComponentSize (some root)) → ℝ :=
    fun sizes ↦ ∏ root, componentTerm (some root) (sizes root)
  let pairTerm :
      ComponentSize none × (∀ root, ComponentSize (some root)) → ℝ :=
    fun pair ↦ retainedTerm pair.1 * singleTerm pair.2
  have hpair : Summable pairTerm := by
    exact summable_mul_of_summable_norm hretained hsingles
  have hjoint : Summable
      (fun sizes : ∀ component, ComponentSize component ↦
        ∏ component, componentTerm component (sizes component)) := by
    apply (split.symm.summable_iff).mp
    apply hpair.congr
    intro pair
    simp only [Function.comp_apply, pairTerm, retainedTerm, singleTerm]
    rw [Fintype.prod_option]
    rfl
  exact proposition516Equation568_option_tsum_product componentTerm
    hretained.of_norm hsingles.of_norm hjoint

/-- For a finite component carrier, absolute summability of every individual
component series gives both absolute summability of the full product family
and the infinite product-of-sums identity used in (5.68). -/
theorem proposition516Equation568_finiteComponent_tsum_product_of_summable_norm
    {Component : Type u} [Fintype Component]
    {ComponentSize : Component → Type v}
    (componentTerm : ∀ component, ComponentSize component → ℝ)
    (hcomponent : ∀ component,
      Summable (fun size ↦ ‖componentTerm component size‖)) :
    Summable
        (fun sizes : ∀ component, ComponentSize component ↦
          ‖∏ component, componentTerm component (sizes component)‖) ∧
      (∑' sizes : ∀ component, ComponentSize component,
          ∏ component, componentTerm component (sizes component)) =
        ∏ component, ∑' size, componentTerm component size := by
  let P : ∀ (Carrier : Type u) [Fintype Carrier], Prop :=
    fun Carrier _ ↦
      ∀ (Size : Carrier → Type v)
        (term : ∀ component, Size component → ℝ),
        (∀ component,
          Summable (fun size ↦ ‖term component size‖)) →
        Summable
            (fun sizes : ∀ component, Size component ↦
              ‖∏ component, term component (sizes component)‖) ∧
          (∑' sizes : ∀ component, Size component,
              ∏ component, term component (sizes component)) =
            ∏ component, ∑' size, term component size
  have hP : P Component := by
    apply Fintype.induction_empty_option (P := P)
    · intro source target _ equivalence sourceLaw
      let : Fintype source := Fintype.ofEquiv target equivalence.symm
      intro Size term hsummable
      let choiceEquiv := Equiv.piCongrLeft Size equivalence
      let sourceTerm : ∀ component : source, Size (equivalence component) → ℝ :=
        fun component ↦ term (equivalence component)
      have hsourceComponent : ∀ component,
          Summable (fun size ↦ ‖sourceTerm component size‖) :=
        fun component ↦ hsummable (equivalence component)
      obtain ⟨hsourceNorm, hsourceTsum⟩ :=
        sourceLaw (fun component ↦ Size (equivalence component))
          sourceTerm hsourceComponent
      constructor
      · apply (choiceEquiv.summable_iff).mp
        apply hsourceNorm.congr
        intro sourceChoice
        congr 1
        apply Fintype.prod_equiv equivalence
        intro component
        simp only [sourceTerm, choiceEquiv,
          Equiv.piCongrLeft_apply_apply]
      · calc
          (∑' targetChoice : ∀ component, Size component,
              ∏ component, term component (targetChoice component)) =
            ∑' sourceChoice : ∀ component,
                Size (equivalence component),
              ∏ component,
                sourceTerm component (sourceChoice component) := by
                  rw [← choiceEquiv.tsum_eq]
                  apply tsum_congr
                  intro sourceChoice
                  symm
                  apply Fintype.prod_equiv equivalence
                  intro component
                  simp only [sourceTerm, choiceEquiv,
                    Equiv.piCongrLeft_apply_apply]
          _ = ∏ component,
                ∑' size, sourceTerm component size := hsourceTsum
          _ = ∏ component,
                ∑' size, term component size := by
                  apply Fintype.prod_equiv equivalence
                  intro component
                  simp only [sourceTerm]
    · intro Size term _
      constructor
      · exact Summable.of_finite
      · rw [tsum_fintype]
        simp
    · intro source _ sourceLaw Size term hsummable
      obtain ⟨hsingleNorm, hsingleTsum⟩ :=
        sourceLaw (fun component ↦ Size (some component))
          (fun component ↦ term (some component))
          (fun component ↦ hsummable (some component))
      have hwholeTsum :=
        proposition516Equation568_option_tsum_product_of_summable_norm
          term (hsummable none) hsingleNorm
      constructor
      · let split := Equiv.piOptionEquivProd (β := Size)
        let retainedNorm : Size none → ℝ :=
          fun size ↦ ‖term none size‖
        let singleNorm : (∀ component, Size (some component)) → ℝ :=
          fun sizes ↦
            ‖∏ component, term (some component) (sizes component)‖
        have hpair : Summable
            (fun pair : Size none × (∀ component, Size (some component)) ↦
              retainedNorm pair.1 * singleNorm pair.2) :=
          summable_mul_of_summable_norm
            (by simpa [retainedNorm] using hsummable none)
            (by simpa [singleNorm] using hsingleNorm)
        apply (split.symm.summable_iff).mp
        apply hpair.congr
        intro pair
        simp [split, retainedNorm, singleNorm, Fintype.prod_option]
      · rw [hwholeTsum, hsingleTsum, Fintype.prod_option]
  exact hP ComponentSize componentTerm hcomponent

/-- The residual/single form of the finite-component Fubini theorem.  This is
the analytic exchange used after the actual label-allocation cancellation in
(5.68): componentwise absolute summability supplies both the missing joint
summability and the exact residual-times-single-series factorization. -/
theorem proposition516Equation568_residualSingle_tsum_product_of_componentSummableNorm
    {Root : Type u} [Fintype Root]
    {ComponentSize : Option Root → Type v}
    (componentTerm : ∀ component, ComponentSize component → ℝ)
    (hcomponent : ∀ component,
      Summable (fun size ↦ ‖componentTerm component size‖)) :
    Summable
        (fun sizes : ∀ component, ComponentSize component ↦
          ‖∏ component, componentTerm component (sizes component)‖) ∧
      (∑' sizes : ∀ component, ComponentSize component,
          ∏ component, componentTerm component (sizes component)) =
        (∑' retainedSize, componentTerm none retainedSize) *
          ∏ root, ∑' singleSize,
            componentTerm (some root) singleSize := by
  obtain ⟨hjoint, hfactor⟩ :=
    proposition516Equation568_finiteComponent_tsum_product_of_summable_norm
      componentTerm hcomponent
  refine ⟨hjoint, ?_⟩
  rw [hfactor, Fintype.prod_option]

end

end Boltzmann.HardSphere
