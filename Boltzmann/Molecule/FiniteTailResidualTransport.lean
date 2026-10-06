module

public import Boltzmann.Molecule.FiniteTailResidualAlgebra
public import Boltzmann.Molecule.WeightedResidualEventComposition

/-!
# Reverse finite transport on exact tail-residual events


The local step laws are explicit conditional inputs on the CURRENT exact
image events. Descending induction transports the product of already
processed tail weights. The next weight is pulled back through the next
residual by the proved weighted-map composition identity; its dependence
on the original prefix makes this pullback exactly its original value.

No density is divided or cancelled. Zero and infinite weights, arbitrary
measures, empty events and n = 0 remain allowed. Measurable residual images
are derived from full-map injectivity and the standard Borel hypotheses.
This is the finite composition consumer, not a proof of the local actual
source substitutions or a global paper endpoint without those step laws.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.FiniteTailResidualTransport

open Function Set MeasureTheory FiniteTailResidualAlgebra
open WeightedResidualEventComposition
open scoped BigOperators ENNReal

universe u

noncomputable section

variable {n : ℕ} {E : Fin n → Type u}

private def tailWeight (weights : Fin n → (∀ i, E i) → ℝ≥0∞) (k : ℕ)
    (x : ∀ i, E i) : ℝ≥0∞ :=
  ∏ i ∈ (Finset.univ.filter (fun i : Fin n => k ≤ i.val)), weights i x

private theorem tailWeight_n (weights : Fin n → (∀ i, E i) → ℝ≥0∞) :
    tailWeight weights n = 1 := by
  have empty : (Finset.univ.filter (fun i : Fin n => n ≤ i.val)) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro i _ after
    exact (Nat.not_le_of_lt i.isLt) after
  funext x
  simp only [tailWeight, empty, Finset.prod_empty, Pi.one_apply]

private theorem tailWeight_zero (weights : Fin n → (∀ i, E i) → ℝ≥0∞) :
    tailWeight weights 0 = fun x => ∏ i : Fin n, weights i x := by
  funext x
  simp only [tailWeight, Nat.zero_le, Finset.filter_true]

private theorem tailWeight_succ (weights : Fin n → (∀ i, E i) → ℝ≥0∞)
    (i : Fin n) (x : ∀ i, E i) :
    tailWeight weights i.val x = tailWeight weights (i.val + 1) x * weights i x := by
  have split : (Finset.univ.filter (fun j : Fin n => i.val ≤ j.val)) =
      insert i (Finset.univ.filter (fun j : Fin n => i.val + 1 ≤ j.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro after
      rcases Nat.eq_or_lt_of_le after with same | later
      · exact Or.inl (Fin.ext same.symm)
      · exact Or.inr (Nat.succ_le_of_lt later)
    · rintro (same | later)
      · subst j
        exact le_refl _
      · exact Nat.le_of_succ_le later
  have absent : i ∉ Finset.univ.filter (fun j : Fin n => i.val + 1 ≤ j.val) := by
    intro member
    exact (Nat.not_succ_le_self i.val) (Finset.mem_filter.mp member).2
  change (∏ j ∈ Finset.univ.filter (fun j : Fin n => i.val ≤ j.val), weights j x) = _
  rw [split, Finset.prod_insert absent]
  exact mul_comm _ _

variable [∀ i, MeasurableSpace (E i)]

private theorem measurable_tailWeight
    (weights : Fin n → (∀ i, E i) → ℝ≥0∞)
    (measurableWeights : ∀ i, Measurable (weights i)) (k : ℕ) :
    Measurable (tailWeight weights k) := by
  exact Finset.measurable_prod _ (fun i _ => measurableWeights i)

private theorem tail_transport
    (μ : Measure (∀ i, E i)) (F : (∀ i, E i) → (∀ i, E i))
    (event : Set (∀ i, E i)) (weights : Fin n → (∀ i, E i) → ℝ≥0∞)
    (causal : ∀ (x y : ∀ i, E i) (i : Fin n),
      (∀ j : Fin n, j.val ≤ i.val → x j = y j) → F x i = F y i)
    (measurableF : Measurable F) (measurableWeights : ∀ i, Measurable (weights i))
    (weightPrefix : ∀ (i : Fin n) (x y : ∀ j, E j),
      (∀ j : Fin n, j.val ≤ i.val → x j = y j) → weights i x = weights i y)
    (stepLaw : ∀ i : Fin n,
      Measure.map (step F i)
          ((μ.restrict (tailResidual F (i.val + 1) '' event)).withDensity (weights i)) =
        μ.restrict (step F i '' (tailResidual F (i.val + 1) '' event)))
    (k : ℕ) (bound : k ≤ n) :
    Measure.map (tailResidual F k) ((μ.restrict event).withDensity (tailWeight weights k)) =
      μ.restrict (tailResidual F k '' event) := by
  refine Nat.decreasingInduction (motive := fun k _ =>
    Measure.map (tailResidual F k) ((μ.restrict event).withDensity (tailWeight weights k)) =
      μ.restrict (tailResidual F k '' event)) ?_ ?_ bound
  · intro k before nextLaw
    let i : Fin n := ⟨k, before⟩
    have preserved (x : ∀ j, E j) :
        weights i (tailResidual F (i.val + 1) x) = weights i x := by
      apply weightPrefix
      intro j earlier
      exact tailResidual_apply_of_lt F (i.val + 1) x j (Nat.lt_succ_of_le earlier)
    have density : tailWeight weights i.val = fun x =>
        tailWeight weights (i.val + 1) x * weights i (tailResidual F (i.val + 1) x) := by
      funext x
      rw [preserved]
      exact tailWeight_succ weights i x
    have composed := map_comp_restrict_density μ μ μ
      (tailResidual F (i.val + 1)) (step F i) event
      (tailWeight weights (i.val + 1)) (weights i)
      (measurable_tailResidual F measurableF (i.val + 1)) (measurable_step F measurableF i)
      (measurable_tailWeight weights measurableWeights (i.val + 1)) (measurableWeights i)
      nextLaw (stepLaw i)
    rw [← tailResidual_eq_step_comp F causal i, ← density] at composed
    exact composed
  · simp only [tailResidual_n, tailWeight_n, withDensity_one, Measure.map_id,
      Set.image_id]

/-- All exact residual images are measurable, and the explicit current-image
step laws compose into the full weighted transport. There is no premise of
the global target equality and no positivity, finiteness or density division. -/
theorem measurable_images_and_map_full_weight
    [StandardBorelSpace (∀ i, E i)] [MeasurableSpace.CountablySeparated (∀ i, E i)]
    (μ : Measure (∀ i, E i)) (F : (∀ i, E i) → (∀ i, E i))
    (event : Set (∀ i, E i)) (measurableEvent : MeasurableSet event)
    (causal : ∀ (x y : ∀ i, E i) (i : Fin n),
      (∀ j : Fin n, j.val ≤ i.val → x j = y j) → F x i = F y i)
    (measurableF : Measurable F) (injective : Set.InjOn F event)
    (weights : Fin n → (∀ i, E i) → ℝ≥0∞)
    (measurableWeights : ∀ i, Measurable (weights i))
    (weightPrefix : ∀ (i : Fin n) (x y : ∀ j, E j),
      (∀ j : Fin n, j.val ≤ i.val → x j = y j) → weights i x = weights i y)
    (stepLaw : ∀ i : Fin n,
      Measure.map (step F i)
          ((μ.restrict (tailResidual F (i.val + 1) '' event)).withDensity (weights i)) =
        μ.restrict (step F i '' (tailResidual F (i.val + 1) '' event))) :
    (∀ k : ℕ, MeasurableSet (tailResidual F k '' event)) ∧
      Measure.map F ((μ.restrict event).withDensity (fun x => ∏ i : Fin n, weights i x)) =
        μ.restrict (F '' event) := by
  refine ⟨?_, ?_⟩
  · intro k
    exact measurableSet_tailResidual_image F causal measurableF k measurableEvent injective
  · simpa only [tailResidual_zero, tailWeight_zero] using
      tail_transport μ F event weights causal measurableF measurableWeights weightPrefix stepLaw
        0 (Nat.zero_le n)

end

end Boltzmann.Molecule.FiniteTailResidualTransport
