module

public import Boltzmann.Molecule.Cutting.ToyAffineCrossing
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Order.Filter.Finite
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.FunProp

/-!
# Strict time comparisons under quadratic intercept perturbations

A finite family of continuous real readings preserves all its strict
comparisons at zero on a common closed interval of positive length.
Applied to the original ordered pairs of affine labels, with two constant
boundary readings included, this preserves all originally strict crossing
time and boundary comparisons under a small quadratic perturbation.

The pair-time expression remains the original `toyAffineCrossingTime`.
No injectivity, distinct-label, event simplicity, sorting or physical
trajectory conclusion is asserted. In particular, equal original times
are not constrained by these strict-order conclusions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Filter Topology

/-- All strict comparisons at zero in a finite continuous real family
persist for every parameter in one common closed interval `[0, eta]`.
The finite indices are retained pointwise throughout the conclusion. -/
theorem toy_finite_continuous_strict_order_stability
    {ι : Type*} [Finite ι] (f : ℝ → ι → ℝ)
    (hf : ∀ i, ContinuousAt (fun u => f u i) 0) :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ u ∈ Set.Icc 0 eta, ∀ i j, f 0 i < f 0 j → f u i < f u j := by
  have hpair : ∀ i j, ∀ᶠ u in 𝓝 (0 : ℝ),
      f 0 i < f 0 j → f u i < f u j := by
    intro i j
    by_cases h : f 0 i < f 0 j
    · exact ((hf i).eventually_lt (hf j) h).mono fun _ hu _ => hu
    · exact Filter.Eventually.of_forall fun _ h' => (h h').elim
  have hall : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ i j,
      f 0 i < f 0 j → f u i < f u j :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hpair i)
  obtain ⟨delta, hdelta, hnear⟩ := Metric.eventually_nhds_iff.mp hall
  refine ⟨delta / 2, half_pos hdelta, ?_⟩
  intro u hu
  apply hnear
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
  linarith [hu.2]

/-- One positive perturbation bound simultaneously preserves every
originally strict comparison between the original ordered label-pair
times and both directions of strict comparison with either specified
real boundary. The two boundaries need not be ordered. No distinctness
of labels or velocities is required for these scalar comparisons. -/
theorem toyAffineCrossingTime_quadratic_order_stability
    {N : ℕ} (X V : Fin N → ℝ) (lower upper : ℝ) :
    let time := fun (u : ℝ) (i j : Fin N) =>
      toyAffineCrossingTime (fun k => X k + u * V k ^ 2) V i j
    ∃ eta : ℝ, 0 < eta ∧ ∀ u ∈ Set.Icc 0 eta,
      (∀ i j k l, toyAffineCrossingTime X V i j < toyAffineCrossingTime X V k l →
        time u i j < time u k l) ∧
      (∀ i j, lower < toyAffineCrossingTime X V i j → lower < time u i j) ∧
      (∀ i j, toyAffineCrossingTime X V i j < lower → time u i j < lower) ∧
      (∀ i j, upper < toyAffineCrossingTime X V i j → upper < time u i j) ∧
      (∀ i j, toyAffineCrossingTime X V i j < upper → time u i j < upper) := by
  dsimp only
  let f : ℝ → ((Fin N × Fin N) ⊕ Fin 2) → ℝ := fun u index =>
    match index with
    | Sum.inl pair => toyAffineCrossingTime (fun k => X k + u * V k ^ 2) V
        pair.1 pair.2
    | Sum.inr boundary => if boundary.val = 0 then lower else upper
  have hf : ∀ index, ContinuousAt (fun u => f u index) 0 := by
    intro index
    cases index with
    | inl pair =>
      dsimp only [f, toyAffineCrossingTime]
      fun_prop
    | inr boundary =>
      exact continuousAt_const
  obtain ⟨eta, heta, horder⟩ := toy_finite_continuous_strict_order_stability f hf
  refine ⟨eta, heta, ?_⟩
  intro u hu
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j k l h
    simpa [f] using horder u hu (Sum.inl (i, j)) (Sum.inl (k, l)) (by
      simpa [f] using h)
  · intro i j h
    simpa [f] using horder u hu (Sum.inr 0) (Sum.inl (i, j)) (by
      simpa [f] using h)
  · intro i j h
    simpa [f] using horder u hu (Sum.inl (i, j)) (Sum.inr 0) (by
      simpa [f] using h)
  · intro i j h
    simpa [f] using horder u hu (Sum.inr 1) (Sum.inl (i, j)) (by
      simpa [f] using h)
  · intro i j h
    simpa [f] using horder u hu (Sum.inl (i, j)) (Sum.inr 1) (by
      simpa [f] using h)

end Boltzmann.Molecule
