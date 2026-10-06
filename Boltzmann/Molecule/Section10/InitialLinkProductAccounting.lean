module

public import Boltzmann.Molecule.Section10.InitialLinkRelaxedFactor
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Boundary-safe original product accounting

Source: the deletion count q and the identity with epsilon^(upsilon*q)
in the proof of Proposition 10.1, printed page 96. An equality-distance
edge is retained exactly when its original explicit convention selects the
near value. Thus the accounting identity is genuinely pointwise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10

open scoped BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The original near branch, including the selected equality convention. -/
def InitialLinkRetainedClose (boundary : InitialLinkBoundaryConvention)
    (epsilon separation : ℝ) : Prop :=
  separation < epsilon ∨ separation = epsilon ∧ boundary = .near

theorem initialLinkRetainedClose_le {boundary : InitialLinkBoundaryConvention}
    {epsilon separation : ℝ} (close : InitialLinkRetainedClose boundary epsilon separation) :
    separation ≤ epsilon := by
  rcases close with below | equal
  · exact below.le
  · exact equal.1.le

theorem initialLinkDistanceFactor_eq_retainedClose
    (boundary : InitialLinkBoundaryConvention) (d : ℕ) (epsilon separation : ℝ) :
    initialLinkDistanceFactor boundary d epsilon separation =
      if InitialLinkRetainedClose boundary epsilon separation then 1
      else initialLinkFarFactor d epsilon := by
  classical
  rcases lt_trichotomy separation epsilon with below | equal | above
  · simp [InitialLinkRetainedClose, below]
  · subst separation
    cases boundary <;> simp [InitialLinkRetainedClose]
  · simp [InitialLinkRetainedClose, not_lt_of_ge above.le, ne_of_gt above,
      initialLinkDistanceFactor_of_gt boundary above]

/-- Exact product over all original link identities; the deleted count
includes equality-distance far choices and excludes equality near choices. -/
theorem initialLinkOriginalProduct_eq_far_pow
    {E : Type*} [Fintype E] (boundary : E → InitialLinkBoundaryConvention)
    (d : ℕ) (epsilon : ℝ) (separation : E → ℝ) :
    (∏ edge, initialLinkDistanceFactor (boundary edge) d epsilon (separation edge)) =
      initialLinkFarFactor d epsilon ^
        (Finset.univ.filter (fun edge =>
          ¬ InitialLinkRetainedClose (boundary edge) epsilon (separation edge))).card := by
  classical
  simp_rw [initialLinkDistanceFactor_eq_retainedClose]
  rw [Finset.prod_ite]
  simp

/-- A replacement product pays at most one original far factor per
specified crossing edge. All remaining edges have already been proved
strictly inside the relaxed threshold. -/
theorem initialLinkRelaxedProduct_ge_crossing_pow
    {E : Type*} [Fintype E] (boundary : E → InitialLinkBoundaryConvention)
    (d : ℕ) (epsilon : ℝ) (separation : E → ℝ)
    (crossings : Finset E) (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (internal : ∀ edge, edge ∉ crossings →
      separation edge < initialLinkRelaxedThreshold d epsilon) :
    initialLinkFarFactor d epsilon ^ crossings.card ≤
      ∏ edge, initialLinkRelaxedFactor (boundary edge) d epsilon (separation edge) := by
  classical
  have lower : ∀ edge,
      (if edge ∈ crossings then initialLinkFarFactor d epsilon else 1) ≤
        initialLinkRelaxedFactor (boundary edge) d epsilon (separation edge) := by
    intro edge
    by_cases belongs : edge ∈ crossings
    · simpa only [ite_eq_left belongs] using
        initialLinkFarFactor_le_relaxed (boundary edge) positive.le small
    · rw [ite_eq_right belongs,
        initialLinkRelaxedFactor_of_lt (boundary edge) (internal edge belongs)]
  have result := Finset.prod_le_prod₀
    (fun edge (_belongs : edge ∈ (Finset.univ : Finset E)) =>
      show 0 ≤ (if edge ∈ crossings then initialLinkFarFactor d epsilon else 1) by
        split_ifs
        · exact (initialLinkFarFactor_pos positive).le
        · exact zero_le_one)
    (fun edge _belongs => lower edge)
  simpa only [Finset.prod_ite_mem, Finset.prod_const, Finset.univ_inter] using result

end

end Boltzmann.Molecule.Section10
