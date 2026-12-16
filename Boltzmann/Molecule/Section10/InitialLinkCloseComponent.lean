module

public import Boltzmann.Molecule.Section10.InitialLinkSmallness
public import Boltzmann.Combinatorics.FiniteMultigraph

/-!
# The geometric triangle step inside a close component

Source: Proposition 10.1, printed page 96. Shortening a connected walk to
a path bounds its number of edges by the number of supported vertices.
The conclusion is strict at the relaxed threshold, so it is valid under
either explicit equality-boundary convention.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10

variable {V X : Type*} [Fintype V] [PseudoMetricSpace X]

omit [Fintype V] in
private theorem initialLinkWalk_distance_le
    (graph : SimpleGraph V) (position : V → X) {epsilon : ℝ}
    (close : ∀ first second, graph.Adj first second →
      dist (position first) (position second) ≤ epsilon)
    {first second : V} (walk : graph.Walk first second) :
    dist (position first) (position second) ≤ epsilon * walk.length := by
  induction walk with
  | nil => simp
  | @cons first next last adjacent rest bound =>
      calc
        dist (position first) (position last) ≤
            dist (position first) (position next) + dist (position next) (position last) :=
          dist_triangle _ _ _
        _ ≤ epsilon + epsilon * rest.length := add_le_add (close _ _ adjacent) bound
        _ = epsilon * (SimpleGraph.Walk.cons adjacent rest).length := by
          simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
          ring

theorem initialLinkCloseComponent_distance_le_card
    (graph : SimpleGraph V) (position : V → X) {epsilon : ℝ}
    (nonnegative : 0 ≤ epsilon)
    (close : ∀ first second, graph.Adj first second →
      dist (position first) (position second) ≤ epsilon)
    {first second : V} (connected : graph.Reachable first second) :
    dist (position first) (position second) ≤ epsilon * Fintype.card V := by
  obtain ⟨path, simple, _shortest⟩ := connected.exists_path_of_dist
  have bound := initialLinkWalk_distance_le graph position close path
  have lengthBound : (path.length : ℝ) ≤ Fintype.card V := by
    exact_mod_cast simple.length_lt.le
  exact bound.trans (mul_le_mul_of_nonneg_left lengthBound nonnegative)

/-- All internal pairs in a close component receive relaxed factor one,
uniformly in both boundary conventions. -/
theorem initialLinkCloseComponent_relaxedFactor_eq_one
    (graph : SimpleGraph V) (position : V → X) (boundary : InitialLinkBoundaryConvention)
    {d : ℕ} {epsilon : ℝ} (nonnegative : 0 ≤ epsilon)
    (small : InitialLinkSupportSmall d epsilon (Fintype.card V))
    (close : ∀ first second, graph.Adj first second →
      dist (position first) (position second) ≤ epsilon)
    {first second : V} (connected : graph.Reachable first second) :
    initialLinkRelaxedFactor boundary d epsilon
      (dist (position first) (position second)) = 1 :=
  initialLinkRelaxedFactor_of_lt boundary
    ((initialLinkCloseComponent_distance_le_card graph position nonnegative close connected).trans_lt small)

end Boltzmann.Molecule.Section10
