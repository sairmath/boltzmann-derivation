module

public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A two-index cutoff squeeze for real integral limits



For each fixed cutoff, the lower and upper scale-dependent quantities
have real limits and eventually enclose the same target quantity. If
the two sequences of cutoff limits converge to one finite real number,
the target converges to that number along the original scale filter.

The proof uses strict order neighborhoods directly. It needs neither
liminf/limsup bounds, a uniform cutoff-versus-scale rate, nor an exchange
of the two limits. In particular the scale filter may be real atTop,
while the independent cutoff parameter is natural atTop. This abstract
implication does not assert any source law or convergence of particular
integrals: those hypotheses must be proved by the application.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TwoSidedIntegralLimitSqueeze

open Filter
open scoped Topology

/-- Separate scale limits and a common cutoff limit squeeze the same real
target. The scale bounds may begin at a different stage for each cutoff. -/
theorem tendsto_of_cutoff_squeeze
    {α : Type*} {scale : Filter α}
    {A : α → ℝ} {lower upper : ℕ → α → ℝ} {l u : ℕ → ℝ} {I : ℝ}
    (lower_limit : ∀ n, Tendsto (lower n) scale (𝓝 (l n)))
    (upper_limit : ∀ n, Tendsto (upper n) scale (𝓝 (u n)))
    (bounds : ∀ n, ∀ᶠ r in scale, lower n r ≤ A r ∧ A r ≤ upper n r)
    (lower_cutoff : Tendsto l atTop (𝓝 I))
    (upper_cutoff : Tendsto u atTop (𝓝 I)) :
    Tendsto A scale (𝓝 I) := by
  apply tendsto_order.mpr
  constructor
  · intro a below
    obtain ⟨n, cutoff⟩ := ((tendsto_order.mp lower_cutoff).1 a below).exists
    have eventual := (tendsto_order.mp (lower_limit n)).1 a cutoff
    exact (eventual.and (bounds n)).mono fun _ inequalities =>
      lt_of_lt_of_le inequalities.1 inequalities.2.1
  · intro a above
    obtain ⟨n, cutoff⟩ := ((tendsto_order.mp upper_cutoff).2 a above).exists
    have eventual := (tendsto_order.mp (upper_limit n)).2 a cutoff
    exact (eventual.and (bounds n)).mono fun _ inequalities =>
      lt_of_le_of_lt inequalities.2.2 inequalities.1

end Boltzmann.Molecule.TwoSidedIntegralLimitSqueeze
