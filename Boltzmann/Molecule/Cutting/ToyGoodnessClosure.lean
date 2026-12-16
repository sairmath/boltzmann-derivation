module

public import Boltzmann.Molecule.Cutting.ToyGoodnessNeighborhood

/-!
# Original goodness on the closure of a reader support

The witnesses in Definition 9.4 are fixed before quantifying over the
support. Every numerical condition is a non-strict lower bound on a
continuous function of the original phase/time coordinates. The same
witnesses and, for subtype A, the same alternative therefore remain valid
on the topological closure. This statement concerns reader supports only;
it does not assert any collision-supported mass or new physical support.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

private theorem lower_bound_on_closure {α : Type*} [TopologicalSpace α]
    {support : Set α} {f : α → ℝ} {c : ℝ}
    (hf : Continuous f) (h : ∀ z ∈ support, c ≤ f z) :
    ∀ z ∈ closure support, c ≤ f z := by
  intro z hz
  exact closure_minimal (fun x hx => h x hx)
    (isClosed_le continuous_const hf) hz

/-- The original fixed ends and the single support-wide alternative in
(9.47) still work on the closure of the same reader support. -/
theorem ToyGoodThirtyThreeA.closure
    {layers : LayerData M} {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    {S A : Finset M.Atom}
    (h : M.ToyGoodThirtyThreeA layers d epsilon support S A) :
    M.ToyGoodThirtyThreeA layers d epsilon (closure support) S A := by
  obtain ⟨hshape, m, n, hmn, hA, p, q, hp, hq, hgood⟩ := h
  refine ⟨hshape, m, n, hmn, hA, p, q, hp, hq, ?_⟩
  rcases hgood with hx | hv | ht | hl
  · exact Or.inl (lower_bound_on_closure (by fun_prop) hx)
  · exact Or.inr (Or.inl (lower_bound_on_closure (by fun_prop) hv))
  · exact Or.inr (Or.inr (Or.inl (lower_bound_on_closure (by fun_prop) ht)))
  · exact Or.inr (Or.inr (Or.inr hl))

/-- The same actual atom and two distinct end edges satisfy both original
non-strict inequalities (9.48) on the closed reader support. -/
theorem ToyGoodThirtyThreeB.closure
    {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    {S A : Finset M.Atom}
    (h : M.ToyGoodThirtyThreeB d epsilon support S A) :
    M.ToyGoodThirtyThreeB d epsilon (closure support) S A := by
  obtain ⟨hshape, m, n, hmn, hA, hm, hn, a, ha, p, q,
    hp, hq, hpq, hpe, hqe, hv, ht⟩ := h
  exact ⟨hshape, m, n, hmn, hA, hm, hn, a, ha, p, q, hp, hq, hpq, hpe, hqe,
    lower_bound_on_closure (by fun_prop) hv,
    lower_bound_on_closure (by fun_prop) ht⟩

/-- Closing the reader support preserves either original good subtype. -/
theorem ToyGoodThirtyThree.closure
    {layers : LayerData M} {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    {S A : Finset M.Atom}
    (h : M.ToyGoodThirtyThree layers d epsilon support S A) :
    M.ToyGoodThirtyThree layers d epsilon (closure support) S A := by
  rcases h with h | h
  · exact Or.inl h.closure
  · exact Or.inr h.closure

/-- All original current-state pieces stay good on the support closure;
no new choice of witnesses depending on its points is introduced. -/
theorem ToyAllThirtyThreeGood.closure
    {layers : LayerData M} {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    (h : M.ToyAllThirtyThreeGood layers d epsilon support) :
    M.ToyAllThirtyThreeGood layers d epsilon (closure support) := by
  intro S A hAS hshape
  exact (h S A hAS hshape).closure

end Boltzmann.Molecule.RawIncidence
