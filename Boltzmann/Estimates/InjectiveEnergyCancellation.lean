module

public import Boltzmann.Estimates.ContractiveLinearFactorization
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite injective energy cancellation


This is the finite algebra after the actual Proposition9.9 route and
velocity readback have been proved. An injective route R to H + G counts
each target energy at most once. The simultaneous ledger
E(F) + E(H) = E(R) then cancels H exactly, giving E(F) <= E(G).
All carriers may be empty. Repeated underlying labels in a tagged G are
allowed: they remain separate, nonnegative input coordinates.

The final consumer applies this calculation uniformly to two genuine
linear coordinate maps on one assignment space. The existing range
extension theorem produces one contraction with exact assignment readback;
no contraction, injectivity of the input reading, or linear extension is
assumed. The route, its readback and the ledger remain explicit premises.
This file does not construct the actual cutting-tree route, manufacture
its source alignment, or assert the full Proposition9.9 conclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.InjectiveEnergyCancellation

open scoped BigOperators

noncomputable section

/-- An injective route with exact velocity readback cannot increase the
sum of squared norms beyond the sum on its entire target carrier. -/
theorem sum_energy_le_of_injective_readback
    {H R G E : Type*} [Fintype H] [Fintype R] [Fintype G]
    [NormedAddCommGroup E]
    (route : R → H ⊕ G) (injective : Function.Injective route)
    (r : R → E) (h : H → E) (g : G → E)
    (readback : ∀ i : R, r i = Sum.elim h g (route i)) :
    (∑ i : R, ‖r i‖ ^ 2) ≤ (∑ i : H, ‖h i‖ ^ 2) + ∑ i : G, ‖g i‖ ^ 2 := by
  classical
  calc
    (∑ i : R, ‖r i‖ ^ 2) = ∑ i : R, ‖Sum.elim h g (route i)‖ ^ 2 :=
      Finset.sum_congr rfl (fun i _ => congrArg (fun v : E => ‖v‖ ^ 2) (readback i))
    _ = ∑ z ∈ Finset.univ.image route, ‖Sum.elim h g z‖ ^ 2 :=
      (Finset.sum_image (s := Finset.univ)
        (f := fun z : H ⊕ G => ‖Sum.elim h g z‖ ^ 2) injective.injOn).symm
    _ ≤ ∑ z : H ⊕ G, ‖Sum.elim h g z‖ ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg (fun z => sq_nonneg ‖Sum.elim h g z‖)
    _ = (∑ i : H, ‖h i‖ ^ 2) + ∑ i : G, ‖g i‖ ^ 2 := by
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- The common H energy cancels from one simultaneous finite ledger.
Neither surjectivity of the route nor distinct underlying labels in G
are needed. -/
theorem sum_energy_le_of_ledger
    {F H R G E : Type*} [Fintype F] [Fintype H] [Fintype R] [Fintype G]
    [NormedAddCommGroup E]
    (route : R → H ⊕ G) (injective : Function.Injective route)
    (f : F → E) (h : H → E) (r : R → E) (g : G → E)
    (readback : ∀ i : R, r i = Sum.elim h g (route i))
    (ledger : (∑ i : F, ‖f i‖ ^ 2) + (∑ i : H, ‖h i‖ ^ 2) =
      ∑ i : R, ‖r i‖ ^ 2) :
    (∑ i : F, ‖f i‖ ^ 2) ≤ ∑ i : G, ‖g i‖ ^ 2 := by
  apply (add_le_add_iff_right (∑ i : H, ‖h i‖ ^ 2)).mp
  calc
    (∑ i : F, ‖f i‖ ^ 2) + (∑ i : H, ‖h i‖ ^ 2) =
        ∑ i : R, ‖r i‖ ^ 2 := ledger
    _ ≤ (∑ i : H, ‖h i‖ ^ 2) + ∑ i : G, ‖g i‖ ^ 2 :=
      sum_energy_le_of_injective_readback route injective r h g readback
    _ = (∑ i : G, ‖g i‖ ^ 2) + ∑ i : H, ‖h i‖ ^ 2 := add_comm _ _

/-- Uniform actual ledger/readback identities for linear input and output
readings give a single contraction, before choosing an assignment. The
intermediate H and R readings need no additional linearity assumption. -/
theorem exists_contractive_factor_of_injective_ledger
    {V H R : Type*} [AddCommGroup V] [Module ℝ V] [Fintype H] [Fintype R]
    (nF nG : ℕ) (route : R → H ⊕ Fin nG) (injective : Function.Injective route)
    (f : V →ₗ[ℝ] EuclideanSpace ℝ (Fin nF))
    (g : V →ₗ[ℝ] EuclideanSpace ℝ (Fin nG))
    (h : V → H → ℝ) (r : V → R → ℝ)
    (readback : ∀ (v : V) (i : R), r v i = Sum.elim (h v) (fun j => g v j) (route i))
    (ledger : ∀ v : V,
      (∑ i : Fin nF, ‖f v i‖ ^ 2) + (∑ i : H, ‖h v i‖ ^ 2) =
        ∑ i : R, ‖r v i‖ ^ 2) :
    ∃ P : EuclideanSpace ℝ (Fin nG) →L[ℝ] EuclideanSpace ℝ (Fin nF),
      ‖P‖ ≤ 1 ∧ ∀ v : V, P (g v) = f v := by
  apply ContractiveLinearFactorization.exists_contractive_factor_of_norm_le nF nG f g
  intro v
  have energy := sum_energy_le_of_ledger route injective
    (fun i => f v i) (h v) (r v) (fun i => g v i) (readback v) (ledger v)
  have squared : ‖f v‖ ^ 2 ≤ ‖g v‖ ^ 2 := by
    simpa only [EuclideanSpace.norm_sq_eq] using energy
  exact (sq_le_sq₀ (norm_nonneg (f v)) (norm_nonneg (g v))).mp squared

end

end Boltzmann.Estimates.InjectiveEnergyCancellation
