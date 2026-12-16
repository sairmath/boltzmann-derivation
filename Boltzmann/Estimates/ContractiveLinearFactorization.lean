module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# A contraction derived from a uniform linear energy inequality


The linear maps describe the two coordinate readings of one vector space
of compatible assignments. A uniform norm inequality makes the first map
constant on fibers of the second. Mathlib's `LinearMap.compLeftInverse`
constructs the induced continuous linear map on the actual range, using
the quotient by the kernel. Composing with the orthogonal projection onto
that finite-dimensional range gives a contraction on the whole Euclidean
input space, with exact readback on every compatible assignment.

No pre-existing global matrix, injectivity, surjectivity, dense-range or
closed-range premise is supplied. The assignment space itself needs only
its real vector-space structure. Both Euclidean dimensions may be zero.
The actual P9.9 exploration must separately prove the uniform inequality;
this lemma does not replace its original-carrier nonduplication argument.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ContractiveLinearFactorization

noncomputable section

/-- A uniform domination of linear coordinate readings determines a
single contraction on the full Euclidean input space. -/
theorem exists_contractive_factor_of_norm_le
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F G : ℕ)
    (f : V →ₗ[ℝ] EuclideanSpace ℝ (Fin F))
    (g : V →ₗ[ℝ] EuclideanSpace ℝ (Fin G))
    (dominated : ∀ v : V, ‖f v‖ ≤ ‖g v‖) :
    ∃ P : EuclideanSpace ℝ (Fin G) →L[ℝ] EuclideanSpace ℝ (Fin F),
      ‖P‖ ≤ 1 ∧ ∀ v : V, P (g v) = f v := by
  have bounded : ∃ C : ℝ, ∀ v : V, ‖f v‖ ≤ C * ‖g v‖ := by
    refine ⟨1, ?_⟩
    intro v
    simpa only [one_mul] using dominated v
  have onRange (y : LinearMap.range g) :
      ‖f.compLeftInverse g y‖ ≤ ‖y‖ := by
    obtain ⟨v, hv⟩ := y.property
    have exactValue : f.compLeftInverse g y = f v :=
      f.compLeftInverse_apply_of_bdd g bounded v y.val hv
    rw [exactValue]
    change ‖f v‖ ≤ ‖y.val‖
    rw [← hv]
    exact dominated v
  let P : EuclideanSpace ℝ (Fin G) →L[ℝ] EuclideanSpace ℝ (Fin F) :=
    (f.compLeftInverse g).comp (LinearMap.range g).orthogonalProjectionOnto
  refine ⟨P, P.opNorm_le_bound zero_le_one ?_, ?_⟩
  · intro y
    calc
      ‖P y‖ ≤ ‖(LinearMap.range g).orthogonalProjectionOnto y‖ := onRange _
      _ ≤ ‖y‖ := (LinearMap.range g).norm_orthogonalProjectionOnto_apply_le y
      _ = 1 * ‖y‖ := (one_mul _).symm
  · intro v
    have projectionValue : (LinearMap.range g).orthogonalProjectionOnto (g v) =
        (⟨g v, LinearMap.mem_range_self g v⟩ : LinearMap.range g) :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
        (⟨g v, LinearMap.mem_range_self g v⟩ : LinearMap.range g)
    change f.compLeftInverse g ((LinearMap.range g).orthogonalProjectionOnto (g v)) = f v
    rw [projectionValue]
    exact f.compLeftInverse_apply_of_bdd g bounded v (g v) rfl

end

end Boltzmann.Estimates.ContractiveLinearFactorization
