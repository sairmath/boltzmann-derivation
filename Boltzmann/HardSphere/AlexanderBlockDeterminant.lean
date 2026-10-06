module

public import Boltzmann.HardSphere.AlexanderSaltationDeterminant

/-!
# Product block determinants

These finite-dimensional identities retain the arbitrary off-diagonal block.
They are used for the actual collision derivative and the free-flight shears;
neither identity assumes that the map itself is block diagonal.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

/-- A lower triangular product map has the product of the two actual
diagonal determinants, independently of the lower-left block. -/
theorem det_productMap_of_lower_triangular
    {P Q : Type*} [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ P]
    [AddCommGroup Q] [Module ℝ Q] [FiniteDimensional ℝ Q]
    (L : P × Q →ₗ[ℝ] P × Q) (A : P →ₗ[ℝ] P) (D : Q →ₗ[ℝ] Q)
    (hfirst : ∀ p v, (L (p, v)).1 = A p)
    (hsecond : ∀ v, (L (0, v)).2 = D v) :
    LinearMap.det L = LinearMap.det A * LinearMap.det D := by
  classical
  let b := Module.finBasis ℝ P
  let c := Module.finBasis ℝ Q
  let C := (LinearMap.snd ℝ P Q).comp (L.comp (LinearMap.inl ℝ P Q))
  have hm : LinearMap.toMatrix (b.prod c) (b.prod c) L =
      Matrix.fromBlocks (LinearMap.toMatrix b b A) 0
        (LinearMap.toMatrix b c C) (LinearMap.toMatrix c c D) := by
    ext (i | i) (j | j) <;>
      simp [LinearMap.toMatrix, hfirst, hsecond, C]
  rw [← LinearMap.det_toMatrix (b.prod c), hm, Matrix.det_fromBlocks_zero₁₂,
    LinearMap.det_toMatrix, LinearMap.det_toMatrix]

/-- The corresponding upper triangular identity also keeps its unrestricted
upper-right block; in particular it applies to physical free-flight shears. -/
theorem det_productMap_of_upper_triangular
    {P Q : Type*} [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ P]
    [AddCommGroup Q] [Module ℝ Q] [FiniteDimensional ℝ Q]
    (L : P × Q →ₗ[ℝ] P × Q) (A : P →ₗ[ℝ] P) (D : Q →ₗ[ℝ] Q)
    (hsecond : ∀ p v, (L (p, v)).2 = D v)
    (hfirst : ∀ p, (L (p, 0)).1 = A p) :
    LinearMap.det L = LinearMap.det A * LinearMap.det D := by
  classical
  let b := Module.finBasis ℝ P
  let c := Module.finBasis ℝ Q
  let B := (LinearMap.fst ℝ P Q).comp (L.comp (LinearMap.inr ℝ P Q))
  have hm : LinearMap.toMatrix (b.prod c) (b.prod c) L =
      Matrix.fromBlocks (LinearMap.toMatrix b b A) (LinearMap.toMatrix c b B)
        0 (LinearMap.toMatrix c c D) := by
    ext (i | i) (j | j) <;>
      simp [LinearMap.toMatrix, hfirst, hsecond, B]
  rw [← LinearMap.det_toMatrix (b.prod c), hm, Matrix.det_fromBlocks_zero₂₁,
    LinearMap.det_toMatrix, LinearMap.det_toMatrix]

end Boltzmann.HardSphere
