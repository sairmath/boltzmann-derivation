module

public import Boltzmann.Molecule.Section15CollisionBounds
public import Boltzmann.Molecule.Cutting.Section15FinalCaseArithmeticConstants

/-!
# Exact natural realization of the final Section 15 scales

Source: arXiv:2408.07818v3, printed pages 185–186, proof of Proposition 15.1.
The existing `HardSphere.moleculeCollisionBound` is the literal function G.
The exponent 60d clears its half-integral exponent without rounding G or
enlarging any constant. These are numerical identities only, not a
construction of molecule cuts or a proof of Proposition 15.1.

`section15FinalScale d n` denotes the printed K_(n+1); thus index zero is
the printed K_1 = D. The source does not define K_0.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open HardSphere

def section15FinalScaleParticle (d k : ℕ) : ℕ := (60 * d * k) ^ (60 * d)

def section15FinalScaleStep (d q : ℕ) : ℕ :=
  (60 * d * (2 * q + 1) * q.choose 2) ^ (60 * d) *
    32 ^ (q ^ 2 * (60 * d)) * q ^ (90 * d * q ^ 2)

def section15FinalScaleNext (d k : ℕ) : ℕ :=
  section15FinalScaleStep d (section15FinalScaleParticle d k)

/-- The natural factorization is exactly the original real strong constant. -/
theorem section15FinalScaleStep_cast (d q : ℕ) :
    (section15FinalScaleStep d q : ℝ) =
      (60 * (d : ℝ) * moleculeCollisionBound q) ^ (60 * d) := by
  have outer : bFKCollisionBound q =
      (32 * Real.rpow (q : ℝ) ((3 : ℝ) / 2)) ^ (q ^ 2) := by
    unfold bFKCollisionBound
    exact (congrArg (Real.rpow _) (Nat.cast_pow q 2).symm).trans
      (Real.rpow_natCast _ _)
  have power :
      (Real.rpow (q : ℝ) ((3 : ℝ) / 2)) ^ (q ^ 2 * (60 * d)) =
        (q : ℝ) ^ (90 * d * q ^ 2) := by
    have exponent : (3 : ℝ) / 2 * (q ^ 2 * (60 * d) : ℕ) =
        (90 * d * q ^ 2 : ℕ) := by push_cast; ring
    calc
      _ = (q : ℝ) ^ ((3 : ℝ) / 2 * (q ^ 2 * (60 * d) : ℕ)) :=
        (Real.rpow_mul_natCast (Nat.cast_nonneg q) _ _).symm
      _ = _ := by rw [exponent, Real.rpow_natCast]
  unfold section15FinalScaleStep moleculeCollisionBound
  rw [outer]
  push_cast
  calc
    _ = (60 * (d : ℝ) * (2 * q + 1) * (q.choose 2 : ℝ)) ^ (60 * d) *
        ((32 * Real.rpow (q : ℝ) ((3 : ℝ) / 2)) ^ (q ^ 2)) ^ (60 * d) := by
      simp only [← pow_mul, mul_pow, power]
      ring
    _ = _ := by rw [← mul_pow]; congr 1; ring

theorem section15FinalScaleNext_cast (d k : ℕ) :
    (section15FinalScaleNext d k : ℝ) =
      (60 * (d : ℝ) * moleculeCollisionBound (section15FinalScaleParticle d k)) ^
        (60 * d) := section15FinalScaleStep_cast d _

/-- Index n is the printed K_(n+1), with no rounding at any stage. -/
def section15FinalScale (d : ℕ) : ℕ → ℕ
  | 0 => section15FinalD d
  | n + 1 => section15FinalScaleNext d (section15FinalScale d n)

theorem section15FinalScale_zero (d : ℕ) :
    section15FinalScale d 0 = section15FinalD d := rfl

theorem section15FinalScale_succ_cast (d n : ℕ) :
    (section15FinalScale d (n + 1) : ℝ) =
      (60 * (d : ℝ) * moleculeCollisionBound
        (section15FinalScaleParticle d (section15FinalScale d n))) ^ (60 * d) :=
  section15FinalScaleNext_cast d _

end Boltzmann.Molecule
