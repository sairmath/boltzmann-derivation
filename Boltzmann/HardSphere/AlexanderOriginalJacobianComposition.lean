module

public import Boltzmann.HardSphere.AlexanderOriginalSemigroup
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.LinearAlgebra.Determinant

/-!
# Composing genuine original-flow derivatives on the invariant source

The source below is exactly the domain on which an original trajectory
exists. Its proved forward invariance makes the ordinary within-derivative
chain rule applicable to two actual time maps. This module does not supply
the geometric local derivatives: those must still be proved on complete
chronology cells. It neither promotes within-domain equality to ambient
equality nor assumes measurability or preservation of volume.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open scoped NNReal

/-- Two actual within-domain flow derivatives compose at the sum of their
nonnegative times. The intervening map preserves the exact source because
the actual original trajectory can be restarted there. -/
theorem hasFDerivWithinAt_alexanderOriginalFlow_add
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (s t : ℝ≥0)
    (Z : Boltzmann.Configuration d N)
    (L M : Boltzmann.Configuration d N →L[ℝ] Boltzmann.Configuration d N)
    (first : HasFDerivWithinAt (alexanderOriginalFlow ε s) L
      {Y | OriginalDynamicsExistsAt ε Y} Z)
    (second : HasFDerivWithinAt (alexanderOriginalFlow ε t) M
      {Y | OriginalDynamicsExistsAt ε Y} (alexanderOriginalFlow ε s Z)) :
    HasFDerivWithinAt (alexanderOriginalFlow ε (s + t)) (M.comp L)
      {Y | OriginalDynamicsExistsAt ε Y} Z := by
  have invariant : MapsTo (alexanderOriginalFlow (d := d) (N := N) ε s)
      {Y | OriginalDynamicsExistsAt ε Y} {Y | OriginalDynamicsExistsAt ε Y} := by
    intro Y existsY
    exact existsY.flow s
  have composed := second.comp Z first invariant
  have semigroup : alexanderOriginalFlow (d := d) (N := N) ε (s + t) =
      (alexanderOriginalFlow ε t) ∘ (alexanderOriginalFlow ε s) := by
    funext Y
    exact alexanderOriginalFlow_add hε s t Y
  rw [semigroup]
  exact composed

/-- Unit actual determinants multiply to one when successive physical
time maps are composed. This is a chain-rule kernel, not a premise that
the needed cell derivatives have already been constructed. -/
theorem exists_unitJacobian_alexanderOriginalFlow_add
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (s t : ℝ≥0)
    (Z : Boltzmann.Configuration d N)
    (first : ∃ L : Boltzmann.Configuration d N →L[ℝ] Boltzmann.Configuration d N,
      HasFDerivWithinAt (alexanderOriginalFlow ε s) L
        {Y | OriginalDynamicsExistsAt ε Y} Z ∧ L.det = 1)
    (second : ∃ M : Boltzmann.Configuration d N →L[ℝ] Boltzmann.Configuration d N,
      HasFDerivWithinAt (alexanderOriginalFlow ε t) M
        {Y | OriginalDynamicsExistsAt ε Y} (alexanderOriginalFlow ε s Z) ∧ M.det = 1) :
    ∃ L : Boltzmann.Configuration d N →L[ℝ] Boltzmann.Configuration d N,
      HasFDerivWithinAt (alexanderOriginalFlow ε (s + t)) L
        {Y | OriginalDynamicsExistsAt ε Y} Z ∧ L.det = 1 := by
  obtain ⟨L, first, detL⟩ := first
  obtain ⟨M, second, detM⟩ := second
  change LinearMap.det L.toLinearMap = 1 at detL
  change LinearMap.det M.toLinearMap = 1 at detM
  refine ⟨M.comp L, hasFDerivWithinAt_alexanderOriginalFlow_add hε s t Z L M first second, ?_⟩
  change LinearMap.det (M.toLinearMap.comp L.toLinearMap) = 1
  rw [LinearMap.det_comp, detM, detL, one_mul]

/-- The zero-time actual map has the identity derivative and determinant
one. This includes empty particle spaces and does not use positive time
or positive diameter. -/
theorem exists_unitJacobian_alexanderOriginalFlow_zero
    {d N : ℕ} (ε : ℝ) (Z : Boltzmann.Configuration d N) :
    ∃ L : Boltzmann.Configuration d N →L[ℝ] Boltzmann.Configuration d N,
      HasFDerivWithinAt (alexanderOriginalFlow ε 0) L
        {Y | OriginalDynamicsExistsAt ε Y} Z ∧ L.det = 1 := by
  refine ⟨ContinuousLinearMap.id ℝ _, ?_, ?_⟩
  · have identity : alexanderOriginalFlow (d := d) (N := N) ε 0 = id := by
      funext Y
      exact alexanderOriginalFlow_zero ε Y
    rw [identity]
    exact (hasFDerivAt_id Z).hasFDerivWithinAt
  · change LinearMap.det (LinearMap.id : Boltzmann.Configuration d N →ₗ[ℝ]
        Boltzmann.Configuration d N) = 1
    simp

end Boltzmann.HardSphere
