module

public import Boltzmann.HardSphere.AlexanderOriginalChronologyComparison
public import Boltzmann.HardSphere.AlexanderOriginalSemigroup
public import Boltzmann.HardSphere.AlexanderOneCollisionJacobian

/-!
# Actual one-collision derivatives on the exact existence carrier

The chosen original map is compared with the smooth one-collision branch
only where a genuine original trajectory exists. The open chronology cell
provides a neighborhood, but equality on its uncertified raw fallback
states is not asserted. Consequently the derivative is a within-derivative
on the exact existence carrier, with the explicit branch derivative and
its determinant `+1`. No uniqueness of an arbitrary `fderivWithin` is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open scoped Topology

/-- On the chronology cell intersected with the exact existence carrier,
the chosen original map equals the genuine physical one-collision branch. -/
theorem alexanderOriginalFlow_eq_oneCollisionBranch_of_chronology
    {d N : ℕ} {ε T : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (chronology : Z ∈ oneCollisionChronologyDomain ε T i j)
    (existsPath : OriginalDynamicsExistsAt ε Z) :
    alexanderOriginalFlow ε T.toNNReal Z = oneCollisionBranch ε T i j Z :=
  (alexanderOriginalTrajectory_spec existsPath).eq_oneCollisionBranch_of_chronology chronology

/-- Local equality is restricted to the exact existence carrier. No
claim is made about the raw fallback at nearby nonexisting states. -/
theorem alexanderOriginalFlow_eventuallyEq_oneCollisionBranch_within_exists
    {d N : ℕ} {ε T : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (chronology : Z ∈ oneCollisionChronologyDomain ε T i j) :
    alexanderOriginalFlow ε T.toNNReal =ᶠ[𝓝[{Y | OriginalDynamicsExistsAt ε Y}] Z]
      oneCollisionBranch ε T i j := by
  have nearCell : ∀ᶠ Y in 𝓝[{Y | OriginalDynamicsExistsAt ε Y}] Z,
      Y ∈ oneCollisionChronologyDomain ε T i j :=
    nhdsWithin_le_nhds ((isOpen_oneCollisionChronologyDomain ε T i j).mem_nhds chronology)
  filter_upwards [nearCell, self_mem_nhdsWithin] with Y hY existsPath
  exact alexanderOriginalFlow_eq_oneCollisionBranch_of_chronology hY existsPath

/-- The actual map has the explicit smooth branch derivative within the
exact existence carrier. The actual point itself is also in that carrier. -/
theorem hasFDerivWithinAt_alexanderOriginalFlow_oneCollision
    {d N : ℕ} {ε T : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (chronology : Z ∈ oneCollisionChronologyDomain ε T i j)
    (existsPath : OriginalDynamicsExistsAt ε Z) :
    HasFDerivWithinAt (alexanderOriginalFlow ε T.toNNReal)
      (fderiv ℝ (oneCollisionBranch ε T i j) Z)
      {Y | OriginalDynamicsExistsAt ε Y} Z := by
  have differentiable := (((contDiffOn_oneCollisionBranch ε T i j) Z
    chronology.2.2.2.1).contDiffAt
      ((isOpen_oneCollisionDomain ε T i j).mem_nhds chronology.2.2.2.1)).differentiableAt
        (by simp)
  have derivative : HasFDerivWithinAt (oneCollisionBranch ε T i j)
      (fderiv ℝ (oneCollisionBranch ε T i j) Z)
      {Y | OriginalDynamicsExistsAt ε Y} Z :=
    differentiable.hasFDerivAt.hasFDerivWithinAt
  exact derivative.congr_of_eventuallyEq
    (alexanderOriginalFlow_eventuallyEq_oneCollisionBranch_within_exists chronology)
    (alexanderOriginalFlow_eq_oneCollisionBranch_of_chronology chronology existsPath)

/-- Within the exact existence carrier the original one-collision map has
the displayed branch derivative, whose genuine variable-time/normal
Jacobian determinant is `+1`. This does not identify `fderivWithin` without
an additional unique-differentiability statement for that carrier. -/
theorem alexanderOriginalFlow_oneCollision_derivative_data
    {d N : ℕ} {ε T : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (chronology : Z ∈ oneCollisionChronologyDomain ε T i j)
    (existsPath : OriginalDynamicsExistsAt ε Z) :
    HasFDerivWithinAt (alexanderOriginalFlow ε T.toNNReal)
        (fderiv ℝ (oneCollisionBranch ε T i j) Z)
        {Y | OriginalDynamicsExistsAt ε Y} Z ∧
      LinearMap.det (fderiv ℝ (oneCollisionBranch ε T i j) Z).toLinearMap = 1 :=
  ⟨hasFDerivWithinAt_alexanderOriginalFlow_oneCollision chronology existsPath,
    det_fderiv_oneCollisionBranch chronology.1 i j chronology.2.1 Z chronology.2.2.2.1⟩

end Boltzmann.HardSphere
