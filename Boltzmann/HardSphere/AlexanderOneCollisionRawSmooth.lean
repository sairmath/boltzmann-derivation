module

public import Boltzmann.HardSphere.AlexanderOneCollisionInverse

/-!
# Smoothness of the actual branch on its raw nonzero region

The actual smaller-root and oriented-normal formulas are already smooth
where their actual relative-speed square and discriminant are nonzero.
Here their literal free-flight/reflection/free-flight composition is proved
smooth under precisely those same hypotheses, without requiring a positive
root, a root below the observation horizon, or a physical trajectory.

The inverse statement concerns the already defined function
`oneCollisionInverse = R ∘ oneCollisionBranch ∘ R`, not a replacement
extension. Its nonzero hypotheses are evaluated at the actual reversed
input. This analytic statement does not assert inverse identities outside
their separately proved physical branch domains.

The fixed diameter and observation time are arbitrary real parameters.
The raw region allows negative discriminant as well as zero or negative
computed roots; only zero discriminant and zero actual relative-speed
square are excluded. No nonoverlap, contact, label-distinctness, dimension
lower bound, incoming sign or candidate-realization premise is inserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open Boltzmann.Kinetic
open scoped Topology InnerProductSpace

/-- The literal algebraic branch is smooth wherever its actual speed
square and discriminant are nonzero. In particular, this includes a zero
computed collision root when those two raw quantities remain nonzero. -/
theorem contDiffAt_oneCollisionBranch {d N : ℕ} (ε t : ℝ) (i j : Fin N)
    (Z : Boltzmann.Configuration d N)
    (speed_ne : ‖oneCollisionRelativeVelocity i j Z‖ ^ 2 ≠ 0)
    (disc_ne : affineCollisionDiscriminant ε (oneCollisionRelativePosition i j Z)
      (oneCollisionRelativeVelocity i j Z) ≠ 0) :
    ContDiffAt ℝ ⊤ (oneCollisionBranch ε t i j) Z := by
  have time := contDiffAt_oneCollisionTime ε i j Z speed_ne disc_ne
  have normal := contDiffAt_oneCollisionNormal ε i j Z speed_ne disc_ne
  have relativeVelocity : ContDiff ℝ ⊤ (oneCollisionRelativeVelocity (d := d) i j) := by
    unfold oneCollisionRelativeVelocity
    fun_prop
  have coefficient : ContDiffAt ℝ ⊤ (fun W : Boltzmann.Configuration d N =>
      ⟪(W i).2 - (W j).2, oneCollisionNormal ε i j W⟫_ℝ) Z :=
    relativeVelocity.contDiffAt.inner ℝ normal
  apply contDiffAt_pi.mpr
  intro k
  by_cases first : k = i
  · simp only [oneCollisionBranch, ite_eq_left first]
    unfold freeTransport phaseCollisionMap postVelocity postPartnerVelocity
      collisionCoefficient Boltzmann.position Boltzmann.velocity
    dsimp only
    fun_prop
  · by_cases second : k = j
    · simp only [oneCollisionBranch, ite_eq_right first, ite_eq_left second]
      unfold freeTransport phaseCollisionMap postVelocity postPartnerVelocity
        collisionCoefficient Boltzmann.position Boltzmann.velocity
      dsimp only
      fun_prop
    · simp only [oneCollisionBranch, ite_eq_right first, ite_eq_right second]
      unfold freeTransport
      fun_prop

/-- The actual time-reversal inverse formula is smooth when the same
raw quantities are nonzero at its reversed input. No root-time or physical
inverse-domain restriction is needed for this analytic composition. -/
theorem contDiffAt_oneCollisionInverse {d N : ℕ} (ε t : ℝ) (i j : Fin N)
    (Z : Boltzmann.Configuration d N)
    (speed_ne : ‖oneCollisionRelativeVelocity i j (reverseConfigurationVelocities Z)‖ ^ 2 ≠ 0)
    (disc_ne : affineCollisionDiscriminant ε
      (oneCollisionRelativePosition i j (reverseConfigurationVelocities Z))
      (oneCollisionRelativeVelocity i j (reverseConfigurationVelocities Z)) ≠ 0) :
    ContDiffAt ℝ ⊤ (oneCollisionInverse ε t i j) Z := by
  have reversal := contDiff_reverseConfigurationVelocities d N
  have branch := contDiffAt_oneCollisionBranch ε t i j
    (reverseConfigurationVelocities Z) speed_ne disc_ne
  have inner : ContDiffAt ℝ ⊤ (fun W : Boltzmann.Configuration d N =>
      oneCollisionBranch ε t i j (reverseConfigurationVelocities W)) Z :=
    branch.comp Z reversal.contDiffAt
  exact reversal.contDiffAt.comp Z inner

/-- The exact raw analytic region, with no root-time or horizon test.
It is a carrier for smoothness of the already defined formula, not a
physical chronology domain or an assertion of original existence. -/
def oneCollisionRawDomain {d N : ℕ} (ε : ℝ) (i j : Fin N) :
    Set (Boltzmann.Configuration d N) :=
  {Z | ‖oneCollisionRelativeVelocity i j Z‖ ^ 2 ≠ 0 ∧
    affineCollisionDiscriminant ε (oneCollisionRelativePosition i j Z)
      (oneCollisionRelativeVelocity i j Z) ≠ 0}

/-- The raw nonzero region is open in the actual finite Euclidean
configuration space, independently of any positive-root restriction. -/
theorem isOpen_oneCollisionRawDomain {d N : ℕ} (ε : ℝ) (i j : Fin N) :
    IsOpen (oneCollisionRawDomain (d := d) ε i j) := by
  have speed : Continuous (fun Z : Boltzmann.Configuration d N =>
      ‖oneCollisionRelativeVelocity i j Z‖ ^ 2) := by
    unfold oneCollisionRelativeVelocity
    fun_prop
  have discriminant : Continuous (fun Z : Boltzmann.Configuration d N =>
      affineCollisionDiscriminant ε (oneCollisionRelativePosition i j Z)
        (oneCollisionRelativeVelocity i j Z)) := by
    unfold affineCollisionDiscriminant oneCollisionRelativePosition oneCollisionRelativeVelocity
    fun_prop
  exact (isOpen_ne_fun speed continuous_const).inter
    (isOpen_ne_fun discriminant continuous_const)

/-- Smoothness on the literal raw branch region for every real fixed
observation time, without replacing the branch by an extension. -/
theorem contDiffOn_oneCollisionBranch_rawDomain {d N : ℕ}
    (ε t : ℝ) (i j : Fin N) :
    ContDiffOn ℝ ⊤ (oneCollisionBranch (d := d) ε t i j)
      (oneCollisionRawDomain ε i j) := by
  intro Z hZ
  exact (contDiffAt_oneCollisionBranch ε t i j Z hZ.1 hZ.2).contDiffWithinAt

/-- Smoothness of the actual inverse formula on the exact preimage of
the raw branch region under actual velocity reversal. -/
theorem contDiffOn_oneCollisionInverse_rawDomain {d N : ℕ}
    (ε t : ℝ) (i j : Fin N) :
    ContDiffOn ℝ ⊤ (oneCollisionInverse (d := d) ε t i j)
      (reverseConfigurationVelocities ⁻¹' oneCollisionRawDomain ε i j) := by
  intro Z hZ
  exact (contDiffAt_oneCollisionInverse ε t i j Z hZ.1 hZ.2).contDiffWithinAt

/-- Continuity on the exact raw region, including nondegenerate zero-root
points of the actual formula. -/
theorem continuousOn_oneCollisionBranch_rawDomain {d N : ℕ}
    (ε t : ℝ) (i j : Fin N) :
    ContinuousOn (oneCollisionBranch (d := d) ε t i j)
      (oneCollisionRawDomain ε i j) :=
  (contDiffOn_oneCollisionBranch_rawDomain ε t i j).continuousOn

/-- Continuity of the actual inverse formula on the same explicit
reversed-input raw region. This makes no physical inverse-law claim. -/
theorem continuousOn_oneCollisionInverse_rawDomain {d N : ℕ}
    (ε t : ℝ) (i j : Fin N) :
    ContinuousOn (oneCollisionInverse (d := d) ε t i j)
      (reverseConfigurationVelocities ⁻¹' oneCollisionRawDomain ε i j) :=
  (contDiffOn_oneCollisionInverse_rawDomain ε t i j).continuousOn

end Boltzmann.HardSphere
