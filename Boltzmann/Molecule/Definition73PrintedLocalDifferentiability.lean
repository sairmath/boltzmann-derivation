module

public import Boltzmann.Molecule.Definition73PrintedPhaseRadiusCoordinates
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Differentiability of the literal local printed coordinates

Locked source: arXiv:2408.07818v3, equations (7.3)--(7.4) and the local
coordinate integrations of Proposition 7.5, printed pages 64--67.
The exact four vector residuals are jointly differentiable in the actual
incoming phases, outgoing phases and time at every fixed real diameter.
The radius coordinate is differentiable on precisely the previously defined
strict incoming stratum, where its nonzero separation is derived from the
strict sign. No positive diameter, positive dimension, contact-radius equation
or independently supplied derivative is assumed. The actual radial derivative
is retained as a continuous linear map on the full output/time carrier.

These facts do not compute the full determinant, change any measure or identify
a global distribution product. Grazing and physical realization remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Set
open scoped InnerProductSpace

noncomputable section

/-- Joint differentiability of the literal polynomial vector residuals,
including the collision position shear, at every fixed real diameter. -/
theorem differentiable_definition73PrintedVectorResidual {d : ℕ}
    (kind : AtomKind) (epsilon : ℝ) :
    Differentiable ℝ (fun input :
      (ℝ × (PhasePoint d × PhasePoint d)) × (PhasePoint d × PhasePoint d) ↦
      definition73PrintedVectorResidual kind epsilon input.1 input.2) := by
  cases kind <;> unfold definition73PrintedVectorResidual
  · unfold HardSphere.collisionCoefficient definition73ContactNormal
    have hinner : Differentiable ℝ
        (fun pair : Velocity d × Velocity d ↦ ⟪pair.1, pair.2⟫_ℝ) :=
      differentiable_fst.inner ℝ differentiable_snd
    fun_prop
  · fun_prop

/-- The derivative of the actual radius on the full output/time carrier
has no phase component and is its genuine radial derivative times `snd`. -/
theorem hasFDerivAt_definition73PrintedRadiusCoordinate {d : ℕ}
    (incoming : PhasePoint d × PhasePoint d)
    (output : (PhasePoint d × PhasePoint d) × ℝ)
    (hstrict : output.2 ∈ definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2)) :
    HasFDerivAt (fun current : (PhasePoint d × PhasePoint d) × ℝ ↦
        ‖incoming.1.1 - incoming.2.1 + current.2 • (incoming.1.2 - incoming.2.2)‖)
      ((⟪incoming.1.2 - incoming.2.2,
          incoming.1.1 - incoming.2.1 + output.2 • (incoming.1.2 - incoming.2.2)⟫_ℝ /
          ‖incoming.1.1 - incoming.2.1 + output.2 • (incoming.1.2 - incoming.2.2)‖) •
        ContinuousLinearMap.snd ℝ (PhasePoint d × PhasePoint d) ℝ) output := by
  have hnonzero : incoming.1.1 - incoming.2.1 +
      output.2 • (incoming.1.2 - incoming.2.2) ≠ 0 := by
    intro hzero
    simp [definition73IncomingTimes, hzero] at hstrict
  exact (hasDerivAt_definition73SeparationNorm
    (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) hnonzero).comp_hasFDerivAt
      output hasFDerivAt_snd

/-- Actual local printed coordinates are differentiable at every strictly
incoming output; nonzero separation follows from that same strict condition. -/
theorem differentiableAt_definition73PrintedPhaseRadiusCoordinates {d : ℕ}
    (kind : AtomKind) (epsilon : ℝ) (incoming : PhasePoint d × PhasePoint d)
    (output : (PhasePoint d × PhasePoint d) × ℝ)
    (hstrict : output.2 ∈ definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2)) :
    DifferentiableAt ℝ (definition73PrintedPhaseRadiusCoordinates kind epsilon incoming)
      output := by
  have hinput : Differentiable ℝ
      (fun current : (PhasePoint d × PhasePoint d) × ℝ ↦ ((current.2, incoming), current.1)) := by
    fun_prop
  have hvector :=
    ((differentiable_definition73PrintedVectorResidual kind epsilon).comp hinput) output
  exact hvector.prodMk
    (hasFDerivAt_definition73PrintedRadiusCoordinate incoming output hstrict).differentiableAt

end

end Boltzmann.Molecule
