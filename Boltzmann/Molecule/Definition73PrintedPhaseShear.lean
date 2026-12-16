module

public import Boltzmann.Molecule.Definition73PrintedVectorResidual
public import Mathlib.Topology.Algebra.Module.Determinant

/-!
# The exact linear phase block of the printed vector residual

Locked source: arXiv:2408.07818v3, equations (7.3)--(7.4), printed page 64,
and the local vector-coordinate integrations in Proposition 7.5, printed
page 66. The C position residual contains the actual positive-time shear
`(x, v) -> (x + time * v, v)` on each ordered phase point. The O linear
block is the identity. These are continuous linear maps on the literal
Euclidean phase carriers, with determinant one in every dimension.

The final affine identity derives their precise relationship with the
existing printed residual. The translation is that residual evaluated at
zero outgoing phase, so its original incoming phases, diameter, contact
normal and C velocity signs remain unchanged. No arbitrary affine
representation or phase alignment is assumed.

A private two-block determinant calculation uses product bases and the
existing block-triangular matrix theorem. No dimension-dependent matrix
entries are enumerated. This module does not compute the time-to-radius
Jacobian, claim ambient volume preservation for a radius map, or identify
the global associated Delta product. Every real diameter and time, and
every natural dimension including zero, are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

private theorem det_upperTriangularProduct
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (A : E →ₗ[ℝ] E) (B : F →ₗ[ℝ] E) (D : F →ₗ[ℝ] F) :
    ((A.coprod B).prod (D.comp (LinearMap.snd ℝ E F))).det = A.det * D.det := by
  classical
  let b := Module.finBasis ℝ E
  let c := Module.finBasis ℝ F
  have hmatrix :
      LinearMap.toMatrix (b.prod c) (b.prod c)
          ((A.coprod B).prod (D.comp (LinearMap.snd ℝ E F))) =
        Matrix.fromBlocks (LinearMap.toMatrix b b A) (LinearMap.toMatrix c b B)
          0 (LinearMap.toMatrix c c D) := by
    ext (i | i) (j | j) <;>
      simp [LinearMap.toMatrix, LinearMap.coprod_apply]
  rw [← LinearMap.det_toMatrix (b.prod c), hmatrix,
    Matrix.det_fromBlocks_zero₂₁, LinearMap.det_toMatrix, LinearMap.det_toMatrix]

/-- The literal positive-time position shear in one C serial strand. The
position and velocity use their original phase-point order. -/
def definition73PrintedPhaseShear {d : ℕ} (time : ℝ) :
    PhasePoint d →L[ℝ] PhasePoint d :=
  ((ContinuousLinearMap.fst ℝ (Velocity d) (Velocity d)) +
      time • ContinuousLinearMap.snd ℝ (Velocity d) (Velocity d)).prod
    (ContinuousLinearMap.snd ℝ (Velocity d) (Velocity d))

/-- The bundled map has exactly the printed position shear and leaves the
velocity coordinate unchanged. -/
theorem definition73PrintedPhaseShear_apply {d : ℕ} (time : ℝ) (phase : PhasePoint d) :
    definition73PrintedPhaseShear time phase = (phase.1 + time • phase.2, phase.2) :=
  rfl

/-- The phase shear has determinant one, without a nonzero-time or
positive-dimension assumption. -/
theorem det_definition73PrintedPhaseShear {d : ℕ} (time : ℝ) :
    (definition73PrintedPhaseShear (d := d) time).det = 1 := by
  have hlinear : (definition73PrintedPhaseShear (d := d) time).toLinearMap =
      (((LinearMap.id : Velocity d →ₗ[ℝ] Velocity d).coprod
          (time • (LinearMap.id : Velocity d →ₗ[ℝ] Velocity d))).prod
        ((LinearMap.id : Velocity d →ₗ[ℝ] Velocity d).comp
          (LinearMap.snd ℝ (Velocity d) (Velocity d)))) := by
    apply LinearMap.ext
    intro phase
    rfl
  change LinearMap.det (definition73PrintedPhaseShear (d := d) time).toLinearMap = 1
  rw [hlinear, det_upperTriangularProduct]
  simp

/-- The exact ordered outgoing-phase linear block: two C shears, or the
literal O identity. The incoming phases and diameter enter only the
translation of the actual printed residual. -/
def definition73PrintedVectorLinearPart {d : ℕ} (kind : AtomKind) (time : ℝ) :
    (PhasePoint d × PhasePoint d) →L[ℝ] (PhasePoint d × PhasePoint d) :=
  match kind with
  | .C => (definition73PrintedPhaseShear time).prodMap
      (definition73PrintedPhaseShear time)
  | .O => ContinuousLinearMap.id ℝ (PhasePoint d × PhasePoint d)

/-- Both original atom kinds have a unit determinant in their actual
four-vector outgoing-phase block. -/
theorem det_definition73PrintedVectorLinearPart {d : ℕ} (kind : AtomKind) (time : ℝ) :
    (definition73PrintedVectorLinearPart (d := d) kind time).det = 1 := by
  cases kind
  · change LinearMap.det
      ((definition73PrintedPhaseShear (d := d) time).toLinearMap.prodMap
        (definition73PrintedPhaseShear (d := d) time).toLinearMap) = 1
    rw [LinearMap.det_prodMap]
    change (definition73PrintedPhaseShear (d := d) time).det *
      (definition73PrintedPhaseShear (d := d) time).det = 1
    simp only [det_definition73PrintedPhaseShear, one_mul]
  · exact LinearMap.det_id

/-- The literal residual is exactly the proved linear block plus its
actual value at zero outgoing phase. This preserves the C position shear
and both original velocity signs for every real diameter. -/
theorem definition73PrintedVectorResidual_eq_linearPart_add_zero {d : ℕ}
    (kind : AtomKind) (epsilon : ℝ)
    (p : ℝ × (PhasePoint d × PhasePoint d)) (q : PhasePoint d × PhasePoint d) :
    definition73PrintedVectorResidual kind epsilon p q =
      definition73PrintedVectorLinearPart kind p.1 q +
        definition73PrintedVectorResidual kind epsilon p 0 := by
  cases kind <;> apply Prod.ext <;> apply Prod.ext <;>
    simp [definition73PrintedVectorResidual, definition73PrintedVectorLinearPart,
      definition73PrintedPhaseShear, sub_eq_add_neg,
      add_assoc, add_left_comm, add_comm]

end

end Boltzmann.Molecule
