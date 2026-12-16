module

public import Boltzmann.Molecule.Definition73PrintedPhaseShear
public import Boltzmann.Molecule.Definition73PrintedLocalDifferentiability

/-!
# The actual local printed phase-and-radius Jacobian

Locked source: arXiv:2408.07818v3, equations (7.3)--(7.4), printed page 64,
and the local coordinate integrations in Proposition 7.5, printed page 66.
The existing map sends the actual ordered outgoing phase pair and real time
to the four literal printed vector residuals and the incoming separation
radius. On its exact strict incoming stratum its signed determinant is the
actual negative separation derivative. Its absolute determinant is exactly
the existing radial flux, with both real and nonnegative-real formulations.

The phase partial is derived from the proved affine residual identity:
two determinant-one C shears, or the O identity. The derivative's time-to-
vector block is left as its actual Frechet partial. The lower-left block
is zero because the radius reads only time, and a finite product-basis
calculation takes the determinant without expanding phase coordinates.

No positive diameter, positive dimension, contact-radius equation, chosen
normal, derivative hypothesis or arbitrary block decomposition is assumed.
The strict sign itself supplies nonzero separation. This is an ambient local
Jacobian theorem, not an identification of a global Delta product, a
grazing-null assertion, or a replacement of a singular prefix measure by
incoming-position volume.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Set
open scoped InnerProductSpace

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

/-- The signed determinant of the actual phase-pair-before-time coordinate
map is the true separation derivative. The radius occupies the final real
coordinate, so no unrecorded coordinate permutation changes its sign. -/
theorem det_fderiv_definition73PrintedPhaseRadiusCoordinates {d : ℕ}
    (kind : AtomKind) (epsilon : ℝ) (incoming : PhasePoint d × PhasePoint d)
    (output : (PhasePoint d × PhasePoint d) × ℝ)
    (hstrict : output.2 ∈ definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2)) :
    (fderiv ℝ (definition73PrintedPhaseRadiusCoordinates kind epsilon incoming) output).det =
      ⟪incoming.1.2 - incoming.2.2,
        incoming.1.1 - incoming.2.1 + output.2 • (incoming.1.2 - incoming.2.2)⟫_ℝ /
        ‖incoming.1.1 - incoming.2.1 + output.2 • (incoming.1.2 - incoming.2.2)‖ := by
  let E := PhasePoint d × PhasePoint d
  let vector : E × ℝ → E := fun current ↦
    definition73PrintedVectorResidual kind epsilon (current.2, incoming) current.1
  let vectorDerivative : (E × ℝ) →L[ℝ] E := fderiv ℝ vector output
  let phaseBlock : E →L[ℝ] E := definition73PrintedVectorLinearPart kind output.2
  let radialDerivative : ℝ :=
    ⟪incoming.1.2 - incoming.2.2,
      incoming.1.1 - incoming.2.1 + output.2 • (incoming.1.2 - incoming.2.2)⟫_ℝ /
      ‖incoming.1.1 - incoming.2.1 + output.2 • (incoming.1.2 - incoming.2.2)‖
  have hvectorDiff : DifferentiableAt ℝ vector output :=
    (differentiableAt_definition73PrintedPhaseRadiusCoordinates
      kind epsilon incoming output hstrict).fst
  have hvector : HasFDerivAt vector vectorDerivative output := hvectorDiff.hasFDerivAt
  have hfixed : HasFDerivAt (fun phase : E ↦ vector (phase, output.2))
      phaseBlock output.1 := by
    have haffine : (fun phase : E ↦ vector (phase, output.2)) =
        (fun phase : E ↦ phaseBlock phase +
          definition73PrintedVectorResidual kind epsilon (output.2, incoming) 0) := by
      funext phase
      exact definition73PrintedVectorResidual_eq_linearPart_add_zero
        kind epsilon (output.2, incoming) phase
    rw [haffine]
    exact phaseBlock.hasFDerivAt.add_const _
  have hpartial := hvector.comp output.1
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) output.1 output.2)
  have hleft : vectorDerivative.comp (ContinuousLinearMap.inl ℝ E ℝ) = phaseBlock :=
    hpartial.unique hfixed
  have hdecomposition : vectorDerivative =
      phaseBlock.coprod (vectorDerivative.comp (ContinuousLinearMap.inr ℝ E ℝ)) := by
    calc
      vectorDerivative =
          (vectorDerivative.comp (ContinuousLinearMap.inl ℝ E ℝ)).coprod
            (vectorDerivative.comp (ContinuousLinearMap.inr ℝ E ℝ)) :=
        (ContinuousLinearMap.coprod_comp_inl_inr vectorDerivative).symm
      _ = _ := by rw [hleft]
  have hfull : HasFDerivAt
      (definition73PrintedPhaseRadiusCoordinates kind epsilon incoming)
      (vectorDerivative.prod
        (radialDerivative • ContinuousLinearMap.snd ℝ E ℝ)) output :=
    hvector.prodMk (hasFDerivAt_definition73PrintedRadiusCoordinate incoming output hstrict)
  change (fderiv ℝ
    (definition73PrintedPhaseRadiusCoordinates kind epsilon incoming) output).det =
      radialDerivative
  rw [hfull.fderiv, hdecomposition]
  change
    ((phaseBlock.toLinearMap.coprod
      (vectorDerivative.comp (ContinuousLinearMap.inr ℝ E ℝ)).toLinearMap).prod
        ((radialDerivative • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).comp
          (LinearMap.snd ℝ E ℝ))).det = radialDerivative
  rw [det_upperTriangularProduct]
  have hscalar : (radialDerivative • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).det =
      radialDerivative := by
    rw [LinearMap.det_ring]
    simp
  rw [hscalar]
  change (definition73PrintedVectorLinearPart (d := d) kind output.2).det *
    radialDerivative = radialDerivative
  rw [det_definition73PrintedVectorLinearPart, one_mul]

/-- The actual Jacobian density is exactly the existing radial flux on
the strict incoming stratum, without a reciprocal or a missing phase factor. -/
theorem ofReal_abs_det_fderiv_definition73PrintedPhaseRadiusCoordinates {d : ℕ}
    (kind : AtomKind) (epsilon : ℝ) (incoming : PhasePoint d × PhasePoint d)
    (output : (PhasePoint d × PhasePoint d) × ℝ)
    (hstrict : output.2 ∈ definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2)) :
    ENNReal.ofReal
        |(fderiv ℝ (definition73PrintedPhaseRadiusCoordinates kind epsilon incoming) output).det| =
      definition73RadialFlux
        (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) output.2 := by
  have hnonzero : incoming.1.1 - incoming.2.1 +
      output.2 • (incoming.1.2 - incoming.2.2) ≠ 0 := by
    intro hzero
    simp [definition73IncomingTimes, hzero] at hstrict
  have hnegative :
      ⟪incoming.1.2 - incoming.2.2,
        incoming.1.1 - incoming.2.1 + output.2 • (incoming.1.2 - incoming.2.2)⟫_ℝ /
        ‖incoming.1.1 - incoming.2.1 + output.2 • (incoming.1.2 - incoming.2.2)‖ < 0 :=
    div_neg_of_neg_of_pos hstrict (norm_pos_iff.mpr hnonzero)
  rw [det_fderiv_definition73PrintedPhaseRadiusCoordinates kind epsilon incoming output hstrict]
  simp only [definition73RadialFlux, min_eq_left hnegative.le, abs_of_neg hnegative]

/-- Real-valued form of the same exact absolute determinant. Its radial
flux is genuinely finite, being the existing `ENNReal.ofReal` expression. -/
theorem abs_det_fderiv_definition73PrintedPhaseRadiusCoordinates {d : ℕ}
    (kind : AtomKind) (epsilon : ℝ) (incoming : PhasePoint d × PhasePoint d)
    (output : (PhasePoint d × PhasePoint d) × ℝ)
    (hstrict : output.2 ∈ definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2)) :
    |(fderiv ℝ (definition73PrintedPhaseRadiusCoordinates kind epsilon incoming) output).det| =
      (definition73RadialFlux
        (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) output.2).toReal := by
  have h := congrArg ENNReal.toReal
    (ofReal_abs_det_fderiv_definition73PrintedPhaseRadiusCoordinates
      kind epsilon incoming output hstrict)
  simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using h

end

end Boltzmann.Molecule
