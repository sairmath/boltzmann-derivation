module

public import Boltzmann.Molecule.Definition73SlotZeroOutputJoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Actual cross-bottom contact and its first-contact residual



Locked arXiv:2408.07818v3, P9.3(2), Case 2, printed pages 80--81,
(9.35)--(9.39). The second ORIGINAL bottom phase is z7. Its companion
bottom phase z6 is on the literal separation -epsilon * eta at timeG.
The complete second joint is built with definition73SerialOutput .C,
not with a proposed outgoing velocity or an assumed alignment.

Its actual top-first phase is the shared phase z3. The original first
residual x3-x1+timeF*(v3-v1) splits into normal height <zeta,eta>-epsilon
and native perpendicular coordinate P_eta zeta+(timeF-timeG)*sigma.
The recovered first anchor is checked against the actual slot-zero
surface decoder, retaining both original signed clocks and pair order.

All natural dimensions are admitted through the supplied unit normal.
No source identity, contact-event hypothesis, coarea/Dirac law, measure
normalization, almost-everywhere transfer or norm estimate is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OpposedCCCrossBottomResidual

open FixedTopContactSurface FixedTopSlotSurface SlotZeroOutputJoint
open HardSphere.ActualOutputNormal
open scoped InnerProductSpace

noncomputable section

/-- The complete actual forward C joint with its literal second bottom
fixed. The first bottom is parameterized by the original contact normal. -/
def forwardJoint {d : ℕ} (epsilon : ℝ) (z7 : PhasePoint d) (timeG : ℝ)
    (eta : HardSphere.CollisionNormal d) (v6 : Velocity d) : ContactJoint d :=
  let z6 : PhasePoint d :=
    (z7.1 - timeG • (v6 - z7.2) - epsilon • (eta : Velocity d), v6)
  (timeG, ((z6, z7), definition73SerialOutput .C epsilon (timeG, (z6, z7))))

/-- The actual normal is -eta; collision invariance under its sign change
gives both full original top phases, including their position shears. -/
theorem forwardJoint_readback
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon) (z7 : PhasePoint d)
    (timeG : ℝ) (eta : HardSphere.CollisionNormal d) (v6 : Velocity d) :
    let alpha := inner ℝ (v6 - z7.2) (eta : Velocity d)
    let v3 := v6 - alpha • (eta : Velocity d)
    let v5 := z7.2 + alpha • (eta : Velocity d)
    let z6 : PhasePoint d :=
      (z7.1 - timeG • (v6 - z7.2) - epsilon • (eta : Velocity d), v6)
    definition73ContactNormal epsilon (timeG, (z6, z7)) = -(eta : Velocity d) ∧
      forwardJoint epsilon z7 timeG eta v6 =
        (timeG, ((z6, z7),
          ((z7.1 - timeG • (v3 - z7.2) - epsilon • (eta : Velocity d), v3),
            (z7.1 - timeG • (v5 - z7.2), v5)))) := by
  let alpha := inner ℝ (v6 - z7.2) (eta : Velocity d)
  let v3 := v6 - alpha • (eta : Velocity d)
  let v5 := z7.2 + alpha • (eta : Velocity d)
  let z6 : PhasePoint d :=
    (z7.1 - timeG • (v6 - z7.2) - epsilon • (eta : Velocity d), v6)
  have separation : z6.1 - z7.1 + timeG • (v6 - z7.2) =
      -(epsilon • (eta : Velocity d)) := by
    dsimp only [z6]
    module
  have normal : definition73ContactNormal epsilon (timeG, (z6, z7)) =
      -(eta : Velocity d) := by
    change epsilon⁻¹ • (z6.1 - z7.1 + timeG • (v6 - z7.2)) = _
    rw [separation, smul_neg, smul_smul, inv_mul_cancel₀ he.ne', one_smul]
  have firstVelocity : HardSphere.postVelocity v6 z7.2 (-(eta : Velocity d)) = v3 :=
    HardSphere.postVelocity_neg v6 z7.2 (eta : Velocity d)
  have secondVelocity : HardSphere.postPartnerVelocity v6 z7.2
      (-(eta : Velocity d)) = v5 :=
    HardSphere.postPartnerVelocity_neg v6 z7.2 (eta : Velocity d)
  refine ⟨normal, ?_⟩
  change (timeG, ((z6, z7), definition73SerialOutput .C epsilon (timeG, (z6, z7)))) = _
  have z6velocity : z6.2 = v6 := rfl
  simp only [definition73SerialOutput, normal, z6velocity, firstVelocity, secondVelocity]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · apply Prod.ext <;> apply Prod.ext
      · dsimp only [z6]
        module
      · rfl
      · module
      · rfl

/-- Both coordinates of the literal original first-contact residual are
derived from the actual second joint. Sigma is intrinsic perpendicular
data, and the recovered first position has exactly this residual. -/
theorem actual_first_residual_coordinates
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon) (z1 z7 : PhasePoint d)
    (timeF timeG : ℝ) (eta : HardSphere.CollisionNormal d) (v6 : Velocity d) :
    let alpha := inner ℝ (v6 - z7.2) (eta : Velocity d)
    let sigma := v6 - z7.2 - alpha • (eta : Velocity d)
    let K := (Submodule.span ℝ {(eta : Velocity d)})ᗮ
    let shared := (forwardJoint epsilon z7 timeG eta v6).2.2.1
    let zeta := z7.1 - z1.1 + timeF • (z7.2 - z1.2)
    let residual := shared.1 - z1.1 + timeF • (shared.2 - z1.2)
    let recoveredFirst : PhasePoint d :=
      (shared.1 + timeF • (shared.2 - z1.2), z1.2)
    sigma ∈ K ∧ shared.2 = z7.2 + sigma ∧
      shared.1 = z7.1 - timeG • (shared.2 - z7.2) - epsilon • (eta : Velocity d) ∧
      residual = zeta - epsilon • (eta : Velocity d) + (timeF - timeG) • sigma ∧
      inner ℝ residual (eta : Velocity d) = inner ℝ zeta (eta : Velocity d) - epsilon ∧
      K.starProjection residual = K.starProjection zeta + (timeF - timeG) • sigma ∧
      recoveredFirst.1 - z1.1 = residual := by
  let alpha := inner ℝ (v6 - z7.2) (eta : Velocity d)
  let sigma := v6 - z7.2 - alpha • (eta : Velocity d)
  let K := (Submodule.span ℝ {(eta : Velocity d)})ᗮ
  let v3 := v6 - alpha • (eta : Velocity d)
  let shared := (forwardJoint epsilon z7 timeG eta v6).2.2.1
  let zeta := z7.1 - z1.1 + timeF • (z7.2 - z1.2)
  let residual := shared.1 - z1.1 + timeF • (shared.2 - z1.2)
  have sharedRead : shared =
      (z7.1 - timeG • (v3 - z7.2) - epsilon • (eta : Velocity d), v3) :=
    congrArg (fun joint : ContactJoint d => joint.2.2.1)
      (forwardJoint_readback he z7 timeG eta v6).2
  have velocity : shared.2 = z7.2 + sigma := by
    rw [sharedRead]
    dsimp only [v3, sigma]
    module
  have position : shared.1 =
      z7.1 - timeG • (shared.2 - z7.2) - epsilon • (eta : Velocity d) := by
    rw [sharedRead]
  have sigmaInner : inner ℝ sigma (eta : Velocity d) = 0 := by
    dsimp only [sigma]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      HardSphere.CollisionNormal.norm_coe, one_pow, mul_one]
    exact sub_self alpha
  have sigmaMember : sigma ∈ K :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mpr sigmaInner
  have residualRead :
      residual = zeta - epsilon • (eta : Velocity d) + (timeF - timeG) • sigma := by
    dsimp only [residual, zeta]
    rw [position, velocity]
    module
  have normalHeight :
      inner ℝ residual (eta : Velocity d) = inner ℝ zeta (eta : Velocity d) - epsilon := by
    rw [residualRead]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
    rw [sigmaInner, real_inner_self_eq_norm_sq, HardSphere.CollisionNormal.norm_coe]
    ring
  have projectNormal : K.starProjection (eta : Velocity d) = 0 :=
    Submodule.starProjection_orthogonalComplement_singleton_eq_zero (eta : Velocity d)
  have projectSigma : K.starProjection sigma = sigma :=
    Submodule.starProjection_eq_self_iff.mpr sigmaMember
  have perpendicular : K.starProjection residual =
      K.starProjection zeta + (timeF - timeG) • sigma := by
    rw [residualRead]
    simp only [map_add, map_sub, map_smul]
    rw [projectNormal, projectSigma, smul_zero, sub_zero]
  refine ⟨sigmaMember, velocity, position, residualRead, normalHeight, perpendicular, ?_⟩
  change (shared.1 + timeF • (shared.2 - z1.2)) - z1.1 =
    shared.1 - z1.1 + timeF • (shared.2 - z1.2)
  module

/-- The recovered first anchor really gives the shared phase in the actual
first-contact slot-zero decoder, with unchanged time and top-first slot.
The native perpendicular input is exactly the existing output chart. -/
theorem recovered_first_anchor_slot_readback
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon) (z7 : PhasePoint d)
    (timeG : ℝ) (eta : HardSphere.CollisionNormal d) (v6 : Velocity d)
    (timeF : ℝ) (v1 : Velocity d) (omega0 : HardSphere.CollisionNormal d) :
    let shared := (forwardJoint epsilon z7 timeG eta v6).2.2.1
    let anchor : PhasePoint d := (shared.1 + timeF • (shared.2 - v1), v1)
    ∀ w : (Submodule.span ℝ {(outputNormal omega0 v1 shared.2 : Velocity d)})ᗮ,
      let joint := slotSurfaceDecoder epsilon 0 anchor
        (shared.2 + (w : Velocity d),
          (timeF, epsilon • (outputNormal omega0 v1 shared.2 : Velocity d)))
      joint.2.1.1 = shared ∧ joint.2.2.1 = anchor ∧ joint.1 = timeF := by
  let shared := (forwardJoint epsilon z7 timeG eta v6).2.2.1
  let anchor : PhasePoint d := (shared.1 + timeF • (shared.2 - v1), v1)
  dsimp only
  intro w
  have decoded := slotSurfaceDecoder_zero_perpendicular_eq_outputJoint
    he anchor timeF omega0 shared.2 w
  rw [decoded]
  refine ⟨?_, rfl, rfl⟩
  change (anchor.1 - timeF • (shared.2 - anchor.2), shared.2) = shared
  apply Prod.ext
  · exact add_sub_cancel_right _ _
  · rfl

end

end Boltzmann.Molecule.OpposedCCCrossBottomResidual
